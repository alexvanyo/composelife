/*
 * Copyright 2026 The Android Open Source Project
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

@file:Suppress("MagicNumber", "TooGenericExceptionThrown", "TooGenericExceptionCaught", "SwallowedException")

package com.alexvanyo.composelife.lean

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertFailsWith
import kotlin.test.assertTrue

internal class ExceptionCounter(@JvmField var count: Int)

internal object JvmExceptionFixtures {
    @JvmStatic
    fun tryCatchMultiHandler(mode: Int): Int = try {
        when (mode) {
            1 -> throw IllegalArgumentException()
            2 -> throw IllegalStateException()
            3 -> throw Exception()
            else -> 100
        }
    } catch (e: IllegalArgumentException) {
        1
    } catch (e: RuntimeException) {
        2
    }

    @JvmStatic
    fun tryFinallyAndRethrow(counter: ExceptionCounter, shouldThrow: Boolean): Int = try {
        if (shouldThrow) {
            throw IllegalStateException()
        }
        42
    } finally {
        counter.count += 1
    }

    @JvmStatic
    fun nestedTryCatch(mode: Int): Int = try {
        try {
            when (mode) {
                1 -> throw IllegalArgumentException()
                2 -> throw IllegalStateException()
                else -> 7
            }
        } catch (e: IllegalArgumentException) {
            10
        }
    } catch (e: IllegalStateException) {
        20
    }

    @JvmStatic
    fun externalCallPlaceholder(x: Int): Int = x + 5

    @JvmStatic
    fun tryCatchAroundCall(x: Int): Int = try {
        externalCallPlaceholder(x)
    } catch (e: IllegalStateException) {
        99
    }
}

/**
 * End-to-end tests for JVM exception-table lifting (`script/jvm-bytecode2lean.py`), operational
 * semantics (`Jvm.runJvmResWithHandlers` / `Jvm.runJvmResWithHandlersFast`), and replay auditing
 * (`Jvm.Audit` / `LeanReplayAuditor`).
 */
class JvmExceptionTableVerificationTests {
    @Test
    fun exception_table_semantics_match_live_hotspot_and_fast_exec() {
        // Live HotSpot sanity assertions.
        assertEquals(100, JvmExceptionFixtures.tryCatchMultiHandler(0))
        assertEquals(1, JvmExceptionFixtures.tryCatchMultiHandler(1))
        assertEquals(2, JvmExceptionFixtures.tryCatchMultiHandler(2))
        assertFailsWith<Exception> { JvmExceptionFixtures.tryCatchMultiHandler(3) }

        val cNormal = ExceptionCounter(10)
        assertEquals(42, JvmExceptionFixtures.tryFinallyAndRethrow(cNormal, false))
        assertEquals(11, cNormal.count)

        val cThrow = ExceptionCounter(10)
        assertFailsWith<IllegalStateException> { JvmExceptionFixtures.tryFinallyAndRethrow(cThrow, true) }
        assertEquals(11, cThrow.count)

        assertEquals(7, JvmExceptionFixtures.nestedTryCatch(0))
        assertEquals(10, JvmExceptionFixtures.nestedTryCatch(1))
        assertEquals(20, JvmExceptionFixtures.nestedTryCatch(2))
        assertEquals(15, JvmExceptionFixtures.tryCatchAroundCall(10))

        val repoRoot = findRepoRootForExcTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-jvm-exc-")
        try {
            val bytecodeLean = tempDir.resolve("ExcBytecode.lean")
            liftFixtureClass(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = leanEnvWith(jvmLeanDir = jvmLeanDir, libDir = libDir, sysroot = auditor.sysroot)

            // Compile ExcBytecode.lean -> ExcBytecode.olean
            runExcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("ExcBytecode.olean").toString(),
                ),
            )

            // Prove exact behavior of every lifted exception-table method in Lean (both standard and fast).
            val proofLean = tempDir.resolve("ExcProofs.lean")
            proofLean.writeText(buildValidExceptionProofsLean())
            runExcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("ExcProofs.olean").toString(),
                ),
            )

            // Audit with standalone Lean.Replay auditor (must PASS).
            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--jvm-equiv",
                    "ExcProofs",
                    "--verif-ns",
                    "ExcProofs",
                    "--bytecode-ns",
                    "ExcBytecode",
                    "--bytecode-mod",
                    "ExcBytecode",
                ),
            )
            assertTrue(auditOut.contains("jvm-equiv OK"), "Expected jvm-equiv OK, got:\n$auditOut")

            // Adversarial audit tests: bypassing or forging `_handlers`, or proving only `.thrown`
            // on a returning method, must ALL be rejected by `LeanReplayAuditor`.
            val adversarialProofs = listOf(
                "bypass_handlers_with_plain_runJvmRes" to (
                    "theorem bad : ∃ st', Jvm.runJvmRes excHooks 100 " +
                        "ExcBytecode.tryCatchAroundCall_prog (Jvm.initJvmState [(0, .i32 10)] (heap := ())) = " +
                        "some (.i32 15, st') := ⟨_, rfl⟩"
                    ),
                "pass_empty_handlers_list" to (
                    "theorem bad : ∃ st', Jvm.runJvmResWithHandlers excHooks [] (fun _ _ => none) 100 " +
                        "ExcBytecode.tryCatchAroundCall_prog (Jvm.initJvmState [(0, .i32 10)] (heap := ())) = " +
                        "some (.returned (.i32 15), st') := ⟨_, rfl⟩"
                    ),
                "pass_forged_handlers_list" to (
                    "def forgedHandlers : List Jvm.JvmExceptionHandler := " +
                        "[Jvm.JvmExceptionHandler.mk 0 1 0 none]\n" +
                        "theorem bad : ∃ st', Jvm.runJvmResWithHandlers excHooks forgedHandlers " +
                        "(fun _ _ => none) 100 ExcBytecode.tryCatchAroundCall_prog " +
                        "(Jvm.initJvmState [(0, .i32 10)] (heap := ())) = " +
                        "some (.returned (.i32 15), st') := ⟨_, rfl⟩"
                    ),
                "only_thrown_on_returning_method" to (
                    "theorem bad : ∃ ex st', Jvm.runJvmResWithHandlers excHooks " +
                        "ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none) 100 " +
                        "ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 3)] (heap := ())) = " +
                        "some (.thrown ex, st') := ⟨_, _, rfl⟩"
                    ),
            )
            for ((label, badThm) in adversarialProofs) {
                val advDir = Files.createTempDirectory("composelife-jvm-exc-adv-$label-")
                try {
                    val advLib = advDir.resolve("lib")
                    Files.createDirectories(advLib)
                    Files.copy(libDir.resolve("ExcBytecode.olean"), advLib.resolve("ExcBytecode.olean"))
                    val advEnv = leanEnvWith(jvmLeanDir = jvmLeanDir, libDir = advLib, sysroot = auditor.sysroot)
                    val advFile = advDir.resolve("AdvProof.lean")
                    advFile.writeText(buildAdversarialExceptionProofLean(badThm))
                    runExcCommand(
                        workingDir = advDir,
                        env = advEnv,
                        command = listOf(
                            "lean",
                            advFile.toString(),
                            "-o",
                            advLib.resolve("AdvProof.olean").toString(),
                        ),
                    )
                    assertFailsWith<AssertionError>(
                        message = "Expected replay auditor to reject adversarial exception proof: $label",
                    ) {
                        LeanReplayAuditor.runAudit(
                            workingDir = advDir,
                            env = advEnv,
                            auditor = auditor,
                            args = listOf(
                                "--theorem",
                                "AdvProof",
                                "--theorem-name",
                                "AdvProof.bad",
                                "--bytecode-ns",
                                "ExcBytecode",
                                "--bytecode-mod",
                                "ExcBytecode",
                            ),
                        )
                    }
                } finally {
                    advDir.toFile().deleteRecursively()
                }
            }
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    @Test
    fun reusable_auto_stepping_tactics_verify_normal_and_exception_methods() {
        val repoRoot = findRepoRootForExcTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-jvm-tactics-")
        try {
            val bytecodeLean = tempDir.resolve("ExcBytecode.lean")
            liftFixtureClass(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = leanEnvWith(jvmLeanDir = jvmLeanDir, libDir = libDir, sysroot = auditor.sysroot)

            runExcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("ExcBytecode.olean").toString(),
                ),
            )

            val tacticProofLean = tempDir.resolve("TacticProofs.lean")
            tacticProofLean.writeText(buildTacticProofsLean())
            runExcCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    tacticProofLean.toString(),
                    "-o",
                    libDir.resolve("TacticProofs.olean").toString(),
                ),
            )

            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--jvm-equiv",
                    "TacticProofs",
                    "--verif-ns",
                    "TacticProofs",
                    "--bytecode-ns",
                    "ExcBytecode",
                    "--bytecode-mod",
                    "ExcBytecode",
                ),
            )
            assertTrue(auditOut.contains("jvm-equiv OK"), "Expected jvm-equiv OK, got:\n$auditOut")
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun liftFixtureClass(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val classResPath = "com/alexvanyo/composelife/lean/JvmExceptionFixtures.class"
        val classBytes = javaClass.classLoader.getResourceAsStream(classResPath)?.use { it.readBytes() }
        requireNotNull(classBytes) { "Missing compiled fixture class $classResPath" }
        val classFile = tempDir.resolve(classResPath)
        Files.createDirectories(classFile.parent)
        classFile.writeBytes(classBytes)

        runExcCommand(
            workingDir = repoRoot,
            command = listOf(
                "python3",
                repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
                "--class-file",
                classFile.toString(),
                "--import",
                "Jvm.Semantics",
                "--namespace",
                "ExcBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "-o",
                outputLean.toString(),
            ),
        )
    }
}

private fun buildCommonHooksLean(extraImport: String = ""): String = buildString {
    appendLine("import Jvm.Semantics")
    appendLine("import Jvm.FastExec")
    appendLine("import Jvm.Audit")
    if (extraImport.isNotEmpty()) {
        appendLine("import $extraImport")
    }
    appendLine("import ExcBytecode")
    appendLine()
    append(
        """
def excIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  sup == "java/lang/Throwable" ||
  (sup == "java/lang/Exception" &&
    (sub == "java/lang/RuntimeException" ||
     sub == "java/lang/IllegalArgumentException" ||
     sub == "java/lang/IllegalStateException")) ||
  (sup == "java/lang/RuntimeException" &&
    (sub == "java/lang/IllegalArgumentException" ||
     sub == "java/lang/IllegalStateException"))

def excHooks : Jvm.JvmHooks Empty Unit := {
  isSubtypeOf := excIsSubtypeOf
  stepNewClass := fun st cls =>
    let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial := fun st cls method _desc =>
    match cls, method, st.stack with
    | "java/lang/Object", "<init>", _ :: rest
    | "java/lang/Exception", "<init>", _ :: rest
    | "java/lang/RuntimeException", "<init>", _ :: rest
    | "java/lang/IllegalArgumentException", "<init>", _ :: rest
    | "java/lang/IllegalStateException", "<init>", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/lean/JvmExceptionFixtures", "<init>", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    match cls, method, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "checkNotNullParameter", _ :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/lean/JvmExceptionFixtures", "externalCallPlaceholder", .i32 x :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (x + 5) :: rest })
    | _, _, _ => .inr none
}
        """.trimIndent(),
    )
}

private fun buildValidExceptionProofsLean(): String = buildString {
    appendLine(buildCommonHooksLean())
    appendLine()
    appendLine("namespace ExcProofs")
    appendLine()
    appendLine("theorem init_ok :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20")
    appendLine("      ExcBytecode.com_alexvanyo_composelife_lean_JvmExceptionFixtures_prog")
    appendLine("      (Jvm.initJvmState [(0, .heapRef 0)] (heap := ())")
    appendLine("        (jvmHeap := (({} : Jvm.JvmHeap Empty).alloc")
    appendLine("          (.instance \"com/alexvanyo/composelife/lean/JvmExceptionFixtures\" [])).2)) =")
    appendLine("      some (.unit, st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem clinit_ok :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20 ExcBytecode.clinit_JvmExceptionFixtures_prog")
    appendLine("      (Jvm.initJvmState [] (heap := ())) = some (.unit, st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem externalCallPlaceholder_ok :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20 ExcBytecode.externalCallPlaceholder_prog")
    appendLine("      (Jvm.initJvmState [(0, .i32 10)] (heap := ())) = some (.i32 15, st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_mode0 :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 0)] (heap := ())) =")
    appendLine("      some (.returned (.i32 100), st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_mode1_catches_iae :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 1)] (heap := ())) =")
    appendLine("      some (.returned (.i32 1), st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_mode2_catches_supertype_runtime :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 2)] (heap := ())) =")
    appendLine("      some (.returned (.i32 2), st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_mode3_uncaught_escapes :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 3)] (heap := ())) =")
    appendLine("      some (.thrown (.heapRef 0), st') := ⟨_, rfl⟩")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_fast_matches :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 2)] (heap := ())) =")
    appendLine("      some (.returned (.i32 2), st') := by")
    appendLine("  refine ⟨_, Jvm.runJvmResWithHandlers_of_fast0 excHooks")
    appendLine("    ExcBytecode.tryCatchMultiHandler_handlers")
    appendLine("    (fun _ _ => none) 100 ExcBytecode.tryCatchMultiHandler_prog _ _ rfl rfl⟩")
    appendLine()
    appendLine("private def counterHeap : Jvm.JvmHeap Empty :=")
    appendLine("  (({} : Jvm.JvmHeap Empty).alloc")
    appendLine("    (.instance \"com/alexvanyo/composelife/lean/ExceptionCounter\"")
    appendLine("      [(\"count\", .i32 10)])).2")
    appendLine()
    appendLine("theorem tryFinallyAndRethrow_normal_runs_finally :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryFinallyAndRethrow_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryFinallyAndRethrow_prog")
    appendLine("      (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 0)] (heap := ()) (jvmHeap := counterHeap)) =")
    appendLine("      some (.returned (.i32 42), st') ∧")
    appendLine("      st'.jvmHeap.get? 0 =")
    appendLine("        some (.instance \"com/alexvanyo/composelife/lean/ExceptionCounter\"")
    appendLine("          [(\"count\", .i32 11)]) := by")
    appendLine("  exact ⟨_, rfl, rfl⟩")
    appendLine()
    appendLine("theorem tryFinallyAndRethrow_throw_runs_finally_and_rethrows :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryFinallyAndRethrow_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryFinallyAndRethrow_prog")
    appendLine("      (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 1)] (heap := ()) (jvmHeap := counterHeap)) =")
    appendLine("      some (.thrown (.heapRef 1), st') ∧")
    appendLine("      st'.jvmHeap.get? 0 =")
    appendLine("        some (.instance \"com/alexvanyo/composelife/lean/ExceptionCounter\"")
    appendLine("          [(\"count\", .i32 11)]) := by")
    appendLine("  exact ⟨_, rfl, rfl⟩")
    appendLine()
    appendLine("theorem nestedTryCatch_paths :")
    appendLine("    (∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.nestedTryCatch_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.nestedTryCatch_prog (Jvm.initJvmState [(0, .i32 0)] (heap := ())) =")
    appendLine("      some (.returned (.i32 7), st')) ∧")
    appendLine("    (∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.nestedTryCatch_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.nestedTryCatch_prog (Jvm.initJvmState [(0, .i32 1)] (heap := ())) =")
    appendLine("      some (.returned (.i32 10), st')) ∧")
    appendLine("    (∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.nestedTryCatch_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.nestedTryCatch_prog (Jvm.initJvmState [(0, .i32 2)] (heap := ())) =")
    appendLine("      some (.returned (.i32 20), st')) :=")
    appendLine("  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩")
    appendLine()
    appendLine("private def throwingCallHook : Jvm.JvmThrowHook Empty Unit := fun st instr =>")
    appendLine("  match instr with")
    appendLine("  | .invokestatic \"com/alexvanyo/composelife/lean/JvmExceptionFixtures\"")
    appendLine("      \"externalCallPlaceholder\" _ =>")
    appendLine("      let (addr, jh') := st.jvmHeap.alloc (.instance \"java/lang/IllegalStateException\" [])")
    appendLine("      some (.heapRef addr, jh', st.heap)")
    appendLine("  | _ => none")
    appendLine()
    appendLine("theorem tryCatchAroundCall_normal_and_thrown_hook :")
    appendLine("    (∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchAroundCall_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchAroundCall_prog (Jvm.initJvmState [(0, .i32 10)] (heap := ())) =")
    appendLine("      some (.returned (.i32 15), st')) ∧")
    appendLine("    (∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchAroundCall_handlers throwingCallHook")
    appendLine("      100 ExcBytecode.tryCatchAroundCall_prog (Jvm.initJvmState [(0, .i32 10)] (heap := ())) =")
    appendLine("      some (.returned (.i32 99), st')) :=")
    appendLine("  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩")
    appendLine()
    appendLine("theorem null_athrow_fails_closed :")
    appendLine("    Jvm.dispatchException excHooks [Jvm.JvmExceptionHandler.mk 0 10 5 none]")
    appendLine("      3 (Jvm.initJvmState [] (heap := ())) .null = none :=")
    appendLine("  rfl")
    appendLine()
    appendLine("end ExcProofs")
    appendLine()
    appendLine("#audit_jvm_equiv_axioms ExcProofs ExcBytecode")
}

private fun buildTacticProofsLean(): String = buildString {
    appendLine(buildCommonHooksLean(extraImport = "Jvm.Tactics"))
    appendLine()
    appendLine("namespace TacticProofs")
    appendLine()
    appendLine("theorem init_tactic :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20")
    appendLine("      ExcBytecode.com_alexvanyo_composelife_lean_JvmExceptionFixtures_prog")
    appendLine("      (Jvm.initJvmState [(0, .heapRef 0)] (heap := ())")
    appendLine("        (jvmHeap := (({} : Jvm.JvmHeap Empty).alloc")
    appendLine("          (.instance \"com/alexvanyo/composelife/lean/JvmExceptionFixtures\" [])).2)) =")
    appendLine("      some (.unit, st') := by")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("theorem clinit_tactic :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20 ExcBytecode.clinit_JvmExceptionFixtures_prog")
    appendLine("      (Jvm.initJvmState [] (heap := ())) = some (.unit, st') := by")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("theorem externalCallPlaceholder_symbolic_tactic (x : UInt32) :")
    appendLine("    ∃ st', Jvm.runJvmRes excHooks 20 ExcBytecode.externalCallPlaceholder_prog")
    appendLine("      (Jvm.initJvmState [(0, .i32 x)] (heap := ())) = some (.i32 (x + 5), st') := by")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("theorem tryCatchMultiHandler_step_to_tactic :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchMultiHandler_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchMultiHandler_prog (Jvm.initJvmState [(0, .i32 2)] (heap := ())) =")
    appendLine("      some (.returned (.i32 2), st') := by")
    appendLine("  jvm_to_fast")
    appendLine("  jvm_step_to 2")
    appendLine("  jvm_step_n 2")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("private def symCounterHeap (c : UInt32) : Jvm.JvmHeap Empty :=")
    appendLine("  (({} : Jvm.JvmHeap Empty).alloc")
    appendLine("    (.instance \"com/alexvanyo/composelife/lean/ExceptionCounter\" [(\"count\", .i32 c)])).2")
    appendLine()
    appendLine("theorem tryFinallyAndRethrow_symbolic_tactic (c : UInt32) (shouldThrow : Bool) :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryFinallyAndRethrow_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryFinallyAndRethrow_prog")
    appendLine("      (Jvm.initJvmState [(0, .heapRef 0), (1, .i32 (if shouldThrow then 1 else 0))]")
    appendLine("        (heap := ()) (jvmHeap := symCounterHeap c)) =")
    appendLine("      some (if shouldThrow then .thrown (.heapRef 1) else .returned (.i32 42), st') ∧")
    appendLine("      st'.jvmHeap.get? 0 =")
    appendLine("        some (.instance \"com/alexvanyo/composelife/lean/ExceptionCounter\"")
    appendLine("          [(\"count\", .i32 (c + 1))]) := by")
    appendLine("  cases shouldThrow <;> (jvm_auto_step; rfl)")
    appendLine()
    appendLine("theorem nestedTryCatch_tactic :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.nestedTryCatch_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.nestedTryCatch_prog (Jvm.initJvmState [(0, .i32 1)] (heap := ())) =")
    appendLine("      some (.returned (.i32 10), st') := by")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("theorem tryCatchAroundCall_symbolic_tactic (x : UInt32) :")
    appendLine("    ∃ st', Jvm.runJvmResWithHandlers excHooks")
    appendLine("      ExcBytecode.tryCatchAroundCall_handlers (fun _ _ => none)")
    appendLine("      100 ExcBytecode.tryCatchAroundCall_prog (Jvm.initJvmState [(0, .i32 x)] (heap := ())) =")
    appendLine("      some (.returned (.i32 (x + 5)), st') := by")
    appendLine("  jvm_auto_step")
    appendLine()
    appendLine("end TacticProofs")
    appendLine()
    appendLine("#audit_jvm_equiv_axioms TacticProofs ExcBytecode")
}

private fun buildAdversarialExceptionProofLean(badTheorem: String): String = buildString {
    appendLine(buildCommonHooksLean())
    appendLine()
    appendLine("namespace AdvProof")
    appendLine(badTheorem)
    appendLine("end AdvProof")
}

private fun leanEnvWith(jvmLeanDir: Path, libDir: Path, sysroot: String): Map<String, String> {
    runExcCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    val baseLeanPath = runExcCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "env", "printenv", "LEAN_PATH"),
    ).trim()
    return mapOf(
        "LEAN_PATH" to listOf(
            libDir.toString(),
            jvmLeanDir.resolve(".lake/build/lib/lean").toString(),
            baseLeanPath,
        ).filter { it.isNotEmpty() }.joinToString(":"),
        "LEAN_SYSROOT" to sysroot,
    )
}

private fun findRepoRootForExcTest(): Path {
    var current: Path? = Path.of(System.getProperty("user.dir")).toAbsolutePath()
    while (current != null) {
        if (current.resolve("script/jvm-bytecode2lean.py").exists() &&
            current.resolve("jvm-lean/lakefile.toml").exists()
        ) {
            return current
        }
        current = current.parent
    }
    error("Unable to locate repository root containing jvm-lean and script/jvm-bytecode2lean.py")
}

private fun runExcCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
    val pb = ProcessBuilder(command)
        .directory(workingDir.toFile())
        .redirectErrorStream(true)
    pb.environment().putAll(env)
    val process = pb.start()
    val output = process.inputStream.bufferedReader().readText()
    val exitCode = process.waitFor()
    assertEquals(
        0,
        exitCode,
        "Command `${command.joinToString(" ")}` in $workingDir failed (exit $exitCode):\n$output",
    )
    return output
}

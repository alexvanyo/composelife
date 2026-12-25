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

@file:Suppress("MagicNumber", "TooGenericExceptionCaught")

package com.alexvanyo.composelife.lean

import java.nio.file.Files
import java.nio.file.Path
import kotlin.coroutines.Continuation
import kotlin.coroutines.CoroutineContext
import kotlin.coroutines.EmptyCoroutineContext
import kotlin.coroutines.cancellation.CancellationException
import kotlin.coroutines.intrinsics.COROUTINE_SUSPENDED
import kotlin.coroutines.intrinsics.suspendCoroutineUninterceptedOrReturn
import kotlin.coroutines.startCoroutine
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertIs
import kotlin.test.assertTrue

internal class CoroResource(@JvmField var lockCount: Int = 0, @JvmField var completedSteps: Int = 0)

internal class CoroCounter(@JvmField var value: Int = 0)

internal class SuspendGate {
    var pendingCont: Continuation<Int>? = null
    var lastTag: Int = -1

    suspend fun awaitInt(tag: Int): Int = suspendCoroutineUninterceptedOrReturn { cont ->
        lastTag = tag
        pendingCont = cont
        COROUTINE_SUSPENDED
    }
}

internal object JvmCoroutineFixtures {
    suspend fun guardedTwoStep(resource: CoroResource, gate: SuspendGate): Int {
        resource.lockCount += 1
        try {
            val a = gate.awaitInt(1)
            resource.completedSteps += 1
            val b = gate.awaitInt(2)
            resource.completedSteps += 1
            return a + b
        } finally {
            resource.lockCount -= 1
        }
    }

    suspend fun cooperativeIncrement(counter: CoroCounter, gate: SuspendGate, tag1: Int, tag2: Int): Int {
        val a = gate.awaitInt(tag1)
        counter.value += a
        val b = gate.awaitInt(tag2)
        counter.value += b
        return counter.value
    }
}

/**
 * End-to-end verification tests for the cooperative coroutine scheduler (`jvm-lean/Jvm/Coroutines.lean`)
 * running directly over `kotlinc`-compiled `ContinuationImpl` state-machine bytecode and exception tables.
 */
class JvmCoroutineSchedulerTests {
    @Test
    fun cooperative_scheduler_cancellation_and_interleaving_match_live_hotspot() {
        // 1. Live HotSpot sanity checks for normal completion & cancellation at every suspension point.
        run {
            val res = CoroResource()
            val gate = SuspendGate()
            var outcome: Result<Int>? = null
            suspend { JvmCoroutineFixtures.guardedTwoStep(res, gate) }.startCoroutine(
                object : Continuation<Int> {
                    override val context: CoroutineContext = EmptyCoroutineContext
                    override fun resumeWith(result: Result<Int>) {
                        outcome = result
                    }
                },
            )
            assertEquals(1, res.lockCount)
            assertEquals(0, res.completedSteps)
            gate.pendingCont!!.resumeWith(Result.success(10))
            assertEquals(1, res.lockCount)
            assertEquals(1, res.completedSteps)
            gate.pendingCont!!.resumeWith(Result.success(32))
            assertEquals(0, res.lockCount)
            assertEquals(2, res.completedSteps)
            assertEquals(42, outcome!!.getOrThrow())
        }

        // Cancel at suspension point 1 -> finally unlocks, completedSteps stays 0.
        run {
            val res = CoroResource()
            val gate = SuspendGate()
            var outcome: Result<Int>? = null
            suspend { JvmCoroutineFixtures.guardedTwoStep(res, gate) }.startCoroutine(
                object : Continuation<Int> {
                    override val context: CoroutineContext = EmptyCoroutineContext
                    override fun resumeWith(result: Result<Int>) {
                        outcome = result
                    }
                },
            )
            assertEquals(1, res.lockCount)
            gate.pendingCont!!.resumeWith(Result.failure(CancellationException("cancel-1")))
            assertEquals(0, res.lockCount)
            assertEquals(0, res.completedSteps)
            assertIs<CancellationException>(outcome!!.exceptionOrNull())
        }

        // Cancel at suspension point 2 -> finally unlocks, completedSteps stays 1.
        run {
            val res = CoroResource()
            val gate = SuspendGate()
            var outcome: Result<Int>? = null
            suspend { JvmCoroutineFixtures.guardedTwoStep(res, gate) }.startCoroutine(
                object : Continuation<Int> {
                    override val context: CoroutineContext = EmptyCoroutineContext
                    override fun resumeWith(result: Result<Int>) {
                        outcome = result
                    }
                },
            )
            gate.pendingCont!!.resumeWith(Result.success(10))
            assertEquals(1, res.lockCount)
            assertEquals(1, res.completedSteps)
            gate.pendingCont!!.resumeWith(Result.failure(CancellationException("cancel-2")))
            assertEquals(0, res.lockCount)
            assertEquals(1, res.completedSteps)
            assertIs<CancellationException>(outcome!!.exceptionOrNull())
        }

        // 2. Live HotSpot sanity check for two cooperatively interleaved coroutines on a shared counter.
        run {
            val counter = CoroCounter(0)
            val gateA = SuspendGate()
            val gateB = SuspendGate()
            var outA: Result<Int>? = null
            var outB: Result<Int>? = null
            suspend { JvmCoroutineFixtures.cooperativeIncrement(counter, gateA, 1, 2) }.startCoroutine(
                object : Continuation<Int> {
                    override val context: CoroutineContext = EmptyCoroutineContext
                    override fun resumeWith(result: Result<Int>) {
                        outA = result
                    }
                },
            )
            suspend { JvmCoroutineFixtures.cooperativeIncrement(counter, gateB, 3, 4) }.startCoroutine(
                object : Continuation<Int> {
                    override val context: CoroutineContext = EmptyCoroutineContext
                    override fun resumeWith(result: Result<Int>) {
                        outB = result
                    }
                },
            )
            // Interleaving A1 (+10) -> B1 (+100) -> A2 (+2) -> B2 (+3)
            gateA.pendingCont!!.resumeWith(Result.success(10))
            assertEquals(10, counter.value)
            gateB.pendingCont!!.resumeWith(Result.success(100))
            assertEquals(110, counter.value)
            gateA.pendingCont!!.resumeWith(Result.success(2))
            assertEquals(112, counter.value)
            assertEquals(112, outA!!.getOrThrow())
            gateB.pendingCont!!.resumeWith(Result.success(3))
            assertEquals(115, counter.value)
            assertEquals(115, outB!!.getOrThrow())
        }

        // 3. Lift real compiled JVM bytecode of JvmCoroutineFixtures & its ContinuationImpl classes
        //    and prove all cooperative scheduling, cancellation, and interleaving theorems in Lean.
        val repoRoot = findRepoRootForCoroTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val auditor = LeanReplayAuditor.ensureBinary(repoRoot = repoRoot, leanDir = jvmLeanDir)
        val tempDir = Files.createTempDirectory("composelife-jvm-coro-")
        try {
            val bytecodeLean = tempDir.resolve("CoroBytecode.lean")
            liftCoroutineFixtures(repoRoot = repoRoot, tempDir = tempDir, outputLean = bytecodeLean)

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            val leanEnv = coroLeanEnvWith(jvmLeanDir = jvmLeanDir, libDir = libDir, sysroot = auditor.sysroot)

            runCoroCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    bytecodeLean.toString(),
                    "-o",
                    libDir.resolve("CoroBytecode.olean").toString(),
                ),
            )

            val proofLean = tempDir.resolve("CoroProofs.lean")
            proofLean.writeText(buildCoroProofsLean())
            runCoroCommand(
                workingDir = tempDir,
                env = leanEnv,
                command = listOf(
                    "lean",
                    "-DwarningAsError=true",
                    proofLean.toString(),
                    "-o",
                    libDir.resolve("CoroProofs.olean").toString(),
                ),
            )

            // Verify zero custom axioms and full lifted bytecode coverage via standalone
            // Lean.Replay auditor (`trustLevel := 0`) over both the cooperative scheduler
            // theorems and every lifted `JvmCoroutineFixtures` / `ContinuationImpl` program.
            val auditOut = LeanReplayAuditor.runAudit(
                workingDir = tempDir,
                env = leanEnv,
                auditor = auditor,
                args = listOf(
                    "--jvm-equiv",
                    "CoroProofs",
                    "--verif-ns",
                    "CoroProofs",
                    "--bytecode-ns",
                    "CoroBytecode",
                    "--bytecode-mod",
                    "CoroBytecode",
                ),
            )
            assertTrue(auditOut.contains("jvm-equiv OK"), "Expected jvm-equiv OK, got:\n$auditOut")
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    private fun liftCoroutineFixtures(repoRoot: Path, tempDir: Path, outputLean: Path) {
        val classResPaths = listOf(
            "com/alexvanyo/composelife/lean/JvmCoroutineFixtures.class",
            "com/alexvanyo/composelife/lean/JvmCoroutineFixtures\$guardedTwoStep\$1.class",
            "com/alexvanyo/composelife/lean/JvmCoroutineFixtures\$cooperativeIncrement\$1.class",
        )
        val cmd = mutableListOf(
            "python3",
            repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
        )
        for (resPath in classResPaths) {
            val bytes = javaClass.classLoader.getResourceAsStream(resPath)?.use { it.readBytes() }
            requireNotNull(bytes) { "Missing compiled coroutine fixture class $resPath" }
            val outFile = tempDir.resolve(resPath)
            Files.createDirectories(outFile.parent)
            outFile.writeBytes(bytes)
            cmd.add("--class-file")
            cmd.add(outFile.toString())
        }
        cmd.addAll(
            listOf(
                "--import",
                "Jvm.Semantics",
                "--namespace",
                "CoroBytecode",
                "--instr-type",
                "Jvm.JvmInstr",
                "--strict",
                "--qualify-names",
                "-o",
                outputLean.toString(),
            ),
        )
        runCoroCommand(workingDir = repoRoot, command = cmd)
    }
}

private fun buildCoroProofsLean(): String = """
import Jvm.Semantics
import Jvm.Coroutines
import Jvm.Audit
import CoroBytecode

namespace CoroProofs

open Jvm
open Jvm.Coroutines
open CoroBytecode

inductive CoroExt where
  | suspended
  | cancelEx
  | resultFailure (ex : CoroExt)
  | gateObj (gateId : Nat)
  | fixturesObj
  deriving Repr, DecidableEq

def coroIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  sup == "java/lang/Object" ||
  sup == "java/lang/Throwable" ||
  sup == "kotlin/coroutines/Continuation" ||
  (sup == "java/lang/Exception" &&
    (sub == "java/lang/IllegalStateException" ||
     sub == "java/util/concurrent/CancellationException")) ||
  (sup == "java/lang/RuntimeException" &&
    (sub == "java/lang/IllegalStateException" ||
     sub == "java/util/concurrent/CancellationException"))

def coroBeqRefExt : CoroExt → CoroExt → Option Bool
  | a, b => some (a == b)

def extractCoroFailure? : JvmVal CoroExt → Option (JvmVal CoroExt)
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- Base JVM hooks for lifted `JvmCoroutineFixtures` methods (`guardedTwoStep` and
`cooperativeIncrement`). Every suspension point (`SuspendGate.awaitInt`) yields
`COROUTINE_SUSPENDED`; `kotlinCoroStdStaticStep` handles `IntrinsicsKt`, `ResultKt`,
and `SpillingKt`; `Boxing.boxInt` and `Number.intValue` handle boxed `Int` results. -/
def coroExtClassOf : CoroExt → Option String
  | .gateObj _ => some "com/alexvanyo/composelife/lean/SuspendGate"
  | .fixturesObj => some "com/alexvanyo/composelife/lean/JvmCoroutineFixtures"
  | .cancelEx => some "java/util/concurrent/CancellationException"
  | .suspended => some "kotlin/coroutines/intrinsics/CoroutineSingletons"
  | .resultFailure _ => some "kotlin/Result${'$'}Failure"

def coroLeafHooks : JvmHooks CoroExt Unit := {
  isSubtypeOf := coroIsSubtypeOf
  checkInstanceOf := defaultCheckInstanceOf fun cls e =>
    match coroExtClassOf e with
    | some ec => coroIsSubtypeOf ec cls
    | none => false
  checkCast := defaultCheckCast fun cls e =>
    match coroExtClassOf e with
    | some ec => if coroIsSubtypeOf ec cls then some (.ext e) else none
    | none => none
  beqRefExt := coroBeqRefExt
  extDisjointFromHeap := fun _ => true
  stepNewClass := fun st cls =>
    let initFields : List (String × JvmVal CoroExt) :=
      if cls == "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}guardedTwoStep${'$'}1" then
        [("label", .i32 0), ("result", .null), ("L${'$'}0", .null), ("L${'$'}1", .null), ("I${'$'}0", .i32 0)]
      else if cls == "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}cooperativeIncrement${'$'}1" then
        [("label", .i32 0), ("result", .null), ("L${'$'}0", .null), ("L${'$'}1", .null),
         ("I${'$'}0", .i32 0), ("I${'$'}1", .i32 0), ("I${'$'}2", .i32 0)]
      else
        []
    let (addr, jh') := st.jvmHeap.alloc (.instance cls initFields)
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeSpecial := fun st cls method _desc =>
    match cls, method, st.stack with
    | "java/lang/Object", "<init>", _ :: rest
    | "java/lang/IllegalStateException", "<init>", _ :: _ :: rest
    | "com/alexvanyo/composelife/lean/JvmCoroutineFixtures", "<init>", _ :: rest
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  stepInvokeStatic := fun st cls method _desc =>
    match cls, method with
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", _
    | "kotlin/ResultKt", _
    | "kotlin/coroutines/jvm/internal/SpillingKt", _ =>
      match kotlinCoroStdStaticStep st method (.ext .suspended) with
      | some res => res
      | none => .inr none
    | "kotlin/coroutines/jvm/internal/Boxing", "boxInt" =>
      match st.stack with
      | .i32 v :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
      | _ => .inr none
    | _, _ => .inr none
  stepInvokeVirtual := fun st cls method _desc =>
    match cls, method, st.stack with
    | "com/alexvanyo/composelife/lean/SuspendGate", "awaitInt", _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | "java/lang/Number", "intValue", .boxedInt v :: rest
    | "java/lang/Integer", "intValue", .boxedInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
}

def coroBaseHooks : JvmHooks CoroExt Unit := {
  coroLeafHooks with
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, st.stack with
    | "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}guardedTwoStep${'$'}1", "<init>",
        cont :: this0 :: recv :: rest =>
      let stCall := initJvmState [(0, recv), (1, this0), (2, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_guardedTwoStep_1_init_prog stCall with
      | some (_, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}cooperativeIncrement${'$'}1", "<init>",
        cont :: this0 :: recv :: rest =>
      let stCall := initJvmState [(0, recv), (1, this0), (2, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_cooperativeIncrement_1_init_prog stCall with
      | some (_, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | _, _, _ => coroLeafHooks.stepInvokeSpecial st cls method desc
}

/-- `invokeSuspend` delegation hooks: executes `ContinuationImpl.invokeSuspend` bytecode,
dispatching `this${'$'}0.guardedTwoStep` and `this${'$'}0.cooperativeIncrement` directly into their lifted
state-machine bytecode and exception tables, and propagating any uncaught `.thrown` exception
out of `invokeSuspend` via `coroDelegateThrowHook`. -/
def coroDelegateThrowHook : JvmThrowHook CoroExt Unit := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "com/alexvanyo/composelife/lean/JvmCoroutineFixtures" "guardedTwoStep" _,
      cont :: gate :: res :: recv :: _ =>
    let stCall := initJvmState [(0, recv), (1, res), (2, gate), (3, cont)]
      (heap := st.heap) (jvmHeap := st.jvmHeap)
    match runJvmResWithHandlers coroBaseHooks
        JvmCoroutineFixtures_guardedTwoStep_handlers
        (coroThrowOnFailureHook extractCoroFailure?)
        120 JvmCoroutineFixtures_guardedTwoStep_prog stCall with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | .invokevirtual "com/alexvanyo/composelife/lean/JvmCoroutineFixtures" "cooperativeIncrement" _,
      cont :: t2 :: t1 :: gate :: cnt :: recv :: _ =>
    let stCall := initJvmState [(0, recv), (1, cnt), (2, gate), (3, t1), (4, t2), (5, cont)]
      (heap := st.heap) (jvmHeap := st.jvmHeap)
    match runJvmResWithHandlers coroBaseHooks
        []
        (coroThrowOnFailureHook extractCoroFailure?)
        120 JvmCoroutineFixtures_cooperativeIncrement_prog stCall with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none
  | _, _ => none

def coroResumeHooks : JvmHooks CoroExt Unit := {
  coroBaseHooks with
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, st.stack with
    | "com/alexvanyo/composelife/lean/JvmCoroutineFixtures", "guardedTwoStep",
        cont :: gate :: res :: recv :: rest =>
      let stCall := initJvmState [(0, recv), (1, res), (2, gate), (3, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match runJvmResWithHandlers coroBaseHooks
          JvmCoroutineFixtures_guardedTwoStep_handlers
          (coroThrowOnFailureHook extractCoroFailure?)
          120 JvmCoroutineFixtures_guardedTwoStep_prog stCall with
      | some (.returned retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | _ => .inr none
    | "com/alexvanyo/composelife/lean/JvmCoroutineFixtures", "cooperativeIncrement",
        cont :: t2 :: t1 :: gate :: cnt :: recv :: rest =>
      let stCall := initJvmState [(0, recv), (1, cnt), (2, gate), (3, t1), (4, t2), (5, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match runJvmResWithHandlers coroBaseHooks
          []
          (coroThrowOnFailureHook extractCoroFailure?)
          120 JvmCoroutineFixtures_cooperativeIncrement_prog stCall with
      | some (.returned retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | _ => .inr none
    | _, _, _ => coroBaseHooks.stepInvokeVirtual st cls method desc
}

def coroSchedCfg : SchedulerConfig CoroExt Unit := {
  hooks := coroResumeHooks
  lookupProgram := fun
    | "guardedTwoStep" =>
      some {
        prog := JvmCoroutineFixtures_guardedTwoStep_1_invokeSuspend_prog
        handlers := []
        fuel := 40
      }
    | "cooperativeIncrement" =>
      some {
        prog := JvmCoroutineFixtures_cooperativeIncrement_1_invokeSuspend_prog
        handlers := []
        fuel := 40
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := extractCoroFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .suspended, .ext .suspended => true
    | _, _ => false
  baseThrowHook := coroDelegateThrowHook
}

/-! ### 1. Guarded Two-Step Coroutine: Initial Suspension & All Cancellation Points -/

/-- Starting `guardedTwoStep` from `label = 0` runs the real lifted bytecode, increments
`resource.lockCount` to `1`, allocates `${'$'}guardedTwoStep${'$'}1` at heap address `1`, spills `L${'$'}0`/`L${'$'}1`
and `label = 1`, and returns `COROUTINE_SUSPENDED`. -/
def initialGuardedHeap : JvmHeap CoroExt :=
  let h0 : JvmHeap CoroExt := {}
  let (_, h1) := h0.alloc (.instance "com/alexvanyo/composelife/lean/CoroResource"
    [("lockCount", .i32 0), ("completedSteps", .i32 0)])
  h1

def startGuardedState? : Option (SchedulerState CoroExt Unit) :=
  let st0 := initJvmState
    [(0, .ext .fixturesObj), (1, .heapRef 0), (2, .ext (.gateObj 0)), (3, .null)]
    (heap := ()) (jvmHeap := initialGuardedHeap)
  match runJvmResWithHandlers coroBaseHooks
      JvmCoroutineFixtures_guardedTwoStep_handlers
      (coroThrowOnFailureHook extractCoroFailure?)
      120 JvmCoroutineFixtures_guardedTwoStep_prog st0 with
  | some (.returned (.ext .suspended), endSt) =>
    some {
      tasks := [{
        id := 1
        parent? := some 0
        contRef := 1
        programKey := "guardedTwoStep"
        status := .suspended
      }, {
        id := 0
        parent? := none
        contRef := 99
        programKey := "parent"
        status := .suspended
      }]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .suspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

def readIntField? (jh : JvmHeap CoroExt) (addr : Nat) (field : String) : Option UInt32 :=
  match jh.get? addr with
  | some (.instance _ fields) =>
    match fields.find? (fun p => p.1 == field) with
    | some (_, .i32 v) => some v
    | _ => none
  | _ => none

def readLockCount? (jh : JvmHeap CoroExt) : Option UInt32 :=
  readIntField? jh 0 "lockCount"

def readCompletedSteps? (jh : JvmHeap CoroExt) : Option UInt32 :=
  readIntField? jh 0 "completedSteps"

/-- At the first suspension point, `lockCount = 1` and `completedSteps = 0`. -/
theorem guardedTwoStep_initialSuspend_acquiresLock :
    ∃ s0, startGuardedState? = some s0 ∧
      readLockCount? s0.jvmHeap = some 1 ∧
      readCompletedSteps? s0.jvmHeap = some 0 :=
  ⟨_, rfl, rfl, rfl⟩

/-- Schedule 0 (normal completion): resume `10` at step 1, resume `32` at step 2 -> returns
`boxedInt 42`, `lockCount = 0`, `completedSteps = 2`. -/
def normalSchedule : List (ScheduleAction CoroExt) := [
  .deliverResume 1 (.ok (.boxedInt 10)),
  .stepTask 1,
  .deliverResume 1 (.ok (.boxedInt 32)),
  .stepTask 1,
]

/-- Schedule 1 (cancel at suspension point 1): inject `CancellationException` -> `finally` runs
(`lockCount = 0`, `completedSteps = 0`) and coroutine terminates `.failed (.ext .cancelEx)`. -/
def cancelAtStep1Schedule : List (ScheduleAction CoroExt) := [
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

/-- Schedule 2 (cancel at suspension point 2): resume `10` at step 1, then inject
`CancellationException` at step 2 -> `finally` runs (`lockCount = 0`, `completedSteps = 1`). -/
def cancelAtStep2Schedule : List (ScheduleAction CoroExt) := [
  .deliverResume 1 (.ok (.boxedInt 10)),
  .stepTask 1,
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

theorem guardedTwoStep_normal_completesAndUnlocks :
    ∃ s0 sEnd, startGuardedState? = some s0 ∧
      runSchedule coroSchedCfg normalSchedule s0 = some sEnd ∧
      readLockCount? sEnd.jvmHeap = some 0 ∧
      readCompletedSteps? sEnd.jvmHeap = some 2 ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.boxedInt 42)) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem guardedTwoStep_cancelStep1_runsFinallyAndUnlocks :
    ∃ s0 sEnd, startGuardedState? = some s0 ∧
      runSchedule coroSchedCfg cancelAtStep1Schedule s0 = some sEnd ∧
      readLockCount? sEnd.jvmHeap = some 0 ∧
      readCompletedSteps? sEnd.jvmHeap = some 0 ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

theorem guardedTwoStep_cancelStep2_runsFinallyAndUnlocks :
    ∃ s0 sEnd, startGuardedState? = some s0 ∧
      runSchedule coroSchedCfg cancelAtStep2Schedule s0 = some sEnd ∧
      readLockCount? sEnd.jvmHeap = some 0 ∧
      readCompletedSteps? sEnd.jvmHeap = some 1 ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal resource-cleanup theorem: across ALL possible cancellation points (`0` = normal,
`1` = cancel at step 1, `2` = cancel at step 2), the lifted JVM `finally` block ALWAYS restores
`resource.lockCount = 0`. -/
theorem guardedTwoStep_allCancellationPoints_restoreLockCount (cancelPoint : Fin 3) :
    let sched := match cancelPoint.val with
      | 0 => normalSchedule
      | 1 => cancelAtStep1Schedule
      | _ => cancelAtStep2Schedule
    ∃ s0 sEnd, startGuardedState? = some s0 ∧
      runSchedule coroSchedCfg sched s0 = some sEnd ∧
      readLockCount? sEnd.jvmHeap = some 0 := by
  rcases cancelPoint with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    rcases guardedTwoStep_normal_completesAndUnlocks with ⟨s0, sEnd, h0, hrun, hlock, _, _⟩
    exact ⟨s0, sEnd, h0, hrun, hlock⟩
  | 1, _ =>
    rcases guardedTwoStep_cancelStep1_runsFinallyAndUnlocks with ⟨s0, sEnd, h0, hrun, hlock, _, _⟩
    exact ⟨s0, sEnd, h0, hrun, hlock⟩
  | 2, _ =>
    rcases guardedTwoStep_cancelStep2_runsFinallyAndUnlocks with ⟨s0, sEnd, h0, hrun, hlock, _, _⟩
    exact ⟨s0, sEnd, h0, hrun, hlock⟩

/-- Structured concurrency theorem: cancelling parent job `0` via `ScheduleAction.cancelTree 0`
propagates to suspended child coroutine `1`, whose next scheduler turn executes its lifted JVM
`finally` block and restores `resource.lockCount = 0`. -/
theorem structured_cancelTree_unwindsChildFinally :
    ∃ s0 sEnd, startGuardedState? = some s0 ∧
      runSchedule coroSchedCfg [.cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      readLockCount? sEnd.jvmHeap = some 0 ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Two Cooperatively Interleaved Coroutines on Shared `CoroCounter` -/

def initialTwoCoroState? : Option (SchedulerState CoroExt Unit) :=
  let h0 : JvmHeap CoroExt := {}
  let (_, h1) := h0.alloc (.instance "com/alexvanyo/composelife/lean/CoroCounter"
    [("value", .i32 0)])
  -- Start coroutine A (allocates continuation at addr 1)
  let stA0 := initJvmState
    [(0, .ext .fixturesObj), (1, .heapRef 0), (2, .ext (.gateObj 1)),
     (3, .i32 1), (4, .i32 2), (5, .null)]
    (heap := ()) (jvmHeap := h1)
  match runJvmResWithHandlers coroBaseHooks []
      (coroThrowOnFailureHook extractCoroFailure?)
      120 JvmCoroutineFixtures_cooperativeIncrement_prog stA0 with
  | some (.returned (.ext .suspended), stA1) =>
    -- Start coroutine B on the SAME shared jvmHeap (allocates continuation at addr 2)
    let stB0 := initJvmState
      [(0, .ext .fixturesObj), (1, .heapRef 0), (2, .ext (.gateObj 2)),
       (3, .i32 3), (4, .i32 4), (5, .null)]
      (heap := ()) (jvmHeap := stA1.jvmHeap)
    match runJvmResWithHandlers coroBaseHooks []
        (coroThrowOnFailureHook extractCoroFailure?)
        120 JvmCoroutineFixtures_cooperativeIncrement_prog stB0 with
    | some (.returned (.ext .suspended), stB1) =>
      some {
        tasks := [
          { id := 1, contRef := 1, programKey := "cooperativeIncrement", status := .suspended },
          { id := 2, contRef := 2, programKey := "cooperativeIncrement", status := .suspended },
        ]
        jvmHeap := stB1.jvmHeap
        heap := stB1.heap
        suspendedSentinel := .ext .suspended
        cancelExVal := .ext .cancelEx
      }
    | _ => none
  | _ => none

def readCounter? (jh : JvmHeap CoroExt) : Option UInt32 :=
  readIntField? jh 0 "value"

/-- Interleaving 1: `A1 (+10) -> B1 (+100) -> A2 (+2) -> B2 (+3)`. Matches live HotSpot:
`A` returns `112`, `B` returns `115`, final `counter.value = 115`. -/
def interleaveABAB : List (ScheduleAction CoroExt) := [
  .deliverResume 1 (.ok (.boxedInt 10)), .stepTask 1,
  .deliverResume 2 (.ok (.boxedInt 100)), .stepTask 2,
  .deliverResume 1 (.ok (.boxedInt 2)), .stepTask 1,
  .deliverResume 2 (.ok (.boxedInt 3)), .stepTask 2,
]

/-- Interleaving 2: `A1 (+10) -> B1 (+100) -> B2 (+3) -> A2 (+2)`.
`B` returns `113`, `A` returns `115`, final `counter.value = 115`. -/
def interleaveABBA : List (ScheduleAction CoroExt) := [
  .deliverResume 1 (.ok (.boxedInt 10)), .stepTask 1,
  .deliverResume 2 (.ok (.boxedInt 100)), .stepTask 2,
  .deliverResume 2 (.ok (.boxedInt 3)), .stepTask 2,
  .deliverResume 1 (.ok (.boxedInt 2)), .stepTask 1,
]

/-- Both cooperative interleavings over the shared `CoroCounter` preserve the total sum `115`,
while faithfully capturing interleaving-dependent per-coroutine return values (`112/115` vs `115/113`). -/
theorem cooperative_twoCoroutines_bothInterleavings_preserveSum :
    (∃ s0 s1, initialTwoCoroState? = some s0 ∧
      runSchedule coroSchedCfg interleaveABAB s0 = some s1 ∧
      readCounter? s1.jvmHeap = some 115 ∧
      (s1.findTask? 1).map (fun t => t.status) = some (.completed (.boxedInt 112)) ∧
      (s1.findTask? 2).map (fun t => t.status) = some (.completed (.boxedInt 115))) ∧
    (∃ s0 s2, initialTwoCoroState? = some s0 ∧
      runSchedule coroSchedCfg interleaveABBA s0 = some s2 ∧
      readCounter? s2.jvmHeap = some 115 ∧
      (s2.findTask? 1).map (fun t => t.status) = some (.completed (.boxedInt 115)) ∧
      (s2.findTask? 2).map (fun t => t.status) = some (.completed (.boxedInt 113))) :=
  ⟨⟨_, _, rfl, rfl, rfl, rfl, rfl⟩, ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩⟩

/-! ### 3. Direct Bytecode Audit Anchors for All 8 Lifted `CoroBytecode` Methods -/

private def initFixturesHeap : JvmHeap CoroExt :=
  let h0 : JvmHeap CoroExt := {}
  let (_, h1) := h0.alloc (.instance "com/alexvanyo/composelife/lean/JvmCoroutineFixtures" [])
  let (_, h2) := h1.alloc (.instance "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}guardedTwoStep${'$'}1"
    [("label", .i32 0), ("result", .null)])
  let (_, h3) := h2.alloc (.instance "com/alexvanyo/composelife/lean/JvmCoroutineFixtures${'$'}cooperativeIncrement${'$'}1"
    [("label", .i32 0), ("result", .null)])
  h3

theorem coroFixtures_init_and_clinit_equiv :
    (∃ st', runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_init_prog
      (initJvmState [(0, .heapRef 0)] (heap := ()) (jvmHeap := initFixturesHeap)) =
      some (.unit, st')) ∧
    (∃ st', runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_clinit_prog
      (initJvmState [] (heap := ())) = some (.unit, st')) ∧
    (∃ st', runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_guardedTwoStep_1_init_prog
      (initJvmState [(0, .heapRef 1), (1, .ext .fixturesObj), (2, .null)] (heap := ()) (jvmHeap := initFixturesHeap)) =
      some (.unit, st')) ∧
    (∃ st', runJvmRes coroLeafHooks 20 JvmCoroutineFixtures_cooperativeIncrement_1_init_prog
      (initJvmState [(0, .heapRef 2), (1, .ext .fixturesObj), (2, .null)] (heap := ()) (jvmHeap := initFixturesHeap)) =
      some (.unit, st')) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

theorem coroFixtures_stateMachines_direct_equiv :
    (∃ st', runJvmResWithHandlers coroBaseHooks JvmCoroutineFixtures_guardedTwoStep_handlers
      (coroThrowOnFailureHook extractCoroFailure?) 120 JvmCoroutineFixtures_guardedTwoStep_prog
      (initJvmState [(0, .ext .fixturesObj), (1, .heapRef 0), (2, .ext (.gateObj 0)), (3, .null)]
        (heap := ()) (jvmHeap := initialGuardedHeap)) =
      some (.returned (.ext .suspended), st')) ∧
    (∃ st', runJvmRes coroBaseHooks 120 JvmCoroutineFixtures_cooperativeIncrement_prog
      (initJvmState [(0, .ext .fixturesObj), (1, .heapRef 0), (2, .ext (.gateObj 1)),
                     (3, .i32 1), (4, .i32 2), (5, .null)]
        (heap := ()) (jvmHeap := (({} : JvmHeap CoroExt).alloc
          (.instance "com/alexvanyo/composelife/lean/CoroCounter" [("value", .i32 0)])).2)) =
      some (.ext .suspended, st')) ∧
    (∃ s0 st', startGuardedState? = some s0 ∧
      runJvmRes coroResumeHooks 40 JvmCoroutineFixtures_guardedTwoStep_1_invokeSuspend_prog
        (initJvmState [(0, .heapRef 1), (1, .boxedInt 10)] (heap := ()) (jvmHeap := s0.jvmHeap)) =
      some (.ext .suspended, st')) ∧
    (∃ s0 st', initialTwoCoroState? = some s0 ∧
      runJvmRes coroResumeHooks 40 JvmCoroutineFixtures_cooperativeIncrement_1_invokeSuspend_prog
        (initJvmState [(0, .heapRef 1), (1, .boxedInt 10)] (heap := ()) (jvmHeap := s0.jvmHeap)) =
      some (.ext .suspended, st')) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, _, rfl, rfl⟩, ⟨_, _, rfl, rfl⟩⟩

end CoroProofs

#audit_jvm_equiv_axioms CoroProofs CoroBytecode
""".trimIndent()

private fun coroLeanEnvWith(jvmLeanDir: Path, libDir: Path, sysroot: String): Map<String, String> {
    runCoroCommand(
        workingDir = jvmLeanDir,
        command = listOf("lake", "build"),
    )
    val baseLeanPath = runCoroCommand(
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

private fun findRepoRootForCoroTest(): Path {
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

private fun runCoroCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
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

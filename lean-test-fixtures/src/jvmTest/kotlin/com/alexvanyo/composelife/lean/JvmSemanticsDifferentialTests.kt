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

@file:Suppress("MagicNumber")

package com.alexvanyo.composelife.lean

import java.nio.file.Files
import java.nio.file.Path
import kotlin.io.path.exists
import kotlin.io.path.writeBytes
import kotlin.io.path.writeText
import kotlin.test.Test
import kotlin.test.assertEquals
import kotlin.test.assertTrue

private sealed interface LeanVal {
    data class I32(val value: Int) : LeanVal
    data class I64(val value: Long) : LeanVal
    data class F64(val value: Double) : LeanVal
    data class Str(val value: String) : LeanVal
}

private sealed interface ExpectedOutcome {
    data class I32(val value: Int) : ExpectedOutcome
    data class F32BitsI32(val bits: Int, val isNaN: Boolean) : ExpectedOutcome
    data class I64(val value: Long) : ExpectedOutcome
    data class F64Bits(val bits: Long, val isNaN: Boolean) : ExpectedOutcome
    data class Str(val value: String) : ExpectedOutcome
    data object FailClosed : ExpectedOutcome
}

private fun f32BitsOutcome(bits: Int): ExpectedOutcome =
    ExpectedOutcome.F32BitsI32(bits = bits, isNaN = java.lang.Float.intBitsToFloat(bits).isNaN())

private data class DiffCase(
    val label: String,
    val progName: String,
    val args: List<LeanVal>,
    val expected: ExpectedOutcome,
    val fuel: Int = 500,
)

/**
 * Differential test suite validating `script/jvm-bytecode2lean.py` and `jvm-lean/Jvm/Semantics.lean` directly against
 * the live HotSpot JVM. Each fixture method in [JvmDifferentialFixturesKt] is executed on HotSpot across boundary
 * inputs, its live compiled `.class` bytecode is lifted into Lean, and `Jvm.runJvm` is asserted to agree bit-for-bit
 * (and fail closed on JVM exceptions).
 */
class JvmSemanticsDifferentialTests {
    @Test
    fun jvm_lean_matches_live_hotspot_across_opcodes_and_builtins() {
        val cases = buildList {
            addIntegerCases(this)
            addFloatAndDoubleCases(this)
            addControlFlowAndArrayCases(this)
            addStdlibAndStringCases(this)
        }

        val repoRoot = findRepoRootForDiffTest()
        val jvmLeanDir = repoRoot.resolve("jvm-lean")
        val tempDir = Files.createTempDirectory("composelife-jvm-diff-")
        try {
            val classResPath = "com/alexvanyo/composelife/lean/JvmDifferentialFixturesKt.class"
            val classBytes = javaClass.classLoader.getResourceAsStream(classResPath)?.use { it.readBytes() }
            requireNotNull(classBytes) { "Missing compiled fixture class $classResPath" }
            val classFile = tempDir.resolve(classResPath)
            Files.createDirectories(classFile.parent)
            classFile.writeBytes(classBytes)

            val bytecodeLean = tempDir.resolve("DiffBytecode.lean")
            runCommand(
                workingDir = repoRoot,
                command = listOf(
                    "python3",
                    repoRoot.resolve("script/jvm-bytecode2lean.py").toString(),
                    "--class-file",
                    classFile.toString(),
                    "--import",
                    "Jvm.Semantics",
                    "--namespace",
                    "JvmDiff.Bytecode",
                    "--instr-type",
                    "Jvm.JvmInstr",
                    "--strict",
                    "--qualify-names",
                    "-o",
                    bytecodeLean.toString(),
                ),
            )

            val libDir = tempDir.resolve("lib")
            Files.createDirectories(libDir)
            ensureLakeBuilt(jvmLeanDir)
            val baseLeanPath = runCommand(
                workingDir = jvmLeanDir,
                command = listOf("lake", "env", "printenv", "LEAN_PATH"),
            ).trim()
            val leanEnv = mapOf(
                "LEAN_PATH" to listOf(
                    libDir.toString(),
                    jvmLeanDir.resolve(".lake/build/lib/lean").toString(),
                    baseLeanPath,
                ).filter { it.isNotEmpty() }.joinToString(":"),
            )

            runCommand(
                workingDir = jvmLeanDir,
                env = leanEnv,
                command = listOf(
                    "lake",
                    "env",
                    "lean",
                    "-DwarningAsError=true",
                    "-j",
                    "1",
                    "-M",
                    "3072",
                    "--root=$tempDir",
                    "-o",
                    libDir.resolve("DiffBytecode.olean").toString(),
                    bytecodeLean.toString(),
                ),
            )

            val runnerFile = tempDir.resolve("RunDiff.lean")
            runnerFile.writeText(buildDifferentialLeanDriver(cases))
            val output = runCommand(
                workingDir = jvmLeanDir,
                env = leanEnv,
                command = listOf(
                    "lake",
                    "env",
                    "lean",
                    "-j",
                    "1",
                    "-M",
                    "3072",
                    runnerFile.toString(),
                ),
            )
            assertTrue(
                output.contains("DIFF_OK:${cases.size}"),
                "Expected DIFF_OK:${cases.size} from Lean differential runner, got:\n$output",
            )
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }

    @Test
    fun compose_runtime_matches_updateChangedFlags_and_recomposition_lifecycle() {
        val repoRoot = findRepoRootForDiffTest()
        val composeLeanDir = repoRoot.resolve("compose-jvm-lean")
        val tempDir = Files.createTempDirectory("composelife-compose-diff-")
        try {
            ensureLakeBuilt(composeLeanDir)
            val baseLeanPath = runCommand(
                workingDir = composeLeanDir,
                command = listOf("lake", "env", "printenv", "LEAN_PATH"),
            ).trim()
            val leanEnv = mapOf(
                "LEAN_PATH" to listOf(
                    composeLeanDir.resolve(".lake/build/lib/lean").toString(),
                    baseLeanPath,
                ).filter { it.isNotEmpty() }.joinToString(":"),
            )
            val flagSamples = listOf(
                0,
                1,
                0x12492492,
                0x24924924,
                0x36DB6DB6,
                -1,
                0x15555555,
                0x2AAAAAAA,
                0x00012345,
            )
            val runnerFile = tempDir.resolve("RunComposeDiff.lean")
            runnerFile.writeText(buildComposeRuntimeDifferentialDriver(flagSamples))
            val output = runCommand(
                workingDir = composeLeanDir,
                env = leanEnv,
                command = listOf(
                    "lake",
                    "env",
                    "lean",
                    "-j",
                    "1",
                    "-M",
                    "3072",
                    runnerFile.toString(),
                ),
            )
            assertTrue(
                output.contains("COMPOSE_RUNTIME_DIFF_OK:${flagSamples.size}"),
                "Expected COMPOSE_RUNTIME_DIFF_OK:${flagSamples.size}, got:\n$output",
            )
        } finally {
            tempDir.toFile().deleteRecursively()
        }
    }
}

private fun addIntegerCases(cases: MutableList<DiffCase>) {
    val ints = listOf(0, 1, -1, 42, -42, Int.MAX_VALUE, Int.MIN_VALUE, 0x12345678, -0x76543210)
    for ((a, b, c) in listOf(
        Triple(0, 0, 0),
        Triple(17, -29, 5),
        Triple(Int.MAX_VALUE, 1, Int.MIN_VALUE),
        Triple(Int.MIN_VALUE, -1, 7),
    )) {
        cases += DiffCase(
            label = "i32Arith($a,$b,$c)",
            progName = "JvmDifferentialFixturesKt_diffI32Arith_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b), LeanVal.I32(c)),
            expected = ExpectedOutcome.I32(diffI32Arith(a, b, c)),
        )
    }
    for ((x, s) in listOf(
        0x80000001.toInt() to 1,
        -1 to 31,
        0x12345678 to 33,
        -12345 to -1,
        Int.MIN_VALUE to 0,
        Int.MIN_VALUE to 32,
    )) {
        cases += DiffCase(
            label = "i32Shifts($x,$s)",
            progName = "JvmDifferentialFixturesKt_diffI32Shifts_prog",
            args = listOf(LeanVal.I32(x), LeanVal.I32(s)),
            expected = ExpectedOutcome.I32(diffI32Shifts(x, s)),
        )
    }
    for ((a, b) in listOf(
        7 to 3,
        -7 to 3,
        7 to -3,
        -7 to -3,
        Int.MIN_VALUE to -1,
        Int.MIN_VALUE to 2,
        0 to -5,
    )) {
        cases += DiffCase(
            label = "i32Div($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI32Div_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = ExpectedOutcome.I32(diffI32Div(a, b)),
        )
        cases += DiffCase(
            label = "i32Rem($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI32Rem_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = ExpectedOutcome.I32(diffI32Rem(a, b)),
        )
    }
    cases += DiffCase(
        label = "i32Div(1,0) fail-closed",
        progName = "JvmDifferentialFixturesKt_diffI32Div_prog",
        args = listOf(LeanVal.I32(1), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "i32Rem(1,0) fail-closed",
        progName = "JvmDifferentialFixturesKt_diffI32Rem_prog",
        args = listOf(LeanVal.I32(1), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )

    for ((a, b) in listOf(
        0L to 0L,
        Long.MAX_VALUE to -1L,
        Long.MIN_VALUE to 1L,
        0x123456789ABCDEF0L to -0x0FEDCBA987654321L,
    )) {
        cases += DiffCase(
            label = "i64Arith($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI64Arith_prog",
            args = listOf(LeanVal.I64(a), LeanVal.I64(b)),
            expected = ExpectedOutcome.I64(diffI64Arith(a, b)),
        )
        cases += DiffCase(
            label = "i64Cmp($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI64Cmp_prog",
            args = listOf(LeanVal.I64(a), LeanVal.I64(b)),
            expected = ExpectedOutcome.I32(diffI64Cmp(a, b)),
        )
    }
    for (a in listOf(0L, 1L, -1L, 42L, -42L, Long.MAX_VALUE, Long.MIN_VALUE)) {
        cases += DiffCase(
            label = "i64Neg($a)",
            progName = "JvmDifferentialFixturesKt_diffI64Neg_prog",
            args = listOf(LeanVal.I64(a)),
            expected = ExpectedOutcome.I64(diffI64Neg(a)),
        )
    }
    for ((x, s) in listOf(
        Long.MIN_VALUE to 1,
        -1L to 63,
        0x123456789ABCDEF0L to 65,
        -9876543210L to -1,
    )) {
        cases += DiffCase(
            label = "i64Shifts($x,$s)",
            progName = "JvmDifferentialFixturesKt_diffI64Shifts_prog",
            args = listOf(LeanVal.I64(x), LeanVal.I32(s)),
            expected = ExpectedOutcome.I64(diffI64Shifts(x, s)),
        )
    }
    for ((a, b) in listOf(
        100L to 7L,
        -100L to 7L,
        100L to -7L,
        -100L to -7L,
        Long.MIN_VALUE to -1L,
    )) {
        cases += DiffCase(
            label = "i64Div($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI64Div_prog",
            args = listOf(LeanVal.I64(a), LeanVal.I64(b)),
            expected = ExpectedOutcome.I64(diffI64Div(a, b)),
        )
        cases += DiffCase(
            label = "i64Rem($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffI64Rem_prog",
            args = listOf(LeanVal.I64(a), LeanVal.I64(b)),
            expected = ExpectedOutcome.I64(diffI64Rem(a, b)),
        )
    }
    cases += DiffCase(
        label = "i64Div(1,0) fail-closed",
        progName = "JvmDifferentialFixturesKt_diffI64Div_prog",
        args = listOf(LeanVal.I64(1L), LeanVal.I64(0L)),
        expected = ExpectedOutcome.FailClosed,
    )
    for (x in ints) {
        cases += DiffCase(
            label = "intNarrowing($x)",
            progName = "JvmDifferentialFixturesKt_diffIntNarrowing_prog",
            args = listOf(LeanVal.I32(x)),
            expected = ExpectedOutcome.I32(diffIntNarrowing(x)),
        )
    }
}

private fun addFloatAndDoubleCases(cases: MutableList<DiffCase>) {
    val f32Samples = listOf(
        0.0f.toRawBits(),
        (-0.0f).toRawBits(),
        1.5f.toRawBits(),
        (-2.25f).toRawBits(),
        Float.MAX_VALUE.toRawBits(),
        (-Float.MAX_VALUE).toRawBits(),
        Float.POSITIVE_INFINITY.toRawBits(),
        Float.NEGATIVE_INFINITY.toRawBits(),
        Float.NaN.toRawBits(),
        Int.MAX_VALUE.toFloat().toRawBits(),
        Int.MIN_VALUE.toFloat().toRawBits(),
    )
    for ((a, b) in listOf(
        1.5f.toRawBits() to (-2.25f).toRawBits(),
        0.0f.toRawBits() to (-0.0f).toRawBits(),
        (-0.0f).toRawBits() to 0.0f.toRawBits(),
        Float.POSITIVE_INFINITY.toRawBits() to Float.NEGATIVE_INFINITY.toRawBits(),
        Float.NaN.toRawBits() to 1.0f.toRawBits(),
        1.0f.toRawBits() to 0.0f.toRawBits(),
    )) {
        cases += DiffCase(
            label = "f32Add($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF32AddBits_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = f32BitsOutcome(diffF32AddBits(a, b)),
        )
        cases += DiffCase(
            label = "f32Sub($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF32SubBits_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = f32BitsOutcome(diffF32SubBits(a, b)),
        )
        cases += DiffCase(
            label = "f32Mul($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF32MulBits_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = f32BitsOutcome(diffF32MulBits(a, b)),
        )
        cases += DiffCase(
            label = "f32Div($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF32DivBits_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = f32BitsOutcome(diffF32DivBits(a, b)),
        )
        cases += DiffCase(
            label = "f32CmpMask($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF32CmpMask_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = ExpectedOutcome.I32(diffF32CmpMask(a, b)),
        )
    }
    for (bits in f32Samples) {
        cases += DiffCase(
            label = "f32Neg($bits)",
            progName = "JvmDifferentialFixturesKt_diffF32NegBits_prog",
            args = listOf(LeanVal.I32(bits)),
            expected = f32BitsOutcome(diffF32NegBits(bits)),
        )
        cases += DiffCase(
            label = "f32ToInt($bits)",
            progName = "JvmDifferentialFixturesKt_diffF32ToInt_prog",
            args = listOf(LeanVal.I32(bits)),
            expected = ExpectedOutcome.I32(diffF32ToInt(bits)),
        )
        cases += DiffCase(
            label = "f32ToLong($bits)",
            progName = "JvmDifferentialFixturesKt_diffF32ToLong_prog",
            args = listOf(LeanVal.I32(bits)),
            expected = ExpectedOutcome.I64(diffF32ToLong(bits)),
        )
        val dOut = diffF32ToF64(bits)
        cases += DiffCase(
            label = "f32ToF64($bits)",
            progName = "JvmDifferentialFixturesKt_diffF32ToF64_prog",
            args = listOf(LeanVal.I32(bits)),
            expected = ExpectedOutcome.F64Bits(dOut.toRawBits(), dOut.isNaN()),
        )
    }
    for (x in listOf(0, 1, -1, 16777217, Int.MAX_VALUE, Int.MIN_VALUE)) {
        cases += DiffCase(
            label = "intToFloat($x)",
            progName = "JvmDifferentialFixturesKt_diffIntToFloatBits_prog",
            args = listOf(LeanVal.I32(x)),
            expected = ExpectedOutcome.I32(diffIntToFloatBits(x)),
        )
        val d = diffIntToDouble(x)
        cases += DiffCase(
            label = "intToDouble($x)",
            progName = "JvmDifferentialFixturesKt_diffIntToDouble_prog",
            args = listOf(LeanVal.I32(x)),
            expected = ExpectedOutcome.F64Bits(d.toRawBits(), d.isNaN()),
        )
    }
    // Single-rounding l2f edge cases (would double-round if converted via Double first).
    val longSamples = listOf(
        0L,
        1L,
        -1L,
        (1L shl 53) + 1L,
        0x0100000100000001L,
        -0x0100000100000001L,
        Long.MAX_VALUE,
        Long.MIN_VALUE,
    )
    for (x in longSamples) {
        cases += DiffCase(
            label = "longToFloat($x)",
            progName = "JvmDifferentialFixturesKt_diffLongToFloatBits_prog",
            args = listOf(LeanVal.I64(x)),
            expected = ExpectedOutcome.I32(diffLongToFloatBits(x)),
        )
        val d = diffLongToDouble(x)
        cases += DiffCase(
            label = "longToDouble($x)",
            progName = "JvmDifferentialFixturesKt_diffLongToDouble_prog",
            args = listOf(LeanVal.I64(x)),
            expected = ExpectedOutcome.F64Bits(d.toRawBits(), d.isNaN()),
        )
    }
    val f64Samples = listOf(
        0.0,
        -0.0,
        1.75,
        -3.5,
        Double.MAX_VALUE,
        -Double.MAX_VALUE,
        Double.POSITIVE_INFINITY,
        Double.NEGATIVE_INFINITY,
        Double.NaN,
    )
    for (d in f64Samples) {
        cases += DiffCase(
            label = "f64ToInt($d)",
            progName = "JvmDifferentialFixturesKt_diffF64ToInt_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.I32(diffF64ToInt(d)),
        )
        cases += DiffCase(
            label = "f64ToLong($d)",
            progName = "JvmDifferentialFixturesKt_diffF64ToLong_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.I64(diffF64ToLong(d)),
        )
        cases += DiffCase(
            label = "f64ToF32($d)",
            progName = "JvmDifferentialFixturesKt_diffF64ToF32Bits_prog",
            args = listOf(LeanVal.F64(d)),
            expected = f32BitsOutcome(diffF64ToF32Bits(d)),
        )
    }
    for ((a, b) in listOf(
        1.5 to -2.0,
        -0.0 to 0.0,
        Double.NaN to 1.0,
        Double.POSITIVE_INFINITY to 2.0,
    )) {
        val out = diffF64Arith(a, b)
        cases += DiffCase(
            label = "f64Arith($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF64Arith_prog",
            args = listOf(LeanVal.F64(a), LeanVal.F64(b)),
            expected = ExpectedOutcome.F64Bits(out.toRawBits(), out.isNaN()),
        )
        cases += DiffCase(
            label = "f64CmpMask($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffF64CmpMask_prog",
            args = listOf(LeanVal.F64(a), LeanVal.F64(b)),
            expected = ExpectedOutcome.I32(diffF64CmpMask(a, b)),
        )
    }
}

private fun addControlFlowAndArrayCases(cases: MutableList<DiffCase>) {
    for (x in listOf(-1, 0, 1, 2, 3, 4, 100)) {
        cases += DiffCase(
            label = "tableSwitch($x)",
            progName = "JvmDifferentialFixturesKt_diffTableSwitch_prog",
            args = listOf(LeanVal.I32(x)),
            expected = ExpectedOutcome.I32(diffTableSwitch(x)),
        )
    }
    for (x in listOf(-1000, -1, 0, 7, 42, 999999, 1000000)) {
        cases += DiffCase(
            label = "lookupSwitch($x)",
            progName = "JvmDifferentialFixturesKt_diffLookupSwitch_prog",
            args = listOf(LeanVal.I32(x)),
            expected = ExpectedOutcome.I32(diffLookupSwitch(x)),
        )
    }
    for (n in listOf(-3, 0, 1, 5, 12)) {
        cases += DiffCase(
            label = "loopSum($n)",
            progName = "JvmDifferentialFixturesKt_diffLoopSum_prog",
            args = listOf(LeanVal.I32(n)),
            expected = ExpectedOutcome.I32(diffLoopSum(n)),
        )
    }
    cases += DiffCase(
        label = "intArrayOps(4,2,99)",
        progName = "JvmDifferentialFixturesKt_diffIntArrayOps_prog",
        args = listOf(LeanVal.I32(4), LeanVal.I32(2), LeanVal.I32(99)),
        expected = ExpectedOutcome.I32(diffIntArrayOps(4, 2, 99)),
    )
    cases += DiffCase(
        label = "intArrayOps(-1,0,0) negative size fail-closed",
        progName = "JvmDifferentialFixturesKt_diffIntArrayOps_prog",
        args = listOf(LeanVal.I32(-1), LeanVal.I32(0), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "intArrayOps(2,2,0) OOB fail-closed",
        progName = "JvmDifferentialFixturesKt_diffIntArrayOps_prog",
        args = listOf(LeanVal.I32(2), LeanVal.I32(2), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "intArrayOps(2,-1,0) negative idx fail-closed",
        progName = "JvmDifferentialFixturesKt_diffIntArrayOps_prog",
        args = listOf(LeanVal.I32(2), LeanVal.I32(-1), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )
    for ((b, c) in listOf(0x7F to 0x0041, 0x80 to 0xFFFF, -1 to 0x1234)) {
        cases += DiffCase(
            label = "byteAndCharArray($b,$c)",
            progName = "JvmDifferentialFixturesKt_diffByteAndCharArray_prog",
            args = listOf(LeanVal.I32(b), LeanVal.I32(c)),
            expected = ExpectedOutcome.I32(diffByteAndCharArray(b, c)),
        )
    }
    cases += DiffCase(
        label = "longArrayOps",
        progName = "JvmDifferentialFixturesKt_diffLongArrayOps_prog",
        args = listOf(LeanVal.I64(1234567890123L), LeanVal.I64(-9876543210L)),
        expected = ExpectedOutcome.I64(diffLongArrayOps(1234567890123L, -9876543210L)),
    )
}

private fun addStdlibAndStringCases(cases: MutableList<DiffCase>) {
    for ((a, b) in listOf(
        -1 to 2,
        Int.MIN_VALUE to 3,
        0 to 1,
        42 to -1,
    )) {
        cases += DiffCase(
            label = "unsignedIntOps($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffUnsignedIntOps_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = ExpectedOutcome.I32(diffUnsignedIntOps(a, b)),
        )
    }
    for ((a, b) in listOf(
        -1L to 2L,
        Long.MIN_VALUE to 0L,
        0x123456789ABCDEF0L to -1L,
    )) {
        cases += DiffCase(
            label = "unsignedLongOps($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffUnsignedLongOps_prog",
            args = listOf(LeanVal.I64(a), LeanVal.I64(b)),
            expected = ExpectedOutcome.I32(diffUnsignedLongOps(a, b)),
        )
    }
    for ((a, b) in listOf(-5 to 3, Int.MIN_VALUE to -1, 7 to 7)) {
        cases += DiffCase(
            label = "mathI32($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffMathI32_prog",
            args = listOf(LeanVal.I32(a), LeanVal.I32(b)),
            expected = ExpectedOutcome.I32(diffMathI32(a, b)),
        )
    }
    for (a in listOf(0L, -1L, Long.MIN_VALUE, 123456789L)) {
        cases += DiffCase(
            label = "mathI64($a)",
            progName = "JvmDifferentialFixturesKt_diffMathI64_prog",
            args = listOf(LeanVal.I64(a)),
            expected = ExpectedOutcome.I64(diffMathI64(a)),
        )
    }
    for (bits in listOf(
        0.0f.toRawBits(),
        (-0.0f).toRawBits(),
        5.0f.toRawBits(),
        (-5.0f).toRawBits(),
        Float.NaN.toRawBits(),
    )) {
        cases += DiffCase(
            label = "mathSignumF32($bits)",
            progName = "JvmDifferentialFixturesKt_diffMathSignumF32Bits_prog",
            args = listOf(LeanVal.I32(bits)),
            expected = f32BitsOutcome(diffMathSignumF32Bits(bits)),
        )
    }
    for (d in listOf(-1.5, -0.0, 0.0, 2.9, Double.NaN)) {
        val fl = diffMathFloorF64(d)
        cases += DiffCase(
            label = "mathFloorF64($d)",
            progName = "JvmDifferentialFixturesKt_diffMathFloorF64_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.F64Bits(fl.toRawBits(), fl.isNaN()),
        )
        val sq = diffMathSqrtF64(d)
        cases += DiffCase(
            label = "mathSqrtF64($d)",
            progName = "JvmDifferentialFixturesKt_diffMathSqrtF64_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.F64Bits(sq.toRawBits(), sq.isNaN()),
        )
    }
    for ((v, lo, hi) in listOf(Triple(-5, 0, 10), Triple(5, 0, 10), Triple(20, 0, 10), Triple(7, 7, 7))) {
        cases += DiffCase(
            label = "coerceInI32($v,$lo,$hi)",
            progName = "JvmDifferentialFixturesKt_diffCoerceInI32_prog",
            args = listOf(LeanVal.I32(v), LeanVal.I32(lo), LeanVal.I32(hi)),
            expected = ExpectedOutcome.I32(diffCoerceInI32(v, lo, hi)),
        )
    }
    cases += DiffCase(
        label = "coerceInI32(5,10,0) inverted bounds fail-closed",
        progName = "JvmDifferentialFixturesKt_diffCoerceInI32_prog",
        args = listOf(LeanVal.I32(5), LeanVal.I32(10), LeanVal.I32(0)),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "stringOps",
        progName = "JvmDifferentialFixturesKt_diffStringOps_prog",
        args = listOf(LeanVal.Str("life"), LeanVal.Str("ok"), LeanVal.I32(-42)),
        expected = ExpectedOutcome.Str(diffStringOps("life", "ok", -42)),
    )
    cases += DiffCase(
        label = "utf8RoundTrip",
        progName = "JvmDifferentialFixturesKt_diffUtf8RoundTrip_prog",
        args = listOf(LeanVal.Str("Hello, λ!")),
        expected = ExpectedOutcome.Str(diffUtf8RoundTrip("Hello, λ!")),
    )
    cases += DiffCase(
        label = "charArrayConcat surrogate pair",
        progName = "JvmDifferentialFixturesKt_diffCharArrayConcat_prog",
        args = listOf(LeanVal.I32(0xD83D), LeanVal.I32(0xDE00)),
        expected = ExpectedOutcome.Str(diffCharArrayConcat(0xD83D, 0xDE00)),
    )
    cases += DiffCase(
        label = "charArrayConcat lone surrogate fail-closed",
        progName = "JvmDifferentialFixturesKt_diffCharArrayConcat_prog",
        args = listOf(LeanVal.I32(0xD800), LeanVal.I32(0x0041)),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "templateConcat makeConcatWithConstants",
        progName = "JvmDifferentialFixturesKt_diffTemplateConcat_prog",
        args = listOf(LeanVal.Str("gen"), LeanVal.I32(42)),
        expected = ExpectedOutcome.Str(diffTemplateConcat("gen", 42)),
    )
    for (idx in listOf(0, 1)) {
        cases += DiffCase(
            label = "objArrayStoreLoad($idx)",
            progName = "JvmDifferentialFixturesKt_diffObjArrayStoreLoad_prog",
            args = listOf(LeanVal.Str("alpha"), LeanVal.Str("beta"), LeanVal.I32(idx)),
            expected = ExpectedOutcome.Str(diffObjArrayStoreLoad("alpha", "beta", idx)),
        )
    }
    for (badIdx in listOf(-1, 2)) {
        cases += DiffCase(
            label = "objArrayStoreLoad($badIdx) OOB fail-closed",
            progName = "JvmDifferentialFixturesKt_diffObjArrayStoreLoad_prog",
            args = listOf(LeanVal.Str("alpha"), LeanVal.Str("beta"), LeanVal.I32(badIdx)),
            expected = ExpectedOutcome.FailClosed,
        )
    }
    cases += DiffCase(
        label = "objArrayStoreCompat(false)",
        progName = "JvmDifferentialFixturesKt_diffObjArrayStoreCompat_prog",
        args = listOf(LeanVal.I32(0)),
        expected = ExpectedOutcome.I32(diffObjArrayStoreCompat(false)),
    )
    cases += DiffCase(
        label = "objArrayStoreCompat(true) ArrayStoreException fail-closed",
        progName = "JvmDifferentialFixturesKt_diffObjArrayStoreCompat_prog",
        args = listOf(LeanVal.I32(1)),
        expected = ExpectedOutcome.FailClosed,
    )
    for ((a, b) in listOf("one" to "two", "same" to "same")) {
        cases += DiffCase(
            label = "collectionDedupAndIter($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffCollectionDedupAndIter_prog",
            args = listOf(LeanVal.Str(a), LeanVal.Str(b)),
            expected = ExpectedOutcome.Str(diffCollectionDedupAndIter(a, b)),
        )
    }
    for (newLen in listOf(1, 2, 3)) {
        cases += DiffCase(
            label = "arraysCopyAndPair($newLen)",
            progName = "JvmDifferentialFixturesKt_diffArraysCopyAndPair_prog",
            args = listOf(LeanVal.Str("left"), LeanVal.Str("right"), LeanVal.I32(newLen)),
            expected = ExpectedOutcome.Str(diffArraysCopyAndPair("left", "right", newLen)),
        )
    }
    cases += DiffCase(
        label = "arraysCopyAndPair(-1) negative size fail-closed",
        progName = "JvmDifferentialFixturesKt_diffArraysCopyAndPair_prog",
        args = listOf(LeanVal.Str("left"), LeanVal.Str("right"), LeanVal.I32(-1)),
        expected = ExpectedOutcome.FailClosed,
    )
    for (kind in listOf(0, 1, 2)) {
        cases += DiffCase(
            label = "instanceOfAndCast($kind)",
            progName = "JvmDifferentialFixturesKt_diffInstanceOfAndCast_prog",
            args = listOf(LeanVal.I32(kind)),
            expected = ExpectedOutcome.I32(diffInstanceOfAndCast(kind)),
        )
    }
    cases += DiffCase(
        label = "badCast fail-closed",
        progName = "JvmDifferentialFixturesKt_diffBadCastFailClosed_prog",
        args = emptyList(),
        expected = ExpectedOutcome.FailClosed,
    )
    cases += DiffCase(
        label = "throwFailClosed(false)",
        progName = "JvmDifferentialFixturesKt_diffThrowFailClosed_prog",
        args = listOf(LeanVal.I32(0)),
        expected = ExpectedOutcome.I32(diffThrowFailClosed(false)),
    )
    cases += DiffCase(
        label = "throwFailClosed(true) athrow fail-closed",
        progName = "JvmDifferentialFixturesKt_diffThrowFailClosed_prog",
        args = listOf(LeanVal.I32(1)),
        expected = ExpectedOutcome.FailClosed,
    )
    addExtendedJvmCases(cases)
}

private data class TypedArraySample(val bVal: Int, val sVal: Int, val fBits: Int, val dVal: Double)

private fun addExtendedJvmCases(cases: MutableList<DiffCase>) {
    for (sample in listOf(
        TypedArraySample(0, 1234, (2.5f).toRawBits(), 3.75),
        TypedArraySample(3, -32768, (-1.25f).toRawBits(), -0.5),
    )) {
        cases += DiffCase(
            label = "typedArrays(${sample.bVal},${sample.sVal},${sample.fBits},${sample.dVal})",
            progName = "JvmDifferentialFixturesKt_diffTypedArrays_prog",
            args = listOf(
                LeanVal.I32(sample.bVal),
                LeanVal.I32(sample.sVal),
                LeanVal.I32(sample.fBits),
                LeanVal.F64(sample.dVal),
            ),
            expected = ExpectedOutcome.I32(diffTypedArrays(sample.bVal, sample.sVal, sample.fBits, sample.dVal)),
        )
    }
    cases += DiffCase(
        label = "multiDimArrayAndJdkSubtypes",
        progName = "JvmDifferentialFixturesKt_diffMultiDimArrayAndJdkSubtypes_prog",
        args = emptyList(),
        expected = ExpectedOutcome.I32(diffMultiDimArrayAndJdkSubtypes()),
    )
    for ((same, a, b) in listOf(
        Triple(true, "abc", "abc"),
        Triple(false, "abc", "def"),
    )) {
        cases += DiffCase(
            label = "refEqAndAreEqual($same,$a,$b)",
            progName = "JvmDifferentialFixturesKt_diffRefEqAndAreEqual_prog",
            args = listOf(LeanVal.I32(if (same) 1 else 0), LeanVal.Str(a), LeanVal.Str(b)),
            expected = ExpectedOutcome.I32(diffRefEqAndAreEqual(same, a, b)),
        )
    }
    for (same in listOf(true, false)) {
        cases += DiffCase(
            label = "classLiteralAndInstanceOf($same)",
            progName = "JvmDifferentialFixturesKt_diffClassLiteralAndInstanceOf_prog",
            args = listOf(LeanVal.I32(if (same) 1 else 0)),
            expected = ExpectedOutcome.I32(diffClassLiteralAndInstanceOf(same)),
        )
    }
    for (d in listOf(-0.5, -1.9, 2147483647.9, -2147483648.0, 9223372036854775808.0)) {
        cases += DiffCase(
            label = "f64ToIntBoundary($d)",
            progName = "JvmDifferentialFixturesKt_diffF64ToInt_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.I32(diffF64ToInt(d)),
        )
        cases += DiffCase(
            label = "f64ToLongBoundary($d)",
            progName = "JvmDifferentialFixturesKt_diffF64ToLong_prog",
            args = listOf(LeanVal.F64(d)),
            expected = ExpectedOutcome.I64(diffF64ToLong(d)),
        )
    }
    for (f in listOf(-0.5f, -1.9f, -2147483648.0f, 2147483648.0f)) {
        cases += DiffCase(
            label = "f32ToIntBoundary($f)",
            progName = "JvmDifferentialFixturesKt_diffF32ToInt_prog",
            args = listOf(LeanVal.I32(f.toRawBits())),
            expected = ExpectedOutcome.I32(diffF32ToInt(f.toRawBits())),
        )
        cases += DiffCase(
            label = "f32ToLongBoundary($f)",
            progName = "JvmDifferentialFixturesKt_diffF32ToLong_prog",
            args = listOf(LeanVal.I32(f.toRawBits())),
            expected = ExpectedOutcome.I64(diffF32ToLong(f.toRawBits())),
        )
    }
    addWave7FremAndBuiltinsCases(cases)
}

private data class PrimitiveLongSample(val i: Int, val b: Boolean, val c: Int, val x: Long, val y: Int)

private fun addWave7FremAndBuiltinsCases(cases: MutableList<DiffCase>) {
    for ((a, b) in listOf(
        5.5f to 2.0f,
        -5.5f to 2.0f,
        5.5f to -2.0f,
        -2.0f to 2.0f,
        1.0f to 3.0f,
        2.5f to 3.0f,
        Float.MAX_VALUE to Float.MIN_VALUE,
        Float.MAX_VALUE to 3.0f,
        (3.0f * Float.MIN_VALUE) to (2.0f * Float.MIN_VALUE),
        -0.0f to 2.0f,
        1.0f to Float.POSITIVE_INFINITY,
        -1.0f to Float.NEGATIVE_INFINITY,
        1.0f to 0.0f,
        1.0f to -0.0f,
        Float.POSITIVE_INFINITY to 2.0f,
        Float.NaN to 2.0f,
        2.0f to Float.NaN,
    )) {
        cases += DiffCase(
            label = "frem($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffFremBits_prog",
            args = listOf(LeanVal.I32(a.toRawBits()), LeanVal.I32(b.toRawBits())),
            expected = f32BitsOutcome(diffFremBits(a.toRawBits(), b.toRawBits())),
        )
    }
    for ((a, b) in listOf(
        5.5 to 2.0,
        -5.5 to 2.0,
        -2.0 to 2.0,
        1.0 to 3.0,
        Double.MAX_VALUE to Double.MIN_VALUE,
        Double.MAX_VALUE to 3.0,
        (3.0 * Double.MIN_VALUE) to (2.0 * Double.MIN_VALUE),
        -0.0 to 2.0,
        1.0 to Double.POSITIVE_INFINITY,
        1.0 to 0.0,
        Double.POSITIVE_INFINITY to 2.0,
        Double.NaN to 2.0,
    )) {
        val res = diffDrem(a, b)
        cases += DiffCase(
            label = "drem($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffDrem_prog",
            args = listOf(LeanVal.F64(a), LeanVal.F64(b)),
            expected = ExpectedOutcome.F64Bits(res.toRawBits(), res.isNaN()),
        )
    }
    for ((a, b) in listOf(
        0.0f to -0.0f,
        -0.0f to 0.0f,
        -1.5f to 2.5f,
        Float.NaN to Float.POSITIVE_INFINITY,
        Float.NaN to Float.NaN,
        Float.NEGATIVE_INFINITY to Float.NaN,
        java.lang.Float.intBitsToFloat(0x7FC00001) to 0.0f,
    )) {
        cases += DiffCase(
            label = "floatBuiltins($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffFloatBuiltins_prog",
            args = listOf(LeanVal.I32(a.toRawBits()), LeanVal.I32(b.toRawBits())),
            expected = ExpectedOutcome.I32(diffFloatBuiltins(a.toRawBits(), b.toRawBits())),
        )
    }
    for ((a, b) in listOf(
        0.0 to -0.0,
        -0.0 to 0.0,
        -1.5 to 2.5,
        Double.NaN to Double.POSITIVE_INFINITY,
        Double.NaN to Double.NaN,
        Double.NEGATIVE_INFINITY to Double.NaN,
    )) {
        cases += DiffCase(
            label = "doubleBuiltins($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffDoubleBuiltins_prog",
            args = listOf(LeanVal.F64(a), LeanVal.F64(b)),
            expected = ExpectedOutcome.I32(diffDoubleBuiltins(a, b)),
        )
    }
    for (s in listOf(
        PrimitiveLongSample(42, true, 'A'.code, 0L, -10),
        PrimitiveLongSample(Int.MIN_VALUE, false, 0xFFFF, -1L, Int.MAX_VALUE),
        PrimitiveLongSample(0, true, 0, 0x0000000800000000L, 0),
        PrimitiveLongSample(-7, false, 'z'.code, Long.MIN_VALUE, -9),
    )) {
        cases += DiffCase(
            label = "primitiveAndLongBuiltins(${s.i},${s.b},${s.c},${s.x},${s.y})",
            progName = "JvmDifferentialFixturesKt_diffPrimitiveAndLongBuiltins_prog",
            args = listOf(
                LeanVal.I32(s.i),
                LeanVal.I32(if (s.b) 1 else 0),
                LeanVal.I32(s.c),
                LeanVal.I64(s.x),
                LeanVal.I32(s.y),
            ),
            expected = ExpectedOutcome.I32(diffPrimitiveAndLongBuiltins(s.i, s.b, s.c, s.x, s.y)),
        )
    }
    for ((a, b) in listOf(
        "" to "",
        "ComposeLife" to "ComposeLife",
        "ComposeLife" to "Other",
        "Hello, λ! 😀" to "Hello, λ! 😀",
        "Hello, λ! 😀" to "Hello, λ!",
    )) {
        cases += DiffCase(
            label = "stringHashAndEquals($a,$b)",
            progName = "JvmDifferentialFixturesKt_diffStringHashAndEquals_prog",
            args = listOf(LeanVal.Str(a), LeanVal.Str(b)),
            expected = ExpectedOutcome.I32(diffStringHashAndEquals(a, b)),
        )
    }
}

private fun buildDifferentialLeanDriver(cases: List<DiffCase>): String = buildString {
    appendLine("import Jvm.Semantics")
    appendLine("import DiffBytecode")
    appendLine()
    appendLine("open Jvm")
    appendLine("open JvmDiff.Bytecode")
    appendLine()
    appendLine("private def diffHooks : JvmHooks Empty Unit := {}")
    appendLine()
    appendLine("private inductive DiffExp where")
    appendLine("  | i32 (v : UInt32)")
    appendLine("  | f32BitsI32 (bits : UInt32) (isNaN : Bool)")
    appendLine("  | i64 (v : UInt64)")
    appendLine("  | f64Bits (bits : UInt64) (isNaN : Bool)")
    appendLine("  | str (s : String)")
    appendLine("  | failClosed")
    appendLine()
    appendLine("private structure DiffEntry where")
    appendLine("  label : String")
    appendLine("  prog : List JvmInstr")
    appendLine("  slots : List (Nat × JvmVal Empty)")
    appendLine("  fuel : Nat")
    appendLine("  expected : DiffExp")
    appendLine()
    appendLine("private def checkEntry (e : DiffEntry) : IO Unit := do")
    appendLine("  let res := runJvm diffHooks e.fuel e.prog (initJvmState e.slots .null () {})")
    appendLine("  match e.expected, res with")
    appendLine("  | .i32 exp, some (.i32 got) =>")
    appendLine("    if got != exp then")
    appendLine("      throw (IO.userError s!\"MISMATCH {e.label}: got i32 {got}, expected {exp}\")")
    appendLine("  | .f32BitsI32 expBits isNaN, some (.i32 got) =>")
    appendLine("    if isNaN then")
    appendLine("      if !(Float32.ofBits got).isNaN then")
    appendLine("        throw (IO.userError s!\"MISMATCH {e.label}: expected f32 NaN, got {got}\")")
    appendLine("    else if got != expBits then")
    appendLine("      throw (IO.userError s!\"MISMATCH {e.label}: got f32 bits {got}, expected {expBits}\")")
    appendLine("  | .i64 exp, some (.i64 got) =>")
    appendLine("    if got != exp then")
    appendLine("      throw (IO.userError s!\"MISMATCH {e.label}: got i64 {got}, expected {exp}\")")
    appendLine("  | .f64Bits expBits isNaN, some (.f64 got) =>")
    appendLine("    if isNaN then")
    appendLine("      if !got.isNaN then")
    appendLine("        throw (IO.userError s!\"MISMATCH {e.label}: expected NaN, got {got.toBits}\")")
    appendLine("    else if got.toBits != expBits then")
    appendLine("      throw (IO.userError s!\"MISMATCH {e.label}: got f64 bits {got.toBits}, expected {expBits}\")")
    appendLine("  | .str exp, some (.str got) =>")
    appendLine("    if got != exp then")
    appendLine("      throw (IO.userError s!\"MISMATCH {e.label}: got {repr got}, expected {repr exp}\")")
    appendLine("  | .failClosed, none => pure ()")
    appendLine("  | .failClosed, some _ =>")
    appendLine("    throw (IO.userError s!\"MISMATCH {e.label}: expected fail-closed, got some\")")
    appendLine("  | _, _ =>")
    appendLine("    throw (IO.userError s!\"MISMATCH {e.label}: unexpected result shape or none\")")
    appendLine()
    appendLine("private def checkCat2StackGuards : IO Unit := do")
    appendLine("  let st0 : JvmState Empty Unit := initJvmState [] .null () {}")
    appendLine("  match stepInstr diffHooks .dup { st0 with stack := [.i64 42] } with")
    appendLine("  | .inr none => pure ()")
    appendLine("  | _ => throw (IO.userError \"dup on cat-2 i64 must fail closed\")")
    appendLine("  match stepInstr diffHooks .pop { st0 with stack := [.f64 1.0] } with")
    appendLine("  | .inr none => pure ()")
    appendLine("  | _ => throw (IO.userError \"pop on cat-2 f64 must fail closed\")")
    appendLine(
        "  match stepInstr diffHooks (.instanceof \"java/lang/String\") " +
            "{ st0 with stack := [.heapRef 99] } with",
    )
    appendLine("  | .inr none => pure ()")
    appendLine("  | _ => throw (IO.userError \"instanceof on dangling heapRef must fail closed\")")
    appendLine(
        "  match stepInstr diffHooks (.instanceof \"java/lang/Object\") " +
            "{ st0 with stack := [.i32 7] } with",
    )
    appendLine("  | .inr none => pure ()")
    appendLine("  | _ => throw (IO.userError \"instanceof on primitive i32 must fail closed\")")
    appendLine(
        "  match stepInstr diffHooks (.instanceof \"java/lang/String\") " +
            "{ st0 with stack := [.null] } with",
    )
    appendLine("  | .inl (some st') =>")
    appendLine("    match st'.stack with")
    appendLine("    | [.i32 0] => pure ()")
    appendLine("    | _ => throw (IO.userError \"null instanceof must push 0\")")
    appendLine("  | _ => throw (IO.userError \"null instanceof must succeed with 0\")")
    appendLine()
    val chunks = cases.chunked(25)
    chunks.forEachIndexed { idx, chunk ->
        appendLine("private def diffBatch$idx : List DiffEntry := [")
        chunk.forEachIndexed { i, c ->
            val comma = if (i + 1 < chunk.size) "," else ""
            val expExpr = when (val exp = c.expected) {
                is ExpectedOutcome.I32 -> ".i32 (${Integer.toUnsignedString(exp.value)} : UInt32)"

                is ExpectedOutcome.F32BitsI32 ->
                    ".f32BitsI32 (${Integer.toUnsignedString(exp.bits)} : UInt32) ${exp.isNaN}"

                is ExpectedOutcome.I64 -> ".i64 (${java.lang.Long.toUnsignedString(exp.value)} : UInt64)"

                is ExpectedOutcome.F64Bits ->
                    ".f64Bits (${java.lang.Long.toUnsignedString(exp.bits)} : UInt64) ${exp.isNaN}"

                is ExpectedOutcome.Str -> ".str ${leanStringLiteral(exp.value)}"

                ExpectedOutcome.FailClosed -> ".failClosed"
            }
            appendLine(
                "  ⟨${leanStringLiteral(c.label)}, ${c.progName}, ${formatSlots(c.args)}, ${c.fuel}, $expExpr⟩$comma",
            )
        }
        appendLine("]")
        appendLine()
    }
    appendLine("private def runDiffChecks : IO Unit := do")
    appendLine("  checkCat2StackGuards")
    for (idx in chunks.indices) {
        appendLine("  for e in diffBatch$idx do checkEntry e")
    }
    appendLine("  IO.println \"DIFF_OK:${cases.size}\"")
    appendLine()
    appendLine("#eval runDiffChecks")
}

private fun buildComposeRuntimeDifferentialDriver(flagSamples: List<Int>): String = buildString {
    appendLine("import ComposerRuntime")
    appendLine()
    appendLine("open ComposeJvm.Compose")
    appendLine()
    appendLine("private def checkComposeRuntime : IO Unit := do")
    val updateChangedFlagsMethod = Class.forName("androidx.compose.runtime.RecomposeScopeImplKt")
        .getMethod("updateChangedFlags", Int::class.javaPrimitiveType)
    for (flags in flagSamples) {
        // Compare Lean's `ComposeJvm.Compose.updateChangedFlags` directly against the REAL compiled
        // `androidx.compose.runtime.RecomposeScopeImplKt.updateChangedFlags` executing on HotSpot.
        val expected = updateChangedFlagsMethod.invoke(null, flags) as Int
        val inU32 = Integer.toUnsignedString(flags)
        val expU32 = Integer.toUnsignedString(expected)
        appendLine("  if updateChangedFlags ($inU32 : UInt32) != ($expU32 : UInt32) then")
        appendLine("    throw (IO.userError \"updateChangedFlags mismatch for $flags\")")
    }
    appendLine("  let m0 : ComposerModel UInt32 := ComposerModel.initial true")
    appendLine("  let m1 := startRestartGroup m0 100")
    appendLine("  let (ch1, m2) := checkChangedSlot (· == ·) m1 42")
    appendLine("  if !ch1 then throw (IO.userError \"initial changed slot must be true\")")
    appendLine("  let (rem1, m3) := readRememberSlot m2")
    appendLine("  if rem1 != none then throw (IO.userError \"initial remember slot must be empty\")")
    appendLine("  let (sid, m4) := allocMutableState m3 7")
    appendLine("  let m5 := writeRememberSlot m4 (UInt32.ofNat sid)")
    appendLine("  let some (sv1, m6) := readMutableState m5 sid")
    appendLine("    | throw (IO.userError \"readMutableState failed\")")
    appendLine("  if sv1 != 7 then throw (IO.userError \"unexpected initial MutableState value\")")
    appendLine("  -- Sibling restart groups with identical key 200 must not collide")
    appendLine("  let s1a := startRestartGroup m6 200")
    appendLine("  let (_, s1b) := checkChangedSlot (· == ·) s1a 11")
    appendLine("  let (_, s1c) := endRestartGroup s1b")
    appendLine("  let s2a := startRestartGroup s1c 200")
    appendLine("  let (_, s2b) := checkChangedSlot (· == ·) s2a 22")
    appendLine("  let (_, s2c) := endRestartGroup s2b")
    appendLine("  -- Replace group branch switch must reset slots")
    appendLine("  let repA := startReplaceGroup (· == ·) s2c 301")
    appendLine("  let (_, repA1) := readRememberSlot repA")
    appendLine("  let repA2 := writeRememberSlot repA1 77")
    appendLine("  let some repAEnd := endReplaceGroup repA2 | throw (IO.userError \"endReplaceGroup failed\")")
    appendLine("  let (gp?, m7) := endRestartGroup repAEnd")
    appendLine("  let some gp := gp? | throw (IO.userError \"endRestartGroup must return group path\")")
    appendLine("  let m8 := setGroupRestartClosure m7 gp 999")
    appendLine("  if rootRestartClosure? m8 != some 999 then throw (IO.userError \"rootRestartClosure mismatch\")")
    appendLine("  -- Recomposition pass with unchanged param and clean state should skip even when flags&1 is set")
    appendLine("  let r0 := startRestartGroup (beginRecompose m8) 100")
    appendLine("  let (ch2, r1) := checkChangedSlot (· == ·) r0 42")
    appendLine("  if ch2 then throw (IO.userError \"unchanged slot must return false on recompose\")")
    appendLine(
        "  if shouldExecute? r1 false 0 != some false then throw (IO.userError \"clean unchanged group must skip\")",
    )
    appendLine(
        "  if shouldExecute? r1 false 1 != some false then " +
            "throw (IO.userError \"flags&1 must not force execution\")",
    )
    appendLine(
        "  if shouldExecute? r1 true 0 != some true then throw (IO.userError \"parametersChanged must execute\")",
    )
    appendLine("  let (_, r2) := endRestartGroup (skipToGroupEnd r1)")
    appendLine("  -- Verify replace group switch prunes nested descendant groups (no zombie resurrection)")
    appendLine("  let zn0 := startReplaceGroup (· == ·) (beginRecompose m8) 500")
    appendLine("  let znChild := startRestartGroup zn0 600")
    appendLine("  let (_, znChild1) := readRememberSlot znChild")
    appendLine("  let znChild2 := writeRememberSlot znChild1 777")
    appendLine("  let (_, znChildEnd) := endRestartGroup znChild2")
    appendLine("  let some znAEnd := endReplaceGroup znChildEnd | throw (IO.userError \"znA endReplaceGroup failed\")")
    appendLine("  let znB := startReplaceGroup (· == ·) (beginRecompose znAEnd) 501")
    appendLine("  let some znBEnd := endReplaceGroup znB | throw (IO.userError \"znB endReplaceGroup failed\")")
    appendLine("  let znA2 := startReplaceGroup (· == ·) (beginRecompose znBEnd) 500")
    appendLine("  let znChildAgain := startRestartGroup znA2 600")
    appendLine("  let (zombieVal, _) := readRememberSlot znChildAgain")
    appendLine(
        "  if zombieVal != none then " +
            "throw (IO.userError \"descendant zombie group resurrected\")",
    )
    appendLine("  -- Snapshot MutableState mutation must mark reader group dirty")
    appendLine("  let some w1 := writeMutableState (· == ·) r2 sid 8")
    appendLine("    | throw (IO.userError \"writeMutableState failed\")")
    appendLine("  let d0 := startRestartGroup (beginRecompose w1) 100")
    appendLine("  let (ch3, d1) := checkChangedSlot (· == ·) d0 42")
    appendLine("  if ch3 then throw (IO.userError \"param slot still unchanged\")")
    appendLine("  if shouldExecute? d1 false 0 != some true then throw (IO.userError \"dirty group must re-execute\")")
    appendLine("  let (rem2, d2) := readRememberSlot d1")
    appendLine("  if rem2 != some (UInt32.ofNat sid) then throw (IO.userError \"remember slot must hit on recompose\")")
    appendLine("  let some (sv2, d3) := readMutableState d2 sid")
    appendLine("    | throw (IO.userError \"readMutableState after write failed\")")
    appendLine("  if sv2 != 8 then throw (IO.userError \"expected updated MutableState value 8\")")
    appendLine("  -- Verify sibling groups retained independent slots (11 vs 22)")
    appendLine("  let rs1 := startRestartGroup d3 200")
    appendLine("  let (rs1Ch, rs1b) := checkChangedSlot (· == ·) rs1 11")
    appendLine("  if rs1Ch then throw (IO.userError \"sibling 1 slot corrupted\")")
    appendLine("  let (_, rs1c) := endRestartGroup rs1b")
    appendLine("  let rs2 := startRestartGroup rs1c 200")
    appendLine("  let (rs2Ch, rs2b) := checkChangedSlot (· == ·) rs2 22")
    appendLine("  if rs2Ch then throw (IO.userError \"sibling 2 slot corrupted\")")
    appendLine("  let (_, rs2c) := endRestartGroup rs2b")
    appendLine("  -- Verify replace group key switch clears branch A slot (77)")
    appendLine("  let repB := startReplaceGroup (· == ·) rs2c 302")
    appendLine("  let (repBVal, repB1) := readRememberSlot repB")
    appendLine("  if repBVal != none then throw (IO.userError \"replace group switch leaked branch A slot\")")
    appendLine("  let some repBEnd := endReplaceGroup repB1 | throw (IO.userError \"endReplaceGroup B failed\")")
    appendLine("  let (_, d4) := endRestartGroup repBEnd")
    appendLine("  let c0 := startRestartGroup (beginRecompose d4) 100")
    appendLine(
        "  if shouldExecute? c0 false 0 != some false then throw (IO.userError \"endRestartGroup must clear dirty\")",
    )
    appendLine("  IO.println \"COMPOSE_RUNTIME_DIFF_OK:${flagSamples.size}\"")
    appendLine()
    appendLine("#eval checkComposeRuntime")
}

private fun formatSlots(args: List<LeanVal>): String {
    var idx = 0
    val entries = buildList {
        for (arg in args) {
            when (arg) {
                is LeanVal.I32 -> {
                    add("($idx, .i32 (${Integer.toUnsignedString(arg.value)} : UInt32))")
                    idx += 1
                }

                is LeanVal.I64 -> {
                    add("($idx, .i64 (${java.lang.Long.toUnsignedString(arg.value)} : UInt64))")
                    idx += 2
                }

                is LeanVal.F64 -> {
                    val bits = java.lang.Long.toUnsignedString(arg.value.toRawBits())
                    add("($idx, .f64 (Float.ofBits ($bits : UInt64)))")
                    idx += 2
                }

                is LeanVal.Str -> {
                    add("($idx, .str ${leanStringLiteral(arg.value)})")
                    idx += 1
                }
            }
        }
    }
    return "[${entries.joinToString(", ")}]"
}

private fun leanStringLiteral(s: String): String = buildString {
    append('"')
    for (ch in s) {
        when (ch) {
            '\\' -> append("\\\\")
            '"' -> append("\\\"")
            '\n' -> append("\\n")
            '\r' -> append("\\r")
            '\t' -> append("\\t")
            else -> append(ch)
        }
    }
    append('"')
}

private fun findRepoRootForDiffTest(): Path {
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

private val builtLakeDirsLock = Any()
private val builtLakeDirs = mutableSetOf<Path>()

private fun ensureLakeBuilt(dir: Path) {
    val normalized = dir.toAbsolutePath().normalize()
    synchronized(builtLakeDirsLock) {
        if (normalized !in builtLakeDirs) {
            runCommand(
                workingDir = normalized,
                env = mapOf("ELAN_NO_OVERRIDE_NOTICE" to "1"),
                command = listOf("lake", "build", "--wfail"),
            )
            builtLakeDirs.add(normalized)
        }
    }
}

private fun runCommand(workingDir: Path, command: List<String>, env: Map<String, String> = emptyMap()): String {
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

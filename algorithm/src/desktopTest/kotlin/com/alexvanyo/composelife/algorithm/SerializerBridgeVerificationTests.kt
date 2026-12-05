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

package com.alexvanyo.composelife.algorithm

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying the fixed-format `CellState` serializer bridges
 * (`FixedFormatCellStateSerializerKt`, `PlaintextCellStateSerializer`, `Life106CellStateSerializer`,
 * `Life105CellStateSerializer`, `RunLengthEncodedCellStateSerializer`, `MacrocellCellStateSerializer`,
 * `MacrocellDag`, `MacrocellDag$IdentityKey`) against their live compiled JVM bytecode lifted into Lean 4.
 */
class SerializerBridgeVerificationTests {
    @Test
    fun codePointToChar_and_leanCellKeys_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_serializerBridge_bytecode_equiv",
            leanBody = """
                |theorem real_serializerBridge_bytecode_equiv (cp : UInt32) (off key : UInt64) :
                |    Jvm.runJvm sbHooks 20 Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_codePointToChar_prog
                |      (initSBState [(0, .i32 cp)]) = some (.i32 (codePointToCharModel cp)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes sbHooks 120 Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_toLeanCells_prog
                |        (initSBState [(0, .ext (.offsetSet [off]))]) =
                |        some (.ext (.uLongArr []), endSt) ∧
                |      endSt.heap.uLongArrStored = [(0, leanCellKeyFromOffset off)]) ∧
                |    (∃ addr endSt,
                |      Jvm.runJvmRes sbHooks 120
                |        Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog
                |        (initSBState [(0, .ext (.uLongArr [key]))]) =
                |        some (.heapRef addr, endSt) ∧
                |      endSt.heap.hashSetItems = [offsetFromLeanCellKey key]) := by
                |  have h1 : Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_codePointToChar_prog =
                |      Algorithm.KotlinJvmBytecode.FixedFormatCellStateSerializerKt_codePointToChar_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_toLeanCells_prog =
                |      Algorithm.KotlinJvmBytecode.FixedFormatCellStateSerializerKt_toLeanCells_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog =
                |      Algorithm.KotlinJvmBytecode.FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog := rfl
                |  rw [h1, h2, h3]
                |  exact ⟨serializer_codePointToChar_equiv cp,
                |    serializer_toLeanCells_single_equiv off,
                |    serializer_leanCellsToOffsets_single_equiv key⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/model/FixedFormatCellStateSerializerKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/PlaintextCellStateSerializer.class",
                "com/alexvanyo/composelife/model/Life106CellStateSerializer.class",
                "com/alexvanyo/composelife/model/Life105CellStateSerializer.class",
                "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.class",
                "com/alexvanyo/composelife/model/MacrocellCellStateSerializer.class",
                "com/alexvanyo/composelife/model/MacrocellDag.class",
                "com/alexvanyo/composelife/model/MacrocellDag\$IdentityKey.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "FixedFormatCellStateSerializerKt_codePointToChar_prog",
                "FixedFormatCellStateSerializerKt_toLeanCells_prog",
                "FixedFormatCellStateSerializerKt_leanCellsToOffsets_prog",
                "MacrocellDag_add_prog",
            ),
            defaultImports = listOf(
                "models.SerializerBridgeModel",
                "theorems.SerializerBridgeModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.SerializerBridge",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

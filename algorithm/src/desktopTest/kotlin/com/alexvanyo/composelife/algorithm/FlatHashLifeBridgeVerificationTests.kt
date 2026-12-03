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
 * Standard `@Test` suite verifying `FlatHashLifeCellState.kt` (`FlatHashLifeCellStateKt`,
 * `FlatHashLifeCellState`, `CellCursorIterator`, `IdentityKey`) against its live compiled JVM bytecode
 * lifted into Lean 4.
 */
class FlatHashLifeBridgeVerificationTests {
    @Test
    fun cellKeyOf_keyCell_and_fitsInIntRange_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_flatHashLifeBridge_bytecode_equiv",
            leanBody = """
                |theorem real_flatHashLifeBridge_bytecode_equiv
                |    (off key mask x0 y0 cnt : UInt64) (hmask : mask ≠ 0)
                |    (leafFn : UInt64 → UInt64 → UInt32 → UInt64)
                |    (rid : UInt32) (rf px py : Bool) :
                |    Jvm.runJvm fbHooks 30 Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog
                |      (initFBState [(0, .i64 off)]) = some (.i64 (cellKeyOfModel off)) ∧
                |    Jvm.runJvm fbHooks 45 Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog
                |      (initFBState [(0, .i64 key)]) = some (.i64 (keyCellModel key)) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/FlatHashLifeCellState"
                |         [("offset", .i64 off), ("rootNodeId", .i32 rid), ("arena", .ext (.arena 0))])
                |     Jvm.runJvm fbHooks 60
                |       Algorithm.RealJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog
                |       (initFBState [(0, .heapRef addr)]
                |         { rootFits := rf, emitsPastX := px, emitsPastY := py } jh) =
                |       some (.i32 (if fitsInIntRangeModel rf px py then 1 else 0))) ∧
                |    (let (addr, jh) := ({} : Jvm.JvmHeap FlatBridgeExt).alloc
                |       (.instance "com/alexvanyo/composelife/model/CellCursorIterator"
                |         [("mask", .i64 mask), ("x0", .i64 x0), ("y0", .i64 y0), ("count", .i64 cnt)])
                |     ∃ endSt,
                |       Jvm.runJvmRes fbHooks 60 Algorithm.RealJvmBytecode.CellCursorIterator_next_prog
                |         (initFBState [(0, .heapRef addr)] { leafChunkKeyFn := leafFn } jh) =
                |         some (.i64 (keyCellModel (leafFn x0 y0 (ctz64 mask))), endSt) ∧
                |       (match endSt.jvmHeap.get? addr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "mask")).map Prod.snd
                |        | _ => none) = some (.i64 (clearLowestBit64 mask)) ∧
                |       (match endSt.jvmHeap.get? addr with
                |        | some (.instance _ fs) => (fs.find? (fun (f, _) => f == "count")).map Prod.snd
                |        | _ => none) = some (.i64 (cnt + 1))) := by
                |  have h1 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_cellKeyOf_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellStateKt_keyCell_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog =
                |      Algorithm.KotlinJvmBytecode.FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog :=
                |    rfl
                |  have h4 : Algorithm.RealJvmBytecode.CellCursorIterator_next_prog =
                |      Algorithm.KotlinJvmBytecode.CellCursorIterator_next_prog := rfl
                |  rw [h1, h2, h3, h4]
                |  exact ⟨flat_cellKeyOf_equiv off, flat_keyCell_equiv key,
                |    flat_state_fitsInIntRange_equiv off rid rf px py,
                |    flat_cursor_next_clearsLowestBit_equiv mask x0 y0 cnt hmask leafFn⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/model/FlatHashLifeCellState.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt.class",
                "com/alexvanyo/composelife/model/CellCursorIterator.class",
                "com/alexvanyo/composelife/model/IdentityKey.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "FlatHashLifeCellStateKt_cellKeyOf_prog",
                "FlatHashLifeCellStateKt_keyCell_prog",
                "FlatHashLifeCellState_fitsInIntRange_ComposeLife_algorithm_prog",
                "CellCursorIterator_next_prog",
            ),
            defaultImports = listOf(
                "models.FlatHashLifeBridgeModel",
                "theorems.FlatHashLifeBridgeModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.FlatHashLifeBridge",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

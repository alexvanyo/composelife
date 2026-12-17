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

package com.alexvanyo.composelife.model

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `CellState.kt` (`CellState`, `CellStateKt`, `CellStateImpl`)
 * against its live compiled JVM bytecode lifted into Lean 4.
 */
class CellStateVerificationTests {
    @Test
    fun cellState_operations_and_boundingBox_bytecode() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_cellState_ops",
            leanBody = """
                |theorem real_cellState_ops
                |    (p d : UInt64) (cells a b rest : List UInt64) (isAlive : Bool)
                |    (hnd : cells.Nodup) (hlen : (d :: cells).length < 2 ^ 31)
                |    (hbb : (p :: rest).length < 2 ^ 32)
                |    (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32)
                |    (hndA : (p :: rest).Nodup) (hlenA : (p :: rest).length < 2 ^ 31) :
                |    (let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
                |     let (c1, h1) := h0.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
                |     ∃ csAddr resSet endSt,
                |       Jvm.runJvmRes cellStateHooks (23 * cells.length + 31)
                |         Algorithm.RealJvmBytecode.CellState_offsetBy_prog
                |         (Jvm.initJvmState [(0, .heapRef c1), (1, .i64 d)] (.i32 0) () h1) =
                |         some (.heapRef csAddr, endSt) ∧
                |       csGetField? endSt.jvmHeap csAddr "com/alexvanyo/composelife/model/CellStateImpl"
                |         "aliveCells" = some (.heapRef resSet) ∧
                |       getCsCol? endSt.jvmHeap resSet =
                |         some (Array.mk ((offsetByModel cells d).map csBoxIntOffset))) ∧
                |    (let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk ((p :: rest).map csBoxIntOffset))
                |     let (c1, h1) := h0.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
                |     let bb := boundingBoxModel (p :: rest)
                |     ∃ rectAddr endSt,
                |       Jvm.runJvmRes cellStateHooks (76 * rest.length + 140)
                |         Algorithm.RealJvmBytecode.CellState_getBoundingBox_prog
                |         (Jvm.initJvmState [(0, .heapRef c1)] (.i32 0) () h1) = some (.heapRef rectAddr, endSt) ∧
                |       csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "left" =
                |         some (.i32 bb.1.toUInt32) ∧
                |       csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "top" =
                |         some (.i32 bb.2.1.toUInt32) ∧
                |       csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "right" =
                |         some (.i32 bb.2.2.1.toUInt32) ∧
                |       csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "bottom" =
                |         some (.i32 bb.2.2.2.toUInt32)) ∧
                |    (let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
                |     let (c1, h1) := h0.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
                |     ∃ csAddr resSet endSt,
                |       Jvm.runJvmRes cellStateHooks 30 Algorithm.RealJvmBytecode.CellState_withCell_prog
                |         (Jvm.initJvmState
                |           [(0, .heapRef c1), (1, .i64 p), (3, .i32 (if isAlive then 1 else 0))] (.i32 0) () h1) =
                |         some (.heapRef csAddr, endSt) ∧
                |       csGetField? endSt.jvmHeap csAddr "com/alexvanyo/composelife/model/CellStateImpl"
                |         "aliveCells" = some (.heapRef resSet) ∧
                |       getCsCol? endSt.jvmHeap resSet =
                |         some (Array.mk ((withCellModel cells p isAlive).map csBoxIntOffset))) ∧
                |    (let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
                |     let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
                |     let (c1, h2) := h1.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
                |     let (c2, h3) := h2.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s2)])
                |     Jvm.runJvm cellStateHooks 40 Algorithm.RealJvmBytecode.CellState_equals_prog
                |       (Jvm.initJvmState [(0, .heapRef c1), (1, .heapRef c2)] (.i32 0) () h3) =
                |       some (.i32 (if cellStateEqualsModel a b then 1 else 0))) ∧
                |    (let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk ((p :: rest).map csBoxIntOffset))
                |     let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk ((d :: cells).map csBoxIntOffset))
                |     let (c1, h2) := h1.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
                |     let (c2, h3) := h2.alloc
                |       (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s2)])
                |     Jvm.runJvm cellStateHooks (38 * rest.length + 38 * cells.length + 180)
                |       Algorithm.RealJvmBytecode.CellStateKt_equalsModuloOffset_prog
                |       (Jvm.initJvmState [(0, .heapRef c1), (1, .heapRef c2)] (.i32 0) () h3) =
                |       some (.i32 (if equalsModuloOffsetNonEmptyModel p rest d cells then 1 else 0))) := by
                |  have h1 : Algorithm.RealJvmBytecode.CellState_offsetBy_prog =
                |      Algorithm.KotlinJvmBytecode.CellState_offsetBy_prog := rfl
                |  have h2 : Algorithm.RealJvmBytecode.CellState_getBoundingBox_prog =
                |      Algorithm.KotlinJvmBytecode.CellState_getBoundingBox_prog := rfl
                |  have h3 : Algorithm.RealJvmBytecode.CellState_withCell_prog =
                |      Algorithm.KotlinJvmBytecode.CellState_withCell_prog := rfl
                |  have h4 : Algorithm.RealJvmBytecode.CellState_equals_prog =
                |      Algorithm.KotlinJvmBytecode.CellState_equals_prog := rfl
                |  have h5 : Algorithm.RealJvmBytecode.CellStateKt_equalsModuloOffset_prog =
                |      Algorithm.KotlinJvmBytecode.CellStateKt_equalsModuloOffset_prog := rfl
                |  rw [h1, h2, h3, h4, h5]
                |  exact ⟨cellState_offsetBy_equiv cells d hnd (by simp at hlen; omega),
                |    cellState_getBoundingBox_nonEmpty_equiv p rest hbb,
                |    cellState_withCell_equiv cells p isAlive,
                |    cellState_equals_equiv a b ha hb,
                |    cellStateKt_equalsModuloOffset_nonEmpty_equiv p rest d cells hndA hlenA hlen⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "algorithm",
            classResourcePath = "com/alexvanyo/composelife/model/CellState.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/model/CellStateKt.class",
                "com/alexvanyo/composelife/model/CellStateImpl.class",
            ),
            realBytecodeNamespace = "Algorithm.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "CellState_offsetBy_prog",
                "CellState_getBoundingBox_prog",
                "CellState_withCell_prog",
                "CellState_equals_prog",
                "CellStateKt_equalsModuloOffset_prog",
            ),
            defaultImports = listOf(
                "models.CellStateModel",
                "theorems.CellStateModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.CellState",
            ),
            defaultOpens = listOf(
                "Algorithm.KotlinModel",
                "Algorithm.KotlinJvmVerification",
            ),
        )
    }
}

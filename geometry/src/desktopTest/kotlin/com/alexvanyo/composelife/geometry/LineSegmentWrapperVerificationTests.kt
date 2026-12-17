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

package com.alexvanyo.composelife.geometry

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `LineSegment.kt` and `LineSegmentPath.kt` against their
 * live compiled JVM bytecode lifted into Lean 4.
 */
class LineSegmentWrapperVerificationTests {
    @Test
    fun lineSegmentPath_and_cellIntersections_guards_bytecode() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_lineSegment_guards_and_singleton",
            leanBody = """
                |theorem real_lineSegment_guards_and_singleton
                |    (floorFn : UInt64 → UInt64) (segOracle : UInt64 → UInt64 → Array UInt64) (p : UInt64) :
                |    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
                |    (let (listAddr, h) := allocCollection {} "java/util/List" #[]
                |     Jvm.runJvm hooks 40 Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_prog
                |       (initLineSegState [(0, .heapRef listAddr)] h) = none) ∧
                |    (let (listAddr, h0) := allocCollection {} "java/util/List" #[]
                |     let (selfAddr, h1) := h0.alloc (.instance "com/alexvanyo/composelife/geometry/LineSegmentPath" [])
                |     Jvm.runJvm lineSegHooks 40 Geometry.RealJvmBytecode.LineSegmentPath_init_prog
                |       (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr)] h1) = none) ∧
                |    (let (listAddr, h) := allocCollection {} "java/util/List" #[boxOffset p]
                |     ∃ setAddr endSt,
                |       Jvm.runJvmRes hooks 59 Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_prog
                |         (initLineSegState [(0, .heapRef listAddr)] h) = some (.heapRef setAddr, endSt) ∧
                |       getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
                |         some #[Geometry.KotlinJvmVerification.boxIntOffset (floorFn p)]) := by
                |  refine ⟨?_, ?_, ?_⟩
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentKt_cellIntersections_prog from rfl]
                |    exact lineSegment_cellIntersections_empty_throws floorFn segOracle
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentPath_init_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentPath_init_prog from rfl]
                |    exact lineSegmentPath_init_empty_throws
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentKt_cellIntersections_prog from rfl]
                |    exact lineSegment_cellIntersections_singleton_equiv floorFn segOracle p
            """.trimMargin(),
        )
    }

    @Test
    fun cellIntersections_overloads_and_path_bytecode_semantics() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_cellIntersections_overloads_and_path",
            leanBody = """
                |theorem real_cellIntersections_overloads_and_path
                |    (rayMarchFn :
                |      Float → Float → Float → Float → Int32 → Int32 → Int32 → Int32 →
                |        Array (Int32 × Int32))
                |    (floorFn : UInt64 → UInt64)
                |    (segOracle : UInt64 → UInt64 → Array UInt64)
                |    (listIntersectionsOracle : List UInt64 → List UInt64)
                |    (a b startPt endPt p : UInt64)
                |    (initCells ps : List UInt64)
                |    (hlen :
                |      (let s := floorFn startPt; let e := floorFn endPt
                |       (rayMarchFn
                |         (offsetFloatX startPt).toFloat (offsetFloatY startPt).toFloat
                |         (offsetFloatX endPt).toFloat (offsetFloatY endPt).toFloat
                |         (offsetX s) (offsetY s) (offsetX e) (offsetY e)).size) < 2 ^ 31)
                |    (hbound :
                |      let s := floorFn startPt; let e := floorFn endPt
                |      2 + (Geometry.absInt (offsetX e - offsetX s) +
                |        Geometry.absInt (offsetY e - offsetY s) + 2).toNat < 2 ^ 31) :
                |    (∃ setAddr endSt,
                |      Jvm.runJvmRes (mkLineSegHooks (segOracle := segOracle)) 40
                |        Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_1_prog
                |        (initLineSegState [(0, .i64 a), (2, .i64 b)]) = some (.heapRef setAddr, endSt) ∧
                |      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
                |        some (Array.mk ((dedupU64 (segOracle a b).toList).map
                |          Geometry.KotlinJvmVerification.boxIntOffset))) ∧
                |    (let (setAddr, h) :=
                |      allocCollection {} "java/util/Set"
                |        (Array.mk (initCells.map Geometry.KotlinJvmVerification.boxIntOffset))
                |     let hooks := mkLineSegHooks (rayMarchFn := rayMarchFn) (floorFn := floorFn)
                |     let s := floorFn startPt
                |     let e := floorFn endPt
                |     let coords := rayMarchFn
                |       (offsetFloatX startPt).toFloat (offsetFloatY startPt).toFloat
                |       (offsetFloatX endPt).toFloat (offsetFloatY endPt).toFloat
                |       (offsetX s) (offsetY s) (offsetX e) (offsetY e)
                |     ∃ endSt,
                |       Jvm.runJvmRes hooks (coords.size * 34 + 108)
                |         Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_2_prog
                |         (initLineSegState [(0, .i64 startPt), (2, .i64 endPt), (4, .heapRef setAddr)] h) =
                |         some (.unit, endSt) ∧
                |       getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
                |         some (Array.mk ((insertAllU64 initCells
                |           (coords.toList.map fun (x, y) => packOffset x y)).map
                |             Geometry.KotlinJvmVerification.boxIntOffset))) ∧
                |    (let (listAddr, h0) :=
                |      allocCollection {} "java/util/List" (Array.mk ((p :: ps).map boxOffset))
                |     let (selfAddr, h1) :=
                |       h0.alloc (.instance "com/alexvanyo/composelife/geometry/LineSegmentPath"
                |         [("points", .heapRef listAddr)])
                |     let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
                |       (listIntersectionsOracle := listIntersectionsOracle)
                |     ∃ setAddr endSt,
                |       Jvm.runJvmRes hooks 30
                |         Geometry.RealJvmBytecode.LineSegmentPathKt_cellIntersections_prog
                |         (initLineSegState [(0, .heapRef selfAddr)] h1) = some (.heapRef setAddr, endSt) ∧
                |       getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
                |         some (Array.mk ((dedupU64 (listIntersectionsOracle (p :: ps))).map
                |           Geometry.KotlinJvmVerification.boxIntOffset))) := by
                |  refine ⟨?_, ?_, ?_⟩
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_1_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentKt_cellIntersections_1_prog from rfl]
                |    exact lineSegment_cellIntersections_1_equiv segOracle a b
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentKt_cellIntersections_2_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentKt_cellIntersections_2_prog from rfl]
                |    exact lineSegment_cellIntersections_2_equiv rayMarchFn floorFn startPt endPt
                |      initCells hlen hbound
                |  · rw [show Geometry.RealJvmBytecode.LineSegmentPathKt_cellIntersections_prog =
                |        Geometry.KotlinJvmBytecode.LineSegmentPathKt_cellIntersections_prog from rfl]
                |    exact lineSegmentPathKt_cellIntersections_equiv listIntersectionsOracle p ps
                |      floorFn segOracle
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "geometry",
            classResourcePath = "com/alexvanyo/composelife/geometry/LineSegmentKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/geometry/LineSegmentPath.class",
                "com/alexvanyo/composelife/geometry/LineSegmentPathKt.class",
            ),
            realBytecodeNamespace = "Geometry.RealJvmBytecode",
            instrType = "Geometry.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "LineSegmentKt_cellIntersections_prog",
                "LineSegmentKt_cellIntersections_1_prog",
                "LineSegmentKt_cellIntersections_2_prog",
                "LineSegmentPath_init_prog",
                "LineSegmentPathKt_cellIntersections_prog",
            ),
            defaultImports = listOf(
                "JvmSemantics",
                "models.GeometryExtensionsModel",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.LineSegmentWrapper",
            ),
            defaultOpens = listOf(
                "Geometry.JvmVerification",
                "Geometry.KotlinModel",
                "Geometry.KotlinJvmVerification",
            ),
        )
    }
}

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

package com.alexvanyo.composelife.ui.cells

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `GridDraggableAnchors2d`, `MutableCellWindowViewportStateImpl`,
 * and `TrackingCellWindowViewportState` against their live compiled JVM bytecode lifted into Lean 4.
 */
class ViewportMathVerificationTests {
    @Test
    fun all_viewport_math_progs_and_behavioral_theorems_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_viewport_math_bytecode_equiv",
            leanBody = """
|theorem real_viewport_math_bytecode_equiv
|    (px x lo hi : Float32)
|    (hne : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = false)
|    (anchor pos winTopLeft : UInt64)
|    (offsetMinus : UInt64 → UInt64 → UInt64) (offsetTimes : UInt64 → Float32 → UInt64)
|    (offsetDiv : UInt64 → Float32 → UInt64) (offsetRound : UInt64 → UInt64) :
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_init_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_init_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_positionOf_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_positionOf_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_hasPositionFor_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_hasPositionFor_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_closestAnchor_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_closestAnchor_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_getSize_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_getSize_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_component1_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_component1_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_component2_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_component2_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_copy_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_copy_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_copy_oxMBog8_default_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_copy_oxMBog8_default_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_toString_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_toString_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_hashCode_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_hashCode_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_equals_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_equals_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_positionOf_1_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_positionOf_1_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_hasPositionFor_1_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_hasPositionFor_1_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_closestAnchor_1_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_closestAnchor_1_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_init_1_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.GridDraggableAnchors2d_clinit_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_1_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_2_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_2_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_get_offset_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_get_offset_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_set_offset_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_set_offset_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_get_scaleRange_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_get_scaleRange_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_set_scaleRange_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_set_scaleRange_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_getScaleRange_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_getScaleRange_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScaleRange_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setScaleRange_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_get_scale_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_get_scale_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_set_scale_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_set_scale_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_getCellWindowViewport_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_getCellWindowViewport_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setCellWindowViewport_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setCellWindowViewport_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setOffset_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setOffset_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScale_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setScale_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_getSurrogate_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_getSurrogate_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_3_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_3_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_4_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_4_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_access_getSurrogate_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_access_getSurrogate_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_init_5_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_init_5_prog) ∧
|    (UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_clinit_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.TrackingCellWindowViewportState_clinit_prog =
|      UiCells.KotlinJvmBytecode.TrackingCellWindowViewportState_clinit_prog) ∧
|    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance
|       "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"
|       [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W")])
|     let hooks := mkViewportHooks
|       (winTopLeft := winTopLeft) (offsetMinus := offsetMinus) (offsetTimes := offsetTimes)
|       (offsetDiv := offsetDiv) (offsetRound := offsetRound)
|     let rClosest := offsetRound (offsetDiv pos px)
|     Jvm.runJvm hooks 100 UiCells.RealJvmBytecode.GridDraggableAnchors2d_positionOf_prog
|       (initVpState [(0, .heapRef p.1), (1, .i64 anchor)] p.2) =
|       some (.i64 (expectedGridPositionOf winTopLeft offsetMinus offsetTimes px anchor)) ∧
|     Jvm.runJvm
|       (mkViewportHooks (winTopLeft := winTopLeft) (offsetDiv := offsetDiv) (offsetRound := offsetRound))
|       25 UiCells.RealJvmBytecode.GridDraggableAnchors2d_closestAnchor_prog
|       (initVpState [(0, .heapRef p.1), (1, .i64 pos)] p.2) =
|       some (.i64 (packI32Pair (unpackI32X rClosest + unpackI32X winTopLeft)
|         (unpackI32Y rClosest + unpackI32Y winTopLeft)))) ∧
|    (let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
|     let p1 := allocFloatRange p0.2 (2.0 : Float32) (0.5 : Float32)
|     let p2 := allocMutableState p1.2 (.heapRef p0.1)
|     let p3 := allocMutableFloatState p2.2 (1.0 : Float32)
|     let p4 := p3.2.alloc (.instance
|       "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl"
|       [("_scaleRange${'$'}delegate", .heapRef p2.1), ("_scale${'$'}delegate", .heapRef p3.1)])
|     Jvm.runJvm viewportHooks 40
|       UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScaleRange_prog
|       (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = none) ∧
|    (let p0 := allocFloatRange {} lo hi
|     let p1 := allocMutableState p0.2 (.heapRef p0.1)
|     let p2 := allocMutableFloatState p1.2 (1.0 : Float32)
|     let p3 := p2.2.alloc (.instance
|       "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl"
|       [("_scaleRange${'$'}delegate", .heapRef p1.1), ("_scale${'$'}delegate", .heapRef p2.1)])
|     ∃ endSt,
|       Jvm.runJvmRes viewportHooks 30
|         UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScale_prog
|         (initVpState [(0, .heapRef p3.1), (1, .f32 x)] p3.2) = some (.unit, endSt) ∧
|       ucGetField? endSt.jvmHeap p2.1 "MutableFloatState" "value" =
|         some (.f32 (coerceInFloatRange x { lo := lo, hi := hi }))) := by
|  have hPos : UiCells.RealJvmBytecode.GridDraggableAnchors2d_positionOf_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_positionOf_prog := rfl
|  have hClo : UiCells.RealJvmBytecode.GridDraggableAnchors2d_closestAnchor_prog =
|      UiCells.KotlinJvmBytecode.GridDraggableAnchors2d_closestAnchor_prog := rfl
|  have hRng : UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScaleRange_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setScaleRange_prog := rfl
|  have hSc : UiCells.RealJvmBytecode.MutableCellWindowViewportStateImpl_setScale_prog =
|      UiCells.KotlinJvmBytecode.MutableCellWindowViewportStateImpl_setScale_prog := rfl
|  refine ⟨rfl, hPos, rfl, hClo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
|    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hRng, rfl, rfl, rfl, rfl, rfl, hSc, rfl, rfl, rfl, rfl,
|    rfl, rfl, rfl, ?_, ?_, ?_⟩
|  · rw [hPos, hClo]
|    exact ⟨(gridDraggableAnchors2d_positionOf_and_bridges_equiv px anchor pos winTopLeft
|      offsetMinus offsetTimes offsetDiv offsetRound).1,
|      (gridDraggableAnchors2d_core_equiv px anchor pos winTopLeft offsetDiv offsetRound).2.2.2.2.2⟩
|  · rw [hRng]
|    exact mutableViewport_setScaleRange_bugfix_equiv.1
|  · rw [hSc]
|    exact mutableViewport_setScale_clamps_equiv x lo hi hne
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d.class",
                "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState.class",
            ),
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "UiCells.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "GridDraggableAnchors2d_init_prog",
                "GridDraggableAnchors2d_positionOf_prog",
                "GridDraggableAnchors2d_hasPositionFor_prog",
                "GridDraggableAnchors2d_closestAnchor_prog",
                "GridDraggableAnchors2d_getSize_prog",
                "GridDraggableAnchors2d_component1_prog",
                "GridDraggableAnchors2d_component2_prog",
                "GridDraggableAnchors2d_copy_prog",
                "GridDraggableAnchors2d_copy_oxMBog8_default_prog",
                "GridDraggableAnchors2d_toString_prog",
                "GridDraggableAnchors2d_hashCode_prog",
                "GridDraggableAnchors2d_equals_prog",
                "GridDraggableAnchors2d_positionOf_1_prog",
                "GridDraggableAnchors2d_hasPositionFor_1_prog",
                "GridDraggableAnchors2d_closestAnchor_1_prog",
                "GridDraggableAnchors2d_init_1_prog",
                "GridDraggableAnchors2d_clinit_prog",
                "MutableCellWindowViewportStateImpl_init_prog",
                "MutableCellWindowViewportStateImpl_init_1_prog",
                "MutableCellWindowViewportStateImpl_init_2_prog",
                "MutableCellWindowViewportStateImpl_get_offset_prog",
                "MutableCellWindowViewportStateImpl_set_offset_prog",
                "MutableCellWindowViewportStateImpl_get_scaleRange_prog",
                "MutableCellWindowViewportStateImpl_set_scaleRange_prog",
                "MutableCellWindowViewportStateImpl_getScaleRange_prog",
                "MutableCellWindowViewportStateImpl_setScaleRange_prog",
                "MutableCellWindowViewportStateImpl_get_scale_prog",
                "MutableCellWindowViewportStateImpl_set_scale_prog",
                "MutableCellWindowViewportStateImpl_getCellWindowViewport_prog",
                "MutableCellWindowViewportStateImpl_setCellWindowViewport_prog",
                "MutableCellWindowViewportStateImpl_setOffset_prog",
                "MutableCellWindowViewportStateImpl_setScale_prog",
                "MutableCellWindowViewportStateImpl_getSurrogate_prog",
                "MutableCellWindowViewportStateImpl_init_3_prog",
                "MutableCellWindowViewportStateImpl_init_4_prog",
                "MutableCellWindowViewportStateImpl_access_getSurrogate_prog",
                "MutableCellWindowViewportStateImpl_init_5_prog",
                "MutableCellWindowViewportStateImpl_clinit_prog",
                "TrackingCellWindowViewportState_clinit_prog",
            ),
            defaultImports = listOf(
                "JvmSemantics",
                "models.ViewportMathModel",
                "theorems.ViewportMathModelTheorems",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.ViewportMath",
            ),
            defaultOpens = listOf(
                "UiCells.JvmVerification",
                "UiCells.Model",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

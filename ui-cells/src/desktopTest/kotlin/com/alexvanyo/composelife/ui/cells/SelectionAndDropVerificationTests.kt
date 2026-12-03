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
 * Standard `@Test` suite verifying [CellWindowViewport], [ViewportInteractionConfig], [SelectionStateKt],
 * and [CellStateDropState.DropPreview] by lifting the live compiled `.class` bytecode into Lean 4.
 */
class SelectionAndDropVerificationTests {
    @Test
    fun viewport_config_selection_dropPreview_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectionAndDrop_bytecode_equiv",
            leanBody = """
|theorem real_selectionAndDrop_bytecode_equiv
|    (off off1 : UInt64) (sc : Float32) (svId csId cs1 vsId specId compId : Nat)
|    (sl : List Nat) (keepOff keepCs : Bool) (hp : SdHeap) :
|    (UiCells.RealJvmBytecode.CellWindowViewport_init_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_init_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_getOffset_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_getOffset_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_getScale_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_getScale_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_component1_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_component1_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_component2_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_component2_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_copy_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_copy_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_copy_3MmeM6k_default_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_copy_3MmeM6k_default_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_toString_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_toString_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_hashCode_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_hashCode_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_equals_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_equals_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_init_1_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.CellWindowViewport_clinit_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_init_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_init_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_getCellWindowViewportState_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_getCellWindowViewportState_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_getSyncableMutableCellWindowViewportStates_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_getSyncableMutableCellWindowViewportStates_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_clinit_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_init_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_init_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_getMutableCellWindowViewportState_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_getMutableCellWindowViewportState_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_getSyncableMutableCellWindowViewportStates_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_getSyncableMutableCellWindowViewportStates_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_clinit_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_init_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_init_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_getTrackingCellWindowViewportState_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_getTrackingCellWindowViewportState_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_getTrackingAnimationSpec_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_getTrackingAnimationSpec_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_getSyncableMutableCellWindowViewportStates_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_getSyncableMutableCellWindowViewportStates_prog) ∧
|    (UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_clinit_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_clinit_prog) ∧
|    (UiCells.RealJvmBytecode.SelectionStateKt_SelectionStateHolder_prog =
|      UiCells.KotlinJvmBytecode.SelectionStateKt_SelectionStateHolder_prog) ∧
|    (UiCells.RealJvmBytecode.SelectionStateKt_MutableSelectionStateHolder_prog =
|      UiCells.KotlinJvmBytecode.SelectionStateKt_MutableSelectionStateHolder_prog) ∧
|    (UiCells.RealJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_prog =
|      UiCells.KotlinJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_prog) ∧
|    (UiCells.RealJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_lambda_0_0_prog =
|      UiCells.KotlinJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_lambda_0_0_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_init_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_init_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_getOffset_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_getOffset_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_getCellState_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_getCellState_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_component1_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_component1_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_component2_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_component2_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_copy_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_copy_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_copy_3MmeM6k_default_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_copy_3MmeM6k_default_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_toString_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_toString_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_hashCode_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_hashCode_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_equals_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_equals_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_init_1_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_init_1_prog) ∧
|    (UiCells.RealJvmBytecode.CellStateDropState_DropPreview_clinit_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_clinit_prog) ∧
|    Jvm.runJvm sdBaseHooks 25 UiCells.RealJvmBytecode.CellWindowViewport_hashCode_prog
|      (initSdJvmState [(0, .heapRef 0)] hp
|        { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
|            [("offset", .i64 off), ("scale", .f32 sc)]] }) =
|      some (.i32 (viewportHashCode hp.offsetHash hp.floatHash ⟨off, sc⟩)) ∧
|    (∃ endSt,
|      Jvm.runJvmRes sdHooks 25 UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_init_1_prog
|        (initSdJvmState [(0, .heapRef 0), (1, .ext (.viewportState vsId)), (2, .null), (3, .i32 2)] hp
|          { objects := #[.instance
|              "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig${'$'}Fixed" []] }) =
|        some (.unit, endSt) ∧
|      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
|    (∃ endSt,
|      Jvm.runJvmRes sdHooks 25 UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_init_1_prog
|        (initSdJvmState [(0, .heapRef 0), (1, .ext (.mutableViewportState vsId)), (2, .null), (3, .i32 2)] hp
|          { objects := #[.instance
|              "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig${'$'}Navigable" []] }) =
|        some (.unit, endSt) ∧
|      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
|    (∃ endSt,
|      Jvm.runJvmRes sdHooks 35 UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_init_1_prog
|        (initSdJvmState
|          [(0, .heapRef 0), (1, .ext (.trackingViewportState vsId)),
|           (2, .null), (3, .null), (4, .i32 6)] hp
|          { objects := #[.instance
|              "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig${'$'}Tracking" []] }) =
|        some (.unit, endSt) ∧
|      getField? endSt.jvmHeap 0 "trackingAnimationSpec" = some (.ext (.animSpec 0)) ∧
|      getField? endSt.jvmHeap 0 "syncableMutableCellWindowViewportStates" = some (.ext (.syncList []))) ∧
|    (∃ st1,
|      Jvm.runJvmRes sdBaseHooks 130
|        UiCells.RealJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_prog
|        (initSdJvmState [(0, .ext (.selectionSessionVal svId)), (1, .ext (.composer compId)), (2, .i32 0)]
|          { rememberedHolder := svId } {}) =
|        some (.ext (.mutableSelectionHolder svId), st1)) ∧
|    Jvm.runJvm sdBaseHooks 15 UiCells.RealJvmBytecode.CellStateDropState_DropPreview_equals_prog
|      (initSdJvmState [(0, .heapRef 0), (1, .heapRef 0)] hp
|        { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellStateDropState${'$'}DropPreview"
|            [("offset", .i64 off), ("cellState", .ext (.cellState csId))]] }) = some (.i32 1) ∧
|    (let mask : UInt32 := (if keepOff then 1 else 0) ||| (if keepCs then 2 else 0)
|     ∃ endSt,
|      Jvm.runJvmRes sdHooks 30
|        UiCells.RealJvmBytecode.CellStateDropState_DropPreview_copy_3MmeM6k_default_prog
|        (initSdJvmState [(0, .heapRef 0), (1, .i64 off1), (3, .ext (.cellState cs1)), (4, .i32 mask)] hp
|          { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellStateDropState${'$'}DropPreview"
|              [("offset", .i64 off), ("cellState", .ext (.cellState csId))]] }) =
|        some (.heapRef 1, endSt) ∧
|      getField? endSt.jvmHeap 1 "offset" = some (.i64 (if keepOff then off else off1)) ∧
|      getField? endSt.jvmHeap 1 "cellState" =
|        some (.ext (.cellState (if keepCs then csId else cs1)))) := by
|  have hVpH : UiCells.RealJvmBytecode.CellWindowViewport_hashCode_prog =
|      UiCells.KotlinJvmBytecode.CellWindowViewport_hashCode_prog := rfl
|  have hFix : UiCells.RealJvmBytecode.ViewportInteractionConfig_Fixed_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Fixed_init_1_prog := rfl
|  have hNav : UiCells.RealJvmBytecode.ViewportInteractionConfig_Navigable_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Navigable_init_1_prog := rfl
|  have hTrk : UiCells.RealJvmBytecode.ViewportInteractionConfig_Tracking_init_1_prog =
|      UiCells.KotlinJvmBytecode.ViewportInteractionConfig_Tracking_init_1_prog := rfl
|  have hRem : UiCells.RealJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_prog =
|      UiCells.KotlinJvmBytecode.SelectionStateKt_rememberMutableSelectionStateHolder_prog := rfl
|  have hDpE : UiCells.RealJvmBytecode.CellStateDropState_DropPreview_equals_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_equals_prog := rfl
|  have hDpC : UiCells.RealJvmBytecode.CellStateDropState_DropPreview_copy_3MmeM6k_default_prog =
|      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_copy_3MmeM6k_default_prog := rfl
|  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hVpH, rfl, rfl, rfl,
|    rfl, hFix, rfl, rfl, rfl,
|    rfl, hNav, rfl, rfl, rfl,
|    rfl, hTrk, rfl, rfl, rfl, rfl,
|    rfl, rfl, hRem, rfl,
|    rfl, rfl, rfl, rfl, rfl, rfl, hDpC, rfl, rfl, hDpE, rfl, rfl,
|    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
|  · rw [hVpH]; exact (viewport_equals_hashCode_toString_equiv off sc hp).2.2.2.1
|  · rw [hFix]; exact (config_fixed_equiv vsId sl hp).2.1
|  · rw [hNav]; exact (config_navigable_equiv vsId sl hp).2.1
|  · rw [hTrk]; exact (config_tracking_equiv vsId specId sl hp).2.1
|  · rw [hRem]
|    have ⟨st1, hr, _⟩ := (selectionState_factories_equiv svId compId).2.2.2
|    exact ⟨st1, hr⟩
|  · rw [hDpE]; exact (dropPreview_equals_hashCode_toString_equiv off csId hp).1
|  · rw [hDpC]; exact (dropPreview_copy_and_default_equiv off off1 csId cs1 keepOff keepCs hp).2
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/CellWindowViewport.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Fixed.class",
                "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Navigable.class",
                "com/alexvanyo/composelife/ui/cells/ViewportInteractionConfig\$Tracking.class",
                "com/alexvanyo/composelife/ui/cells/SelectionStateKt.class",
                "com/alexvanyo/composelife/ui/cells/CellStateDropState\$DropPreview.class",
            ),
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "UiCells.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "CellWindowViewport_init_prog",
                "CellWindowViewport_getOffset_prog",
                "CellWindowViewport_getScale_prog",
                "CellWindowViewport_component1_prog",
                "CellWindowViewport_component2_prog",
                "CellWindowViewport_copy_prog",
                "CellWindowViewport_copy_3MmeM6k_default_prog",
                "CellWindowViewport_toString_prog",
                "CellWindowViewport_hashCode_prog",
                "CellWindowViewport_equals_prog",
                "CellWindowViewport_init_1_prog",
                "CellWindowViewport_clinit_prog",
                "ViewportInteractionConfig_Fixed_init_prog",
                "ViewportInteractionConfig_Fixed_init_1_prog",
                "ViewportInteractionConfig_Fixed_getCellWindowViewportState_prog",
                "ViewportInteractionConfig_Fixed_getSyncableMutableCellWindowViewportStates_prog",
                "ViewportInteractionConfig_Fixed_clinit_prog",
                "ViewportInteractionConfig_Navigable_init_prog",
                "ViewportInteractionConfig_Navigable_init_1_prog",
                "ViewportInteractionConfig_Navigable_getMutableCellWindowViewportState_prog",
                "ViewportInteractionConfig_Navigable_getSyncableMutableCellWindowViewportStates_prog",
                "ViewportInteractionConfig_Navigable_clinit_prog",
                "ViewportInteractionConfig_Tracking_init_prog",
                "ViewportInteractionConfig_Tracking_init_1_prog",
                "ViewportInteractionConfig_Tracking_getTrackingCellWindowViewportState_prog",
                "ViewportInteractionConfig_Tracking_getTrackingAnimationSpec_prog",
                "ViewportInteractionConfig_Tracking_getSyncableMutableCellWindowViewportStates_prog",
                "ViewportInteractionConfig_Tracking_clinit_prog",
                "SelectionStateKt_SelectionStateHolder_prog",
                "SelectionStateKt_MutableSelectionStateHolder_prog",
                "SelectionStateKt_rememberMutableSelectionStateHolder_prog",
                "SelectionStateKt_rememberMutableSelectionStateHolder_lambda_0_0_prog",
                "CellStateDropState_DropPreview_init_prog",
                "CellStateDropState_DropPreview_getOffset_prog",
                "CellStateDropState_DropPreview_getCellState_prog",
                "CellStateDropState_DropPreview_component1_prog",
                "CellStateDropState_DropPreview_component2_prog",
                "CellStateDropState_DropPreview_copy_prog",
                "CellStateDropState_DropPreview_copy_3MmeM6k_default_prog",
                "CellStateDropState_DropPreview_toString_prog",
                "CellStateDropState_DropPreview_hashCode_prog",
                "CellStateDropState_DropPreview_equals_prog",
                "CellStateDropState_DropPreview_init_1_prog",
                "CellStateDropState_DropPreview_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "SelectionDropJvmSemantics",
                "KotlinJvmBytecode",
                "models.SelectionAndDropModel",
                "theorems.SelectionAndDropModelTheorems",
                "proofs.KotlinJvmEquiv.SelectionAndDrop",
            ),
            defaultOpens = listOf(
                "UiCells.SelectionDropJvmSemantics",
                "UiCells.SelectionDropModel",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

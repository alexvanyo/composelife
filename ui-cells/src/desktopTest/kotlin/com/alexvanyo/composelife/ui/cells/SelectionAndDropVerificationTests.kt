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
    fun viewport_selection_dropPreview_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectionAndDrop_bytecode_equiv",
            leanBody = """
                |theorem real_selectionAndDrop_bytecode_equiv
                |    (off : UInt64) (sc : Float32) (svId csId : Nat) (hp : SdHeap) :
                |    Jvm.runJvm sdBaseHooks 25 UiCells.RealJvmBytecode.CellWindowViewport_hashCode_prog
                |      (initSdJvmState [(0, .heapRef 0)] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
                |            [("offset", .i64 off), ("scale", .f32 sc)]] }) =
                |      some (.i32 (viewportHashCode hp.offsetHash hp.floatHash ⟨off, sc⟩)) ∧
                |    Jvm.runJvm sdBaseHooks 20 UiCells.RealJvmBytecode.SelectionStateKt_SelectionStateHolder_prog
                |      (initSdJvmState [(0, .ext (.selectionSessionVal svId))] { rememberedHolder := svId } {}) =
                |      some (.ext (.selectionHolder svId)) ∧
                |    Jvm.runJvm sdBaseHooks 25 UiCells.RealJvmBytecode.CellStateDropState_DropPreview_hashCode_prog
                |      (initSdJvmState [(0, .heapRef 0)] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/ui/cells/CellStateDropState${'$'}DropPreview"
                |            [("offset", .i64 off), ("cellState", .ext (.cellState csId))]] }) =
                |      some (.i32 (dropPreviewHashCode hp.offsetHash hp.cellStateHash ⟨off, csId⟩)) := by
                |  have h1 : UiCells.RealJvmBytecode.CellWindowViewport_hashCode_prog =
                |      UiCells.KotlinJvmBytecode.CellWindowViewport_hashCode_prog := rfl
                |  have h2 : UiCells.RealJvmBytecode.SelectionStateKt_SelectionStateHolder_prog =
                |      UiCells.KotlinJvmBytecode.SelectionStateKt_SelectionStateHolder_prog := rfl
                |  have h3 : UiCells.RealJvmBytecode.CellStateDropState_DropPreview_hashCode_prog =
                |      UiCells.KotlinJvmBytecode.CellStateDropState_DropPreview_hashCode_prog := rfl
                |  rw [h1, h2, h3]
                |  exact ⟨(viewport_equals_hashCode_toString_equiv off sc hp).2.2.2.1,
                |    (selectionState_factories_equiv svId 0).1,
                |    (dropPreview_equals_hashCode_toString_equiv off csId hp).2.2.2.1⟩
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
                "CellWindowViewport_hashCode_prog",
                "SelectionStateKt_SelectionStateHolder_prog",
                "CellStateDropState_DropPreview_hashCode_prog",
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

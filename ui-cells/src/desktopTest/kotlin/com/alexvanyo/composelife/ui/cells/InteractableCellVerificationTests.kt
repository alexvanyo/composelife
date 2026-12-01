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
 * Standard `@Test` suite verifying `@Composable InteractableCell` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking Switch semantics, toggle inversion, and canvas draw colors.
 */
class InteractableCellVerificationTests {
    @Test
    fun interactableCell_ui_and_click_and_draw_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_interactableCell_equiv",
            leanBody = """
                |theorem real_interactableCell_equiv (drawState : CellDrawState) (sizeFraction cornerFraction : Float32) :
                |    (∃ endSt,
                |      Jvm.runJvmRes cellUiHooks 25
                |        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog
                |        (initComposeState
                |          [(0, .ext (.user .onValueChangeFn)), (1, .i32 (if drawState.isAliveValue then 1 else 0))]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.toggledTo = some (!drawState.isAliveValue)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes cellUiHooks 250
                |        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog
                |        (initComposeState
                |          [(0, .ext (.user (.drawState drawState))),
                |           (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
                |           (7, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (8, .ext .drawScope)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.drawnColor =
                |        drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor) := by
                |  have heq1 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog =
                |      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog := rfl
                |  have heq2 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog =
                |      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog := rfl
                |  rw [heq1, heq2]
                |  exact ⟨interactableCell_onClick_flips_alive drawState,
                |    interactableCell_draw_lambda_equiv drawState sizeFraction cornerFraction⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/InteractableCellKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "InteractableCellKt_InteractableCell_lambda_0_0_prog",
                "InteractableCellKt_InteractableCell_lambda_3_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.InteractableCellUiModel",
                "theorems.InteractableCellUiModelTheorems",
                "proofs.KotlinJvmEquiv.InteractableCellUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCells.InteractableCellUiModel",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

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
 * `.class` bytecode into Lean 4 and checking UI tree, Switch semantics, toggle inversion,
 * canvas draw colors & geometry, and `updateScope` recomposition forwarding.
 */
class InteractableCellVerificationTests {
    @Test
    fun interactableCell_ui_semantics_click_draw_and_recompose_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_interactableCell_equiv",
            leanBody = """
|theorem real_interactableCell_equiv
|    (drawState : CellDrawState) (contentDesc : String)
|    (drawWidthBits drawHeightBits : UInt32) (sizeFraction cornerFraction : Float32)
|    (hasLongClick : Bool) (changed defMask : UInt32) :
|    let longOpt : Option String := if hasLongClick then some "onLongClick" else none
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 600
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_prog
|        (cellInitState drawState contentDesc sizeFraction cornerFraction hasLongClick) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes =
|        interactableCellUi cellLam00Sig cellLam10Sig cellLam20Sig cellLam30Sig longOpt ∧
|      endSt.heap.updateScopeLambda.isSome = true ∧
|      expectedCellCaptures drawState contentDesc sizeFraction cornerFraction endSt = true) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 25
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog
|        (initComposeState
|          [(0, .ext (.user .onValueChangeFn)),
|           (1, .i32 (if drawState.isAliveValue then 1 else 0))]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.user.toggledTo = some (!drawState.isAliveValue)) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 20
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_1_0_prog
|        (initComposeState [(0, .str contentDesc), (1, .ext (.user .semanticsReceiver))]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.contentDesc = some contentDesc) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 20
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_2_0_prog
|        (initComposeState
|          [(0, .ext (.toggleableState drawState.toggleableStateName)),
|           (1, .ext (.user .semanticsReceiver))]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.toggleState = some drawState.toggleableStateName) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 250
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog
|        (initComposeState
|          [(0, .ext (.user (.drawState drawState))),
|           (1, .i64 cellAliveColor), (3, .i64 cellPendingAliveColor), (5, .i64 cellPendingDeadColor),
|           (7, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (8, .ext .drawScope)]
|          { user := { drawWidthBits := drawWidthBits, drawHeightBits := drawHeightBits } }) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.user.drawnColor =
|        drawState.drawnColor? cellAliveColor cellPendingAliveColor cellPendingDeadColor ∧
|      endSt.heap.user.drawnTopLeft =
|        (if drawState == .dead then none
|         else some (expectedCellTopLeft drawWidthBits drawHeightBits sizeFraction)) ∧
|      endSt.heap.user.drawnSize =
|        (if drawState == .dead then none
|         else some (expectedCellSize drawWidthBits drawHeightBits sizeFraction)) ∧
|      endSt.heap.user.drawnCornerRadius =
|        (if drawState == .dead then none
|         else some (expectedCellCornerRadius drawWidthBits sizeFraction cornerFraction))) ∧
|    (∃ endSt,
|      Jvm.runJvmRes cellUiHooks 30
|        UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_4_prog
|        (initComposeState
|          [(0, .ext (.modifier [])), (1, .ext (.user (.drawState drawState))),
|           (2, .ext (.user (.roundRectShape sizeFraction cornerFraction))), (3, .str contentDesc),
|           (4, .ext (.user .onValueChangeFn)), (5, .null),
|           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]) =
|        some (.ext .unitObj, endSt) ∧
|      endSt.heap.recomposeCalls = 1 ∧
|      endSt.heap.recomposeArgs =
|        [[.ext (.modifier []), .ext (.user (.drawState drawState)),
|          .ext (.user (.roundRectShape sizeFraction cornerFraction)), .str contentDesc,
|          .ext (.user .onValueChangeFn), .null, .ext .composer,
|          .i32 (Compose.updateChangedFlags (changed ||| 1)), .i32 defMask]]) := by
|  have h0 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_prog := rfl
|  have h1 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_0_0_prog := rfl
|  have h2 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_1_0_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_1_0_prog := rfl
|  have h3 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_2_0_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_2_0_prog := rfl
|  have h4 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_3_0_prog := rfl
|  have h5 : UiCells.RealJvmBytecode.InteractableCellKt_InteractableCell_lambda_4_prog =
|      UiCells.KotlinJvmBytecode.InteractableCellKt_InteractableCell_lambda_4_prog := rfl
|  rw [h0, h1, h2, h3, h4, h5]
|  have ⟨hsem1, hsem2⟩ := interactableCell_semantics_lambdas_equiv drawState contentDesc
|  exact ⟨interactableCell_ui_tree_equiv drawState contentDesc sizeFraction cornerFraction hasLongClick,
|    interactableCell_onClick_flips_alive drawState,
|    hsem1, hsem2,
|    interactableCell_draw_lambda_equiv drawState drawWidthBits drawHeightBits sizeFraction cornerFraction,
|    interactableCell_updateScope_lambda_equiv drawState contentDesc sizeFraction cornerFraction changed defMask⟩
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
                "InteractableCellKt_InteractableCell_prog",
                "InteractableCellKt_InteractableCell_lambda_0_0_prog",
                "InteractableCellKt_InteractableCell_lambda_1_0_prog",
                "InteractableCellKt_InteractableCell_lambda_2_0_prog",
                "InteractableCellKt_InteractableCell_lambda_3_0_prog",
                "InteractableCellKt_InteractableCell_lambda_4_prog",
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

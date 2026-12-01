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
 * Standard `@Test` suite verifying `@Composable SelectingBox` and `PlatformNonInteractableCells`
 * by lifting their live compiled `.class` bytecode into Lean 4.
 */
class CellsOverlaysAndRendererVerificationTests {
    @Test
    fun selectingBox_draw_bytecode_equiv() {
        selBoxSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectingBox_draw_equiv",
            leanBody = """
                |theorem real_selectingBox_draw_equiv (color : UInt64) :
                |    ∃ endSt,
                |      Jvm.runJvmRes cellsOverlayBaseHooks 80
                |        UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog
                |        (initComposeState [(0, .i64 color), (2, .ext .drawScope)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.rectColor = some color ∧
                |      endSt.heap.user.dashedColor = some color := by
                |  have heq : UiCells.RealJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog =
                |      UiCells.KotlinJvmBytecode.SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog := rfl
                |  rw [heq]
                |  obtain ⟨endSt, hr, hrc, _, hdc, _, _, _⟩ := (selectingBox_draw_and_recompose_equiv color 0 0).1
                |  exact ⟨endSt, hr, hrc, hdc⟩
            """.trimMargin(),
        )
    }

    @Test
    fun nonInteractableCells_renderer_dispatch_bytecode_equiv() {
        rendererSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_nonInteractable_renderer_dispatch",
            leanBody = """
                |theorem real_nonInteractable_renderer_dispatch (disableAGSL isThumbnail : Bool) :
                |    Jvm.runJvm cellsOverlayBaseHooks 60
                |      UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog
                |      (initComposeState
                |        [(0, .ext (.user .prefsObj)), (1, .i32 (if isThumbnail then 1 else 0)),
                |         (2, .ext .composer), (3, .i32 0)]
                |        { user := { disableAGSL := disableAGSL } }) =
                |      some (.ext (.user (.implType (expectedCellsRenderer disableAGSL isThumbnail)))) := by
                |  have heq : UiCells.RealJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog =
                |      UiCells.KotlinJvmBytecode.NonInteractableCells_skikoKt_computeImplementationType_prog := rfl
                |  rw [heq]
                |  exact nonInteractable_computeImplType_equiv disableAGSL isThumbnail
            """.trimMargin(),
        )
    }

    companion object {
        private val sharedImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "KotlinJvmBytecode",
            "proofs.KotlinJvmEquiv.CellsOverlaysAndRendererUi",
        )
        private val sharedOpens = listOf(
            "ComposeJvm",
            "UiCells.KotlinJvmVerification",
        )

        private val selBoxSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/SelectingBoxKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf("SelectingBoxKt_SelectingBox_iJQMabo_lambda_0_0_prog"),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val rendererSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/NonInteractableCells_skikoKt.class",
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf("NonInteractableCells_skikoKt_computeImplementationType_prog"),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

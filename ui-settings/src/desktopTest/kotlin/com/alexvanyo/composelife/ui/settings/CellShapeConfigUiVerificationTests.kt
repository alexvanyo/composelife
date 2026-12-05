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

package com.alexvanyo.composelife.ui.settings

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable CellShapeConfigUi` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking `TextFieldDropdown` + `Spacer(16.dp)` + both
 * `RoundRectangleConfigUi` `EditableSlider`s.
 */
class CellShapeConfigUiVerificationTests {
    @Test
    fun cellShapeConfigUi_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_cellShapeConfigUi_equiv",
            leanBody = """
                |theorem real_cellShapeConfigUi_equiv
                |    (optName : String) (sId cId : Nat) (mods : List ModAttr) :
                |    ∃ endSt,
                |      Jvm.runJvmRes cellShapeHooks 1600
                |        UiSettings.RealJvmBytecode.CellShapeConfigUiKt_CellShapeConfigUi_1_prog
                |        (initComposeState
                |          [ (0, .ext (.user (.uiState optName sId cId))),
                |            (1, .ext (.modifier mods)),
                |            (2, .ext .composer),
                |            (3, .i32 0),
                |            (4, .i32 0) ]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [ .layout "Column" mods
                |            [ .custom "TextFieldDropdown" [("label", "Shape"), ("currentValue", optName)] [] [],
                |              .spacer [.custom "heightDp" [toString (Jvm.i32ToFloat32 16).toBits]],
                |              .custom "EditableSlider" [("label", "SizeFractionLabel"), ("sessionId", toString sId)] [] [],
                |              .custom "EditableSlider" [("label", "CornerFractionLabel"), ("sessionId", toString cId)] [] [] ] ] := by
                |  have heq :
                |      UiSettings.RealJvmBytecode.CellShapeConfigUiKt_CellShapeConfigUi_1_prog =
                |      UiSettings.KotlinJvmBytecode.CellShapeConfigUiKt_CellShapeConfigUi_1_prog := rfl
                |  rw [heq]
                |  exact cellShapeConfigUi_inner_ui_equiv optName sId cId mods
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/CellShapeConfigUiKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "CellShapeConfigUiKt_CellShapeConfigUi_1_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.CellShapeConfigUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiSettings.KotlinJvmVerification",
            ),
        )
    }
}

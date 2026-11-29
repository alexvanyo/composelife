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

package com.alexvanyo.composelife.ui.mobile.component

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable TextFieldDropdown` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking menu open/close/select state and icon toggling.
 */
class TextFieldDropdownVerificationTests {
    @Test
    fun textFieldDropdown_ui_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_textFieldDropdown_equiv",
            leanBody = """
                |theorem real_textFieldDropdown_equiv (label displayText : String) (isShowing : Bool) :
                |    (∃ endSt,
                |      Jvm.runJvmRes ddHooks 80
                |        UiMobile.RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog
                |        (initComposeState
                |          [(0, .ext (.user .mutBoolState)), (1, .ext .composer), (2, .i32 0)]
                |          { user := { showingValue := isShowing } }) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.icon (if isShowing then "ArrowDropUp" else "ArrowDropDown") none []]) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes ddHooks 80
                |        UiMobile.RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog
                |        (initComposeState [(0, .str displayText), (1, .ext .composer), (2, .i32 0)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.rootNodes = [.text displayText [.fillMaxWidth none]]) := by
                |  have heq3 :
                |      UiMobile.RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog =
                |      UiMobile.KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog := rfl
                |  have heq5 :
                |      UiMobile.RealJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog =
                |      UiMobile.KotlinJvmBytecode.TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog := rfl
                |  rw [heq3, heq5]
                |  have ⟨_, hIcon, hInner⟩ := textFieldDropdown_label_icon_inner_ui_equiv label displayText isShowing
                |  exact ⟨hIcon, hInner⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/TextFieldDropdownKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "TextFieldDropdownKt_TextFieldDropdown_lambda_4_3_prog",
                "TextFieldDropdownKt_TextFieldDropdown_lambda_4_5_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.TextFieldDropdownUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiMobile.KotlinJvmVerification",
            ),
        )
    }
}

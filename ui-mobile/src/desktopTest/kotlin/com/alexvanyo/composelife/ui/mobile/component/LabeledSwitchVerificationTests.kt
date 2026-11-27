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
 * Standard `@Test` suite verifying `@Composable LabeledSwitch` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking Row/Switch synchronization and semantics description.
 */
class LabeledSwitchVerificationTests {
    @Test
    fun labeledSwitch_ui_and_semantics_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_labeledSwitch_equiv",
            leanBody = """
                |theorem real_labeledSwitch_equiv (checked enabled : Bool) (label : String) :
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSwitchHooks 600
                |        UiMobile.RealJvmBytecode.LabeledSwitchKt_LabeledSwitch_prog
                |        (initComposeState
                |          [(0, .str "Setting Label"), (1, .i32 (if checked then 1 else 0)),
                |           (2, .ext (.lambda "onCheckedChange" 0)), (3, .ext (.modifier [])),
                |           (4, .i32 (if enabled then 1 else 0)), (5, .ext .interactionSource),
                |           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      UiNode.hasText "Setting Label" endSt.heap.rootNodes = true) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes labeledSwitchHooks 20
                |        UiMobile.RealJvmBytecode.LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog
                |        (initComposeState [(0, .str label), (1, .ext (.user .semanticsReceiver))]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.contentDesc = some label) := by
                |  have heq1 : UiMobile.RealJvmBytecode.LabeledSwitchKt_LabeledSwitch_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSwitchKt_LabeledSwitch_prog := rfl
                |  have heq2 : UiMobile.RealJvmBytecode.LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog =
                |      UiMobile.KotlinJvmBytecode.LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog := rfl
                |  rw [heq1, heq2]
                |  have ⟨endSt, hr, hn, _⟩ := labeledSwitch_ui_tree_equiv checked enabled
                |  refine ⟨⟨endSt, hr, ?_⟩, (labeledSwitch_semantics_and_recompose_equiv label).1⟩
                |  rw [hn]
                |  exact labeledSwitch_has_label_text "Setting Label" checked enabled "onCheckedChange" _
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-mobile",
            classResourcePath = "com/alexvanyo/composelife/ui/mobile/component/LabeledSwitchKt.class",
            realBytecodeNamespace = "UiMobile.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "LabeledSwitchKt_LabeledSwitch_prog",
                "LabeledSwitchKt_LabeledSwitch_lambda_1_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.LabeledSwitchUiModel",
                "theorems.LabeledSwitchUiModelTheorems",
                "proofs.KotlinJvmEquiv.LabeledSwitchUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiMobile.LabeledSwitchUiModel",
                "UiMobile.KotlinJvmVerification",
            ),
        )
    }
}

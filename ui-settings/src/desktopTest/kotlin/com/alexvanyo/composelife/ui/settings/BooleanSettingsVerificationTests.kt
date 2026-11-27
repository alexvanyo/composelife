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
 * Standard `@Test` suite verifying all 5 remaining boolean `LabeledSwitch` settings UIs by lifting
 * their live compiled `.class` bytecode into Lean 4.
 */
class BooleanSettingsVerificationTests {
    @Test
    fun disableAGSLUi_bytecode_equiv() {
        verifyToggleSpec("DisableAGSLUiKt", "DisableAGSLUi_1_prog", "DisableAGSL", "disableAGSLUi_all_equiv")
    }

    @Test
    fun disableOpenGLUi_bytecode_equiv() {
        verifyToggleSpec("DisableOpenGLUiKt", "DisableOpenGLUi_1_prog", "DisableOpenGL", "disableOpenGLUi_all_equiv")
    }

    @Test
    fun doNotKeepProcessUi_bytecode_equiv() {
        verifyToggleSpec(
            "DoNotKeepProcessUiKt",
            "DoNotKeepProcessUi_1_prog",
            "DoNotKeepProcess",
            "doNotKeepProcessUi_all_equiv",
        )
    }

    @Test
    fun enableWindowShapeClippingUi_bytecode_equiv() {
        verifyToggleSpec(
            "EnableWindowShapeClippingUiKt",
            "EnableWindowShapeClippingUi_1_prog",
            "EnableWindowShapeClipping",
            "enableWindowShapeClippingUi_all_equiv",
        )
    }

    @Test
    fun clipboardWatchingOnboardingCompletedUi_bytecode_equiv() {
        verifyToggleSpec(
            "ClipboardWatchingOnboardingCompletedUiKt",
            "ClipboardWatchingOnboardingCompletedUi_1_prog",
            "ClipboardWatchingOnboardingCompleted",
            "clipboardOnboardingUi_all_equiv",
        )
    }

    private fun verifyToggleSpec(className: String, methodSuffix: String, label: String, equivTheorem: String) {
        val progName = "${className}_$methodSuffix"
        val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/$className.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(progName),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.BooleanSettingsUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiSettings.KotlinJvmVerification",
            ),
        )
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_$equivTheorem",
            leanBody = """
                |theorem real_$equivTheorem (v : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes boolSettingHooks 320 UiSettings.RealJvmBytecode.$progName
                |        (initComposeState
                |          [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "LabeledSwitch" [("label", "$label"), ("checked", if v then "true" else "false")] [] []] := by
                |  have heq : UiSettings.RealJvmBytecode.$progName =
                |      UiSettings.KotlinJvmBytecode.$progName := rfl
                |  rw [heq]
                |  have ⟨endSt, hr, hn, _⟩ := ($equivTheorem v).1
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }
}

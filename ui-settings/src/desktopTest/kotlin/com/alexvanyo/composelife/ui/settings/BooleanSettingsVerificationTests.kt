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
        verifyToggleSpec("DisableAGSLUiKt", "DisableAGSLUi", "DisableAGSL", "disableAGSLUi_all_equiv")
    }

    @Test
    fun disableOpenGLUi_bytecode_equiv() {
        verifyToggleSpec("DisableOpenGLUiKt", "DisableOpenGLUi", "DisableOpenGL", "disableOpenGLUi_all_equiv")
    }

    @Test
    fun doNotKeepProcessUi_bytecode_equiv() {
        verifyToggleSpec(
            "DoNotKeepProcessUiKt",
            "DoNotKeepProcessUi",
            "DoNotKeepProcess",
            "doNotKeepProcessUi_all_equiv",
        )
    }

    @Test
    fun enableWindowShapeClippingUi_bytecode_equiv() {
        verifyToggleSpec(
            "EnableWindowShapeClippingUiKt",
            "EnableWindowShapeClippingUi",
            "EnableWindowShapeClipping",
            "enableWindowShapeClippingUi_all_equiv",
        )
    }

    @Test
    fun clipboardWatchingOnboardingCompletedUi_bytecode_equiv() {
        verifyToggleSpec(
            "ClipboardWatchingOnboardingCompletedUiKt",
            "ClipboardWatchingOnboardingCompletedUi",
            "ClipboardWatchingOnboardingCompleted",
            "clipboardOnboardingUi_all_equiv",
        )
    }

    private fun verifyToggleSpec(className: String, methodBase: String, label: String, equivTheorem: String) {
        val progMain = "${className}_${methodBase}_prog"
        val prog1 = "${className}_${methodBase}_1_prog"
        val progLam1 = "${className}_${methodBase}_lambda_1_prog"
        val progLam20 = "${className}_${methodBase}_lambda_2_0_prog"
        val progLam3 = "${className}_${methodBase}_lambda_3_prog"
        val allProgs = listOf(progMain, prog1, progLam1, progLam20, progLam3)
        val eqLines = allProgs.mapIndexed { idx, p ->
            """
                |  have heq$idx : UiSettings.RealJvmBytecode.$p =
                |      UiSettings.KotlinJvmBytecode.$p := rfl
            """.trimMargin()
        }.joinToString("\n")
        val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/$className.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = allProgs,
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
                |      Jvm.runJvmRes boolSettingHooks 320 UiSettings.RealJvmBytecode.$prog1
                |        (initComposeState
                |          [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "set" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "LabeledSwitch"
                |          [("label", "$label"), ("checked", if v then "true" else "false"),
                |           ("onCheckedChange", "set")] [] []] := by
                |$eqLines
                |  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 heq4))
                |  rw [heq1]
                |  have ⟨endSt, hr, hn, _⟩ := ($equivTheorem v 0 0).1
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }
}

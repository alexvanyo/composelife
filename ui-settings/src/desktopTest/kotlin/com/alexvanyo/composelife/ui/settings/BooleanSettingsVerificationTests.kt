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
        verifyToggleSpec(
            className = "DisableAGSLUiKt",
            methodBase = "DisableAGSLUi",
            label = "DisableAGSL",
            setterName = "setDisableAGSL",
            onCheckedSig = "disableAGSLOnCheckedSig",
            equivTheorem = "disableAGSLUi_all_equiv",
        )
    }

    @Test
    fun disableOpenGLUi_bytecode_equiv() {
        verifyToggleSpec(
            className = "DisableOpenGLUiKt",
            methodBase = "DisableOpenGLUi",
            label = "DisableOpenGL",
            setterName = "setDisableOpenGL",
            onCheckedSig = "disableOpenGLOnCheckedSig",
            equivTheorem = "disableOpenGLUi_all_equiv",
        )
    }

    @Test
    fun doNotKeepProcessUi_bytecode_equiv() {
        verifyToggleSpec(
            className = "DoNotKeepProcessUiKt",
            methodBase = "DoNotKeepProcessUi",
            label = "DoNotKeepProcess",
            setterName = "setDoNotKeepProcess",
            onCheckedSig = "doNotKeepProcessOnCheckedSig",
            equivTheorem = "doNotKeepProcessUi_all_equiv",
        )
    }

    @Test
    fun enableWindowShapeClippingUi_bytecode_equiv() {
        verifyToggleSpec(
            className = "EnableWindowShapeClippingUiKt",
            methodBase = "EnableWindowShapeClippingUi",
            label = "EnableWindowShapeClipping",
            setterName = "setEnableWindowShapeClipping",
            onCheckedSig = "enableWindowShapeClippingOnCheckedSig",
            equivTheorem = "enableWindowShapeClippingUi_all_equiv",
        )
    }

    @Test
    fun clipboardWatchingOnboardingCompletedUi_bytecode_equiv() {
        verifyToggleSpec(
            className = "ClipboardWatchingOnboardingCompletedUiKt",
            methodBase = "ClipboardWatchingOnboardingCompletedUi",
            label = "ClipboardWatchingOnboardingCompleted",
            setterName = "setCompletedClipboardWatchingOnboarding",
            onCheckedSig = "clipboardOnboardingOnCheckedSig",
            equivTheorem = "clipboardOnboardingUi_all_equiv",
        )
    }

    private fun verifyToggleSpec(
        className: String,
        methodBase: String,
        label: String,
        setterName: String,
        onCheckedSig: String,
        equivTheorem: String,
    ) {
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
                |    (∃ endSt,
                |      Jvm.runJvmRes boolSettingHooks 320 UiSettings.RealJvmBytecode.$prog1
                |        (initComposeState
                |          [(0, .i32 (if v then 1 else 0)), (1, .ext (.lambda "$setterName" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "LabeledSwitch"
                |          [("label", "$label"), ("checked", if v then "true" else "false"),
                |           ("onCheckedChange", $onCheckedSig)] [] []]) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes boolSettingHooks 40 UiSettings.RealJvmBytecode.$progLam20
                |        (initComposeState
                |          [(0, .ext .coroutineScope), (1, .ext (.lambda "$setterName" 0)),
                |           (2, .i32 (if v then 1 else 0))]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.launchedSetter = some "$setterName" ∧
                |      endSt.heap.user.launchedArg = some (if v then "true" else "false")) := by
                |$eqLines
                |  have _ := And.intro heq0 (And.intro heq2 heq4)
                |  rw [heq1, heq3]
                |  have ⟨⟨endSt, hr, hn, _⟩, hlam20, _⟩ := $equivTheorem v 0 0
                |  exact ⟨⟨endSt, hr, hn⟩, hlam20⟩
            """.trimMargin(),
        )
    }
}

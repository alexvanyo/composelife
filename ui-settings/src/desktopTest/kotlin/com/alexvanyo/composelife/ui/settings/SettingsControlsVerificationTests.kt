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
 * Standard `@Test` suite verifying `@Composable AlgorithmImplementationUi`, `DarkThemeConfigUi`,
 * and `EnableClipboardWatchingUi` by lifting their live compiled `.class` bytecode into Lean 4.
 */
class SettingsControlsVerificationTests {
    @Test
    fun algorithmImplementationUi_bytecode_equiv() {
        algSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_algorithmImplementationUi_equiv",
            leanBody = """
                |theorem real_algorithmImplementationUi_equiv (choice : AlgorithmChoice) :
                |    ∃ endSt,
                |      Jvm.runJvmRes settingsCtrlHooks 350
                |        UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
                |        (initComposeState
                |          [(0, .ext (.user (.algType choice))), (1, .ext (.lambda "setAlg" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes = algorithmImplementationUiTree choice := by
                |  have heq0 : UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog =
                |      UiSettings.KotlinJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog := rfl
                |  have heq1 : UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog =
                |      UiSettings.KotlinJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog := rfl
                |  have heq2 :
                |      UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog =
                |      UiSettings.KotlinJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog := rfl
                |  have heq3 :
                |      UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog =
                |      UiSettings.KotlinJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog := rfl
                |  have heq4 :
                |      UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog =
                |      UiSettings.KotlinJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog := rfl
                |  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 heq4))
                |  rw [heq1]
                |  have ⟨endSt, hr, hn, _⟩ := algorithmImplementationUi_tree_equiv choice
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    @Test
    fun darkThemeConfigUi_bytecode_equiv() {
        darkSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_darkThemeConfigUi_equiv",
            leanBody = """
                |theorem real_darkThemeConfigUi_equiv (choice : DarkThemeChoice) :
                |    ∃ endSt,
                |      Jvm.runJvmRes settingsCtrlHooks 520
                |        UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
                |        (initComposeState
                |          [(0, .ext (.user (.darkType choice))), (1, .ext (.lambda "setDark" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes = darkThemeConfigUiTree choice := by
                |  have heq0 : UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_prog =
                |      UiSettings.KotlinJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_prog := rfl
                |  have heq1 : UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog =
                |      UiSettings.KotlinJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog := rfl
                |  have heq2 : UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog =
                |      UiSettings.KotlinJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog := rfl
                |  have heq3 : UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog =
                |      UiSettings.KotlinJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog := rfl
                |  have heq4 : UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog =
                |      UiSettings.KotlinJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog := rfl
                |  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 heq4))
                |  rw [heq1]
                |  have ⟨endSt, hr, hn, _⟩ := darkThemeConfigUi_tree_equiv choice
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    @Test
    fun enableClipboardWatchingUi_bytecode_equiv() {
        clipSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_enableClipboardWatchingUi_equiv",
            leanBody = """
                |theorem real_enableClipboardWatchingUi_equiv (enabled : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes settingsCtrlHooks 320
                |        UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
                |        (initComposeState
                |          [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.lambda "setClip" 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes = enableClipboardWatchingUiTree enabled := by
                |  have heq0 :
                |      UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog =
                |      UiSettings.KotlinJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog := rfl
                |  have heq1 :
                |      UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog =
                |      UiSettings.KotlinJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog := rfl
                |  have heq2 :
                |      UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog =
                |      UiSettings.KotlinJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog := rfl
                |  have heq3 :
                |      UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog =
                |      UiSettings.KotlinJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog := rfl
                |  have heq4 :
                |      UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog =
                |      UiSettings.KotlinJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog := rfl
                |  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 heq4))
                |  rw [heq1]
                |  have ⟨endSt, hr, hn, _⟩ := enableClipboardWatchingUi_tree_equiv enabled
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val sharedImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "KotlinJvmBytecode",
            "models.SettingsControlsUiModel",
            "theorems.SettingsControlsUiModelTheorems",
            "proofs.KotlinJvmEquiv.SettingsControlsUi",
        )
        private val sharedOpens = listOf(
            "ComposeJvm",
            "UiSettings.SettingsControlsUiModel",
            "UiSettings.KotlinJvmVerification",
        )

        private val algSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val darkSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "DarkThemeConfigUiKt_DarkThemeConfigUi_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val clipSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

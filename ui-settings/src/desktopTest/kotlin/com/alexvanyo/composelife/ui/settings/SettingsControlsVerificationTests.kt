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
        val fnCls = "$PKG/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$1\$1"
        val suspCls = "$PKG/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$3\$1\$1"
        val eqLines = algSpec.requiredProgs.mapIndexed { idx, p ->
            "  have heq$idx : UiSettings.RealJvmBytecode.$p =\n" +
                "      UiSettings.KotlinJvmBytecode.$p := rfl"
        }.joinToString("\n")
        algSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_algorithmImplementationUi_equiv",
            leanBody = """
|theorem real_algorithmImplementationUi_equiv (choice : AlgorithmChoice) :
|    (∃ endSt,
|      Jvm.runJvmRes settingsCtrlHooks 350
|        UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog
|        (initComposeState
|          [(0, .ext (.user (.algType choice))), (1, .ext (.lambda "setAlg" 0)),
|           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes = algorithmImplementationUiTree choice) ∧
|    (let jh0 := mkSettingsCtrlInnerHeap "$fnCls" "$suspCls"
|     ∃ st1 st2,
|       Jvm.runJvmRes settingsCtrlInnerHooks 30
|         UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_init_prog
|         (initComposeState [(0, .heapRef 1), (1, .heapRef 0),
|           (2, .ext (.user (.algOption choice))), (3, .null)] default jh0) =
|         some (.unit, st1) ∧
|       Jvm.runJvmRes settingsCtrlInnerHooks 80
|         UiSettings.RealJvmBytecode.AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invokeSuspend_prog
|         (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
|         some (.ext .unitObj, st2) ∧
|       st2.heap.user.appliedSetter = some "setAlgorithmChoice" ∧
|       st2.heap.user.appliedArg = some choice.optionName) := by
|$eqLines
|  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 (And.intro heq4 (And.intro heq5
|    (And.intro heq6 (And.intro heq9 (And.intro heq10 heq11)))))))
|  rw [heq1, heq7, heq8]
|  have ⟨endSt, hr, hn, _⟩ := algorithmImplementationUi_tree_equiv choice
|  exact ⟨⟨endSt, hr, hn⟩, algorithmImplementationUi_inner_setter_equiv choice⟩
            """.trimMargin(),
        )
    }

    @Test
    fun darkThemeConfigUi_bytecode_equiv() {
        val fnCls = "$PKG/DarkThemeConfigUiKt\$DarkThemeConfigUi\$1\$1"
        val suspCls = "$PKG/DarkThemeConfigUiKt\$DarkThemeConfigUi\$3\$1\$1\$1"
        val eqLines = darkSpec.requiredProgs.mapIndexed { idx, p ->
            "  have heq$idx : UiSettings.RealJvmBytecode.$p =\n" +
                "      UiSettings.KotlinJvmBytecode.$p := rfl"
        }.joinToString("\n")
        darkSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_darkThemeConfigUi_equiv",
            leanBody = """
|theorem real_darkThemeConfigUi_equiv (choice : DarkThemeChoice) :
|    (∃ endSt,
|      Jvm.runJvmRes settingsCtrlHooks 520
|        UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog
|        (initComposeState
|          [(0, .ext (.user (.darkType choice))), (1, .ext (.lambda "setDark" 0)),
|           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes = darkThemeConfigUiTree choice) ∧
|    (let jh0 := mkSettingsCtrlInnerHeap "$fnCls" "$suspCls"
|     ∃ st1 st2,
|       Jvm.runJvmRes settingsCtrlInnerHooks 30
|         UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_init_prog
|         (initComposeState [(0, .heapRef 1), (1, .heapRef 0),
|           (2, .ext (.user (.darkOption choice))), (3, .null)] default jh0) =
|         some (.unit, st1) ∧
|       Jvm.runJvmRes settingsCtrlInnerHooks 80
|         UiSettings.RealJvmBytecode.DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invokeSuspend_prog
|         (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
|         some (.ext .unitObj, st2) ∧
|       st2.heap.user.appliedSetter = some "setDarkThemeConfig" ∧
|       st2.heap.user.appliedArg = some choice.optionName) := by
|$eqLines
|  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 (And.intro heq4 (And.intro heq5
|    (And.intro heq6 (And.intro heq9 (And.intro heq10 heq11)))))))
|  rw [heq1, heq7, heq8]
|  have ⟨endSt, hr, hn, _⟩ := darkThemeConfigUi_tree_equiv choice
|  exact ⟨⟨endSt, hr, hn⟩, darkThemeConfigUi_inner_setter_equiv choice⟩
            """.trimMargin(),
        )
    }

    @Test
    fun enableClipboardWatchingUi_bytecode_equiv() {
        val fnCls = "$PKG/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$1\$1"
        val suspCls = "$PKG/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$3\$1\$1"
        val eqLines = clipSpec.requiredProgs.mapIndexed { idx, p ->
            "  have heq$idx : UiSettings.RealJvmBytecode.$p =\n" +
                "      UiSettings.KotlinJvmBytecode.$p := rfl"
        }.joinToString("\n")
        clipSpec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_enableClipboardWatchingUi_equiv",
            leanBody = """
|theorem real_enableClipboardWatchingUi_equiv (enabled : Bool) :
|    (∃ endSt,
|      Jvm.runJvmRes settingsCtrlHooks 320
|        UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog
|        (initComposeState
|          [(0, .i32 (if enabled then 1 else 0)), (1, .ext (.lambda "setClip" 0)),
|           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
|        some (.unit, endSt) ∧
|      endSt.heap.rootNodes = enableClipboardWatchingUiTree enabled) ∧
|    (let jh0 := mkSettingsCtrlInnerHeap "$fnCls" "$suspCls"
|     ∃ st1 st2,
|       Jvm.runJvmRes settingsCtrlInnerHooks 30
|         UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_init_prog
|         (initComposeState [(0, .heapRef 1), (1, .heapRef 0),
|           (2, .i32 (if enabled then 1 else 0)), (3, .null)] default jh0) =
|         some (.unit, st1) ∧
|       Jvm.runJvmRes settingsCtrlInnerHooks 60
|         UiSettings.RealJvmBytecode.EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invokeSuspend_prog
|         (initComposeState [(0, .heapRef 1), (1, .ext .unitObj)] st1.heap st1.jvmHeap) =
|         some (.ext .unitObj, st2) ∧
|       st2.heap.user.appliedSetter = some "setEnableClipboardWatching" ∧
|       st2.heap.user.appliedArg = some (if enabled then "true" else "false")) := by
|$eqLines
|  have _ := And.intro heq0 (And.intro heq2 (And.intro heq3 (And.intro heq4 (And.intro heq5
|    (And.intro heq6 (And.intro heq9 (And.intro heq10 heq11)))))))
|  rw [heq1, heq7, heq8]
|  have ⟨endSt, hr, hn, _⟩ := enableClipboardWatchingUi_tree_equiv enabled
|  exact ⟨⟨endSt, hr, hn⟩, enableClipboardWatchingUi_inner_setter_equiv enabled⟩
            """.trimMargin(),
        )
    }

    companion object {
        private const val PKG = "com/alexvanyo/composelife/ui/settings"

        private val sharedImports = listOf(
            "Jvm.Semantics",
            "ComposeJvmSemantics",
            "KotlinJvmBytecode",
            "models.SettingsControlsUiModel",
            "theorems.SettingsControlsUiModelTheorems",
            "proofs.KotlinJvmEquiv.SettingsControlsUi",
            "proofs.KotlinJvmEquiv.SettingsControlsInnerUi",
        )
        private val sharedOpens = listOf(
            "ComposeJvm",
            "UiSettings.SettingsControlsUiModel",
            "UiSettings.KotlinJvmVerification",
        )

        private val algSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "$PKG/AlgorithmImplementationUiKt.class",
            extraClassResourcePaths = listOf(
                "$PKG/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$1\$1.class",
                "$PKG/AlgorithmImplementationUiKt\$AlgorithmImplementationUi\$3\$1\$1.class",
            ),
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_1_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_2_0_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_lambda_3_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_1_1_invoke_1_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_init_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invokeSuspend_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_create_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_prog",
                "AlgorithmImplementationUiKt_AlgorithmImplementationUi_3_1_1_invoke_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val darkSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "$PKG/DarkThemeConfigUiKt.class",
            extraClassResourcePaths = listOf(
                "$PKG/DarkThemeConfigUiKt\$DarkThemeConfigUi\$1\$1.class",
                "$PKG/DarkThemeConfigUiKt\$DarkThemeConfigUi\$3\$1\$1\$1.class",
            ),
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "DarkThemeConfigUiKt_DarkThemeConfigUi_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_1_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_1_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_2_0_0_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_lambda_3_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_1_1_invoke_1_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_init_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invokeSuspend_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_create_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_prog",
                "DarkThemeConfigUiKt_DarkThemeConfigUi_3_1_1_1_invoke_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )

        private val clipSpec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "$PKG/EnableClipboardWatchingUiKt.class",
            extraClassResourcePaths = listOf(
                "$PKG/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$1\$1.class",
                "$PKG/EnableClipboardWatchingUiKt\$EnableClipboardWatchingUi\$3\$1\$1.class",
            ),
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_1_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_2_0_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_lambda_3_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_1_1_invoke_1_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_init_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invokeSuspend_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_create_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_prog",
                "EnableClipboardWatchingUiKt_EnableClipboardWatchingUi_3_1_1_invoke_1_prog",
            ),
            defaultImports = sharedImports,
            defaultOpens = sharedOpens,
        )
    }
}

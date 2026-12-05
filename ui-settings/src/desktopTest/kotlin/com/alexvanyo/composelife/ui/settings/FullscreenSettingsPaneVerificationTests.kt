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
 * Standard `@Test` suite verifying `@Composable FullscreenSettingsPane` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking conditional list/detail pane composition.
 */
class FullscreenSettingsPaneVerificationTests {
    @Test
    fun fullscreenSettingsPane_endToEnd_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_fullscreenSettingsPane_equiv",
            leanBody = """
                |theorem real_fullscreenSettingsPane_equiv (showList showDetail : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes (fullscreenHooks fullscreenExecSlot) 300
                |        UiSettings.RealJvmBytecode.FullscreenSettingsPaneKt_FullscreenSettingsPane_prog
                |        (initComposeState
                |          [(0, .ext (.user .detailPaneCtx)), (1, .ext (.user (.listPaneState showList showDetail))),
                |           (2, .ext (.user .detailPaneState)), (3, .ext (.lambda "onBack" 0)),
                |           (4, .ext (.lambda "setCat" 0)), (5, .ext (.modifier [])),
                |           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "ListDetailPaneScaffold"
                |          [("showList", if showList then "true" else "false"),
                |           ("showDetail", if showDetail then "true" else "false"),
                |           ("onBack", "onBack")] []
                |          ((if showList then
                |              [.custom "FullscreenSettingsListPane" [("setCat", "setCat"), ("onBack", "onBack")] [] []]
                |            else []) ++
                |           (if showDetail then
                |              [.custom "FullscreenSettingsDetailPane" [("onBack", "onBack")] [] []]
                |            else []))] := by
                |  have heq : UiSettings.RealJvmBytecode.FullscreenSettingsPaneKt_FullscreenSettingsPane_prog =
                |      UiSettings.KotlinJvmBytecode.FullscreenSettingsPaneKt_FullscreenSettingsPane_prog := rfl
                |  rw [heq]
                |  have ⟨endSt, hr, hn, _⟩ := fullscreenSettingsPane_endToEnd_equiv showList showDetail
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/FullscreenSettingsPaneKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf("FullscreenSettingsPaneKt_FullscreenSettingsPane_prog"),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.FullscreenSettingsPaneUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiSettings.KotlinJvmVerification",
            ),
        )
    }
}

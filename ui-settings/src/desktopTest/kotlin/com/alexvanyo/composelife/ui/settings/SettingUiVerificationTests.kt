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
 * Standard `@Test` suite verifying `@Composable SettingUi` and `QuickAccessSetting.setting` by
 * lifting the live compiled `.class` bytecode into Lean 4 and checking all 14 setting routes,
 * conditional `QuickAccessSettingHeader` rendering, and 12-way `QuickAccessSetting.setting` mapping.
 */
class SettingUiVerificationTests {
    @Test
    fun settingUi_router_and_getSetting_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_settingUi_equiv",
            leanBody = """
                |theorem real_settingUi_equiv
                |    (k : SettingKind) (q : QuickAccessKind) (isFav hasOpen : Bool) :
                |    (∃ endSt,
                |      Jvm.runJvmRes settingUiHooks 900
                |        UiSettings.RealJvmBytecode.SettingUiKt_SettingUi_lambda_0_prog
                |        (initComposeState
                |          [ (0, .ext (.user (.settingObj k))), (1, .ext (.user .prefsHolder)),
                |            (2, .ext (.user .prefs)),
                |            (3, if hasOpen then .ext (.user (.onOpenFn 0)) else .null),
                |            (4, .ext (.user (.ctxObj "alg"))), (5, .ext (.user (.ctxObj "preview"))),
                |            (6, .ext (.user (.ctxObj "dark"))), (7, .ext (.user (.ctxObj "shape"))),
                |            (8, .ext (.user (.ctxObj "syncMetered"))), (9, .ext (.user (.ctxObj "syncPeriod"))),
                |            (10, .ext (.user (.ctxObj "sources"))), (11, .ext (.user (.ctxObj "agsl"))),
                |            (12, .ext (.user (.ctxObj "opengl"))), (13, .ext (.user (.ctxObj "donotkeep"))),
                |            (14, .ext (.user (.ctxObj "clip"))), (15, .ext (.user (.ctxObj "clipOnboard"))),
                |            (16, .ext (.user (.ctxObj "winClip"))), (17, .ext (.user (.ctxObj "prune"))),
                |            (18, .ext .composer), (19, .i32 0) ]
                |          { user := { isFavInSet := isFav } }) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [ .layout "Column" []
                |            ((if k.toQuickAccess?.isSome then
                |                [ .custom "QuickAccessSettingHeader"
                |                    [ ("isFavorite", if isFav then "true" else "false"),
                |                      ("hasOnOpenInSettings", if hasOpen then "true" else "false") ] [] [] ]
                |              else []) ++
                |             [ .custom k.uiName [] [] [] ]) ]) ∧
                |    Jvm.runJvm settingUiHooks 120 UiSettings.RealJvmBytecode.SettingUiKt_getSetting_prog
                |      (initComposeState [(0, .ext (.user (.quickAccessObj q)))]) =
                |      some (.ext (.user (.settingObj q.toSetting))) := by
                |  have heq0 :
                |      UiSettings.RealJvmBytecode.SettingUiKt_SettingUi_lambda_0_prog =
                |      UiSettings.KotlinJvmBytecode.SettingUiKt_SettingUi_lambda_0_prog := rfl
                |  have heqG :
                |      UiSettings.RealJvmBytecode.SettingUiKt_getSetting_prog =
                |      UiSettings.KotlinJvmBytecode.SettingUiKt_getSetting_prog := rfl
                |  rw [heq0, heqG]
                |  exact ⟨settingUi_content_router_equiv k isFav hasOpen, quickAccessSetting_getSetting_equiv q⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/SettingUiKt.class",
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "SettingUiKt_SettingUi_lambda_0_prog",
                "SettingUiKt_getSetting_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.SettingUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiSettings.KotlinJvmVerification",
            ),
        )
    }
}

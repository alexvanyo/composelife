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

package com.alexvanyo.composelife.ui.app

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying the top-level `ComposeLifeAppKt` entry point by lifting the
 * live compiled `.class` bytecode into Lean 4 and checking startup phase safety and Crossfade
 * `contentKey` bijection theorems against `RealJvmBytecode`.
 */
class ComposeLifeAppVerificationTests {
    @Test
    fun composeLifeApp_startup_phases_and_crossfade_contentKey_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_composeLifeApp_entry_equiv",
            leanBody = """
                |theorem real_composeLifeApp_entry_equiv
                |    (phase : ComposeLifeAppPhase) (prefs : LoadedPreferencesModel) (winSize : UInt64) :
                |    (∃ endSt,
                |      Jvm.runJvmRes caeHooks 40
                |        UiApp.RealJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_0_0_prog
                |        (caeInit [(0, caePhaseVal phase)]) =
                |        some (.boxedInt (UInt32.ofNat (appPhaseContentKey phase)), endSt)) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes caeHooks 280
                |        UiApp.RealJvmBytecode.ComposeLifeAppKt_rememberComposeLifeAppState_prog
                |        (caeInit [(0, .ext (.prefs (.success prefs))), (1, .ext (.uiGraph 1)),
                |                  (2, .ext (.windowSizeClass 1)), (3, .i64 winSize),
                |                  (5, .ext .composer), (6, .i32 0)]) =
                |        some (.heapRef 3, endSt) ∧
                |      endSt.jvmHeap.readField? (.heapRef 3) "${'$'}uiWithLoadedPreferencesGraph" =
                |        some (.ext (.uiWithLoadedGraph prefs)) ∧
                |      endSt.heap.uiEvents = [.rememberMutableBackstack true true] ∧
                |      resolveComposeLifeAppPhase (.success prefs) =
                |        .loadedPreferences prefs ⟨initialAppBackstack, initialCardsState⟩) := by
                |  have heqKey :
                |      UiApp.RealJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_0_0_prog =
                |      UiApp.KotlinJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_0_0_prog := rfl
                |  have heqState :
                |      UiApp.RealJvmBytecode.ComposeLifeAppKt_rememberComposeLifeAppState_prog =
                |      UiApp.KotlinJvmBytecode.ComposeLifeAppKt_rememberComposeLifeAppState_prog := rfl
                |  have heqUi :
                |      UiApp.RealJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUi_prog =
                |      UiApp.KotlinJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUi_prog := rfl
                |  have heqLoaded :
                |      UiApp.RealJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_prog =
                |      UiApp.KotlinJvmBytecode.ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_prog := rfl
                |  have _ := And.intro heqUi heqLoaded
                |  rw [heqKey, heqState]
                |  exact ⟨cae_crossfade_contentKey_matches_model phase,
                |    cae_rememberComposeLifeAppState_success_equiv prefs winSize⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-app",
            classResourcePath = "com/alexvanyo/composelife/ui/app/ComposeLifeAppKt.class",
            realBytecodeNamespace = "UiApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ComposeLifeAppKt_ComposeLifeAppUi_prog",
                "ComposeLifeAppKt_ComposeLifeAppUiWithLoadedPreferences_prog",
                "ComposeLifeAppKt_rememberComposeLifeAppState_prog",
                "ComposeLifeAppKt_ComposeLifeAppUi_V48LIbA_lambda_0_0_0_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "KotlinJvmBytecode",
                "ComposeLife.UiApp.ComposeLifeAppMasterModel",
                "ComposeLife.UiApp.NavigationModel",
                "ComposeLife.UiApp.InteractiveUniverseModel",
                "ComposeLife.Preferences.Model",
                "theorems.ComposeLifeAppMasterTheorems",
                "proofs.KotlinJvmEquiv.ComposeLifeAppEntryEquiv",
            ),
            defaultOpens = listOf(
                "Preferences.Model",
                "ComposeLife.UiApp.NavigationModel",
                "ComposeLife.UiApp.InteractiveUniverseModel",
                "ComposeLife.UiApp.MasterModel",
                "UiApp.KotlinJvmVerification",
            ),
        )
    }
}

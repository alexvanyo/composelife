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

package com.alexvanyo.composelife.ui.app.info

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable ColumnScope.InfoItem` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking UI-tree, semantics, and toggle-interaction theorems.
 */
class InfoItemUiVerificationTests {
    @Test
    fun infoItem_ui_properties_and_click_toggle_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_infoItem_ui_and_click_equiv",
            leanBody = """
                |theorem real_infoItem_ui_and_click_equiv (isEditing isChecked : Bool) (labelText : String) :
                |    (∃ endSt,
                |      Jvm.runJvmRes (infoHooks (fun _ _ _ _ => none) infoExecMid) 300
                |        UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_prog
                |        (initComposeState
                |          [(0, .ext .columnScope), (1, .ext (.user .contentObj)),
                |           (2, .ext (.user (.targetState isEditing))), (3, .ext (.modifier [])),
                |           (4, .ext .composer), (5, .i32 0), (6, .i32 0)]
                |          { user := { isChecked := isChecked, labelText := labelText } }) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes = infoItemUi isEditing isChecked labelText) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes infoBaseHooks 20
                |        UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog
                |        (initComposeState [(0, .ext (.user .contentObj))]
                |          { user := { isChecked := isChecked } }) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.user.isChecked = !isChecked) := by
                |  have heq0 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_prog := rfl
                |  have heq1 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog := rfl
                |  have heq2 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_1_0_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_1_0_prog := rfl
                |  have heq3 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog := rfl
                |  have heq4 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_0_prog := rfl
                |  have heq5 : UiApp.RealJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_1_prog =
                |      UiApp.KotlinJvmBytecode.CellUniverseInfoItemKt_InfoItem_lambda_1_prog := rfl
                |  have heqS0 : UiApp.RealJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_init_prog =
                |      UiApp.KotlinJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_init_prog := rfl
                |  have heqS1 :
                |      UiApp.RealJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_getLambda_1574566822_ComposeLife_ui_app_prog =
                |      UiApp.KotlinJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_getLambda_1574566822_ComposeLife_ui_app_prog := rfl
                |  have heqS2 :
                |      UiApp.RealJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_lambda_1574566822_lambda_0_prog =
                |      UiApp.KotlinJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_lambda_1574566822_lambda_0_prog := rfl
                |  have heqS3 : UiApp.RealJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_clinit_prog =
                |      UiApp.KotlinJvmBytecode.ComposableSingletons_CellUniverseInfoItemKt_clinit_prog := rfl
                |  have _ := And.intro heq2 (And.intro heq3 (And.intro heq4 (And.intro heq5
                |    (And.intro heqS0 (And.intro heqS1 (And.intro heqS2 heqS3))))))
                |  rw [heq0, heq1]
                |  exact ⟨infoItem_ui_tree_equiv isEditing isChecked labelText, infoItem_onClick_toggles_isChecked isChecked⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-app",
            classResourcePath = "com/alexvanyo/composelife/ui/app/info/CellUniverseInfoItemKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/app/info/ComposableSingletons\$CellUniverseInfoItemKt.class",
            ),
            realBytecodeNamespace = "UiApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "CellUniverseInfoItemKt_InfoItem_prog",
                "CellUniverseInfoItemKt_InfoItem_lambda_0_0_0_prog",
                "CellUniverseInfoItemKt_InfoItem_lambda_0_1_0_prog",
                "CellUniverseInfoItemKt_InfoItem_lambda_0_2_1_prog",
                "CellUniverseInfoItemKt_InfoItem_lambda_0_prog",
                "CellUniverseInfoItemKt_InfoItem_lambda_1_prog",
                "ComposableSingletons_CellUniverseInfoItemKt_init_prog",
                "ComposableSingletons_CellUniverseInfoItemKt_getLambda_1574566822_ComposeLife_ui_app_prog",
                "ComposableSingletons_CellUniverseInfoItemKt_lambda_1574566822_lambda_0_prog",
                "ComposableSingletons_CellUniverseInfoItemKt_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.InfoItemUiModel",
                "theorems.InfoItemUiModelTheorems",
                "proofs.KotlinJvmEquiv.InfoItemUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiApp.InfoItemUiModel",
                "UiApp.KotlinJvmVerification",
            ),
        )
    }
}

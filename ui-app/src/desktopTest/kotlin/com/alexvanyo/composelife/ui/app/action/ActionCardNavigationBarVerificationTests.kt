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

package com.alexvanyo.composelife.ui.app.action

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable ActionCardNavigationBar` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking mutual-exclusion selection, icon-fill bijection,
 * click dispatch, and accessibility.
 */
class ActionCardNavigationBarVerificationTests {
    @Test
    fun actionCardNavBar_ui_properties_bytecode_equiv() {
        val eqLines = allProgs.mapIndexed { idx, p ->
            """
                |  have heq$idx : UiApp.RealJvmBytecode.$p =
                |      UiApp.KotlinJvmBytecode.$p := rfl
            """.trimMargin()
        }.joinToString("\n")
        val keepRefs = (1 until allProgs.size).map { "heq$it" }.reduceRight { a, acc -> "And.intro $a ($acc)" }
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_actionCardNavBar_ui_properties",
            leanBody = """
                |theorem real_actionCardNavBar_ui_properties (tab : ActionCardTab) (isElevated : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes (navBarHooks navBarExecBody) 250
                |        UiApp.RealJvmBytecode.ActionCardNavigationBarKt_ActionCardNavigationBar_prog
                |        (initComposeState
                |          [(0, .ext (.user (.actionCardState 0))), (1, .i32 (if isElevated then 1 else 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]
                |          (navBarInitHeap tab)) =
                |        some (.unit, endSt) ∧
                |      UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false)
                |        endSt.heap.rootNodes = 1 ∧
                |      UiNode.allInteractiveNodesAccessible endSt.heap.rootNodes = true ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Speed" "" endSt.heap.rootNodes = (tab == .speed) ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Edit" "" endSt.heap.rootNodes = (tab == .edit) ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Settings" "" endSt.heap.rootNodes = (tab == .settings) := by
                |$eqLines
                |  have _ := $keepRefs
                |  rw [heq0]
                |  exact actionCardNavBar_ui_properties tab isElevated
            """.trimMargin(),
        )
    }

    companion object {
        private val allProgs = listOf(
            "ActionCardNavigationBarKt_ActionCardNavigationBar_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_0_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_1_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_3_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_5_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_1_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_lambda_2_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_1_1_invoke_1_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_3_1_invoke_1_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_prog",
            "ActionCardNavigationBarKt_ActionCardNavigationBar_1_5_1_invoke_1_prog",
            "ComposableSingletons_ActionCardNavigationBarKt_init_prog",
            "ComposableSingletons_ActionCardNavigationBarKt_getLambda_1867934115_ComposeLife_ui_app_prog",
            "ComposableSingletons_ActionCardNavigationBarKt_getLambda_1605994714_ComposeLife_ui_app_prog",
            "ComposableSingletons_ActionCardNavigationBarKt_getLambda__476556645_ComposeLife_ui_app_prog",
            "ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1867934115__lambda_0_prog",
            "ComposableSingletons_ActionCardNavigationBarKt__get_lambda_1605994714__lambda_0_prog",
            "ComposableSingletons_ActionCardNavigationBarKt__get_lambda__476556645__lambda_0_prog",
            "ComposableSingletons_ActionCardNavigationBarKt_clinit_prog",
        )

        private const val ACTION_PKG = "com/alexvanyo/composelife/ui/app/action"

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-app",
            classResourcePath = "$ACTION_PKG/ActionCardNavigationBarKt.class",
            extraClassResourcePaths = listOf(
                "$ACTION_PKG/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$1\$1.class",
                "$ACTION_PKG/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$3\$1.class",
                "$ACTION_PKG/ActionCardNavigationBarKt\$ActionCardNavigationBar\$1\$5\$1.class",
                "$ACTION_PKG/ComposableSingletons\$ActionCardNavigationBarKt.class",
            ),
            realBytecodeNamespace = "UiApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = allProgs,
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.ActionCardNavigationBarUiModel",
                "theorems.ActionCardNavigationBarUiModelTheorems",
                "proofs.KotlinJvmEquiv.ActionCardNavigationBarUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiApp.ActionCardNavigationBarUiModel",
                "UiApp.KotlinJvmVerification",
            ),
        )
    }
}

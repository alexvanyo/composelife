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
 * `.class` bytecode into Lean 4 and checking mutual-exclusion selection, icon-fill bijection, and accessibility.
 */
class ActionCardNavigationBarVerificationTests {
    @Test
    fun actionCardNavBar_ui_properties_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_actionCardNavBar_ui_properties",
            leanBody = """
                |theorem real_actionCardNavBar_ui_properties (tab : ActionCardTab) (isElevated : Bool) :
                |    ∃ endSt,
                |      Jvm.runJvmRes (navBarHooks navBarExecBody) 250
                |        UiApp.RealJvmBytecode.ActionCardNavigationBarKt_ActionCardNavigationBar_prog
                |        (initComposeState
                |          [(0, .ext (.user (.actionCardState tab))), (1, .i32 (if isElevated then 1 else 0)),
                |           (2, .ext (.modifier [])), (3, .ext .composer), (4, .i32 0), (5, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false)
                |        endSt.heap.rootNodes = 1 ∧
                |      UiNode.allInteractiveNodesAccessible endSt.heap.rootNodes = true ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Speed" "" endSt.heap.rootNodes = (tab == .speed) ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Edit" "" endSt.heap.rootNodes = (tab == .edit) ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Settings" "" endSt.heap.rootNodes = (tab == .settings) := by
                |  have heq : UiApp.RealJvmBytecode.ActionCardNavigationBarKt_ActionCardNavigationBar_prog =
                |      UiApp.KotlinJvmBytecode.ActionCardNavigationBarKt_ActionCardNavigationBar_prog := rfl
                |  have heqSing :
                |      UiApp.RealJvmBytecode.ComposableSingletons_ActionCardNavigationBarKt_clinit_prog =
                |      UiApp.KotlinJvmBytecode.ComposableSingletons_ActionCardNavigationBarKt_clinit_prog := rfl
                |  have _ := heqSing
                |  rw [heq]
                |  exact actionCardNavBar_ui_properties tab isElevated
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-app",
            classResourcePath = "com/alexvanyo/composelife/ui/app/action/ActionCardNavigationBarKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/app/action/ComposableSingletons\$ActionCardNavigationBarKt.class",
            ),
            realBytecodeNamespace = "UiApp.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "ActionCardNavigationBarKt_ActionCardNavigationBar_prog",
                "ComposableSingletons_ActionCardNavigationBarKt_clinit_prog",
            ),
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

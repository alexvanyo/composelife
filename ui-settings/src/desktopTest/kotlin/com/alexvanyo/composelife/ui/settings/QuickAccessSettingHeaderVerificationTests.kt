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
 * Standard `@Test` suite verifying `@Composable QuickAccessSettingHeader` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking UI-tree, accessibility, and conditional rendering theorems.
 */
class QuickAccessSettingHeaderVerificationTests {
    @Test
    fun quickAccessSettingHeader_ui_properties_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_quickAccessSettingHeader_ui_properties",
            leanBody = """
                |theorem real_quickAccessSettingHeader_ui_properties (isFavorite hasOpen : Bool) :
                |    let openArg : QahVal := if hasOpen then .ext (.lambda "onOpenInSettings" 0) else .null
                |    ∃ endSt,
                |      Jvm.runJvmRes (qahHooks qahExecMid) 550
                |        UiSettings.RealJvmBytecode.QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog
                |        (initComposeState
                |          [(0, .i32 (if isFavorite then 1 else 0)),
                |           (1, .ext (.lambda "setIsFavorite" 0)),
                |           (2, .ext (.modifier [])),
                |           (3, openArg),
                |           (4, .ext .composer),
                |           (5, .i32 0),
                |           (6, .i32 0)]) =
                |        some (.unit, endSt) ∧
                |      UiNode.allInteractiveNodesAccessible endSt.heap.rootNodes = true ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.OpenInFull" "OpenInSettings" endSt.heap.rootNodes = hasOpen ∧
                |      UiNode.hasIconWithDesc "Icons.Filled.Bookmark" "RemoveSettingFromQuickAccess"
                |        endSt.heap.rootNodes = isFavorite ∧
                |      UiNode.hasIconWithDesc "Icons.Outlined.BookmarkBorder" "AddSettingToQuickAccess"
                |        endSt.heap.rootNodes = !isFavorite := by
                |  have heq : UiSettings.RealJvmBytecode.QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog =
                |      UiSettings.KotlinJvmBytecode.QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog := rfl
                |  have heqSing :
                |      UiSettings.RealJvmBytecode.ComposableSingletons_QuickAccessSettingHeaderKt_clinit_prog =
                |      UiSettings.KotlinJvmBytecode.ComposableSingletons_QuickAccessSettingHeaderKt_clinit_prog := rfl
                |  have _ := heqSing
                |  rw [heq]
                |  exact quickAccessSettingHeader_ui_properties isFavorite hasOpen
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-settings",
            classResourcePath = "com/alexvanyo/composelife/ui/settings/QuickAccessSettingHeaderKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/settings/ComposableSingletons\$QuickAccessSettingHeaderKt.class",
            ),
            realBytecodeNamespace = "UiSettings.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "QuickAccessSettingHeaderKt_QuickAccessSettingHeader_prog",
                "ComposableSingletons_QuickAccessSettingHeaderKt_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.QuickAccessSettingHeaderUiModel",
                "theorems.QuickAccessSettingHeaderUiModelTheorems",
                "proofs.KotlinJvmEquiv.QuickAccessSettingHeaderUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiSettings.QuickAccessSettingHeaderUiModel",
                "UiSettings.KotlinJvmVerification",
            ),
        )
    }
}

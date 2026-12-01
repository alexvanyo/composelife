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

package com.alexvanyo.composelife.ui.cells

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable SelectionHandle` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking 48dp touch-target sizing and active/inactive expansion.
 */
class SelectionHandleVerificationTests {
    @Test
    fun selectionHandle_ui_tree_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_selectionHandle_equiv",
            leanBody = """
                |theorem real_selectionHandle_equiv (isActive useDefaultColor : Bool) (customColor : UInt64) :
                |    let defMask : UInt32 := if useDefaultColor then 4 else 0
                |    let resolvedColor : UInt64 := if useDefaultColor then 0xFF625B71 else customColor
                |    ∃ endSt,
                |      Jvm.runJvmRes selHandleHooks 460
                |        UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_prog
                |        (initComposeState
                |          [(0, .i32 (if isActive then 1 else 0)), (1, .ext (.modifier [])), (2, .i64 customColor),
                |           (4, .ext .composer), (5, .i32 0), (6, .i32 defMask)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.layout "Box" [.sizeDp (Jvm.i32ToFloat32 48).toBits]
                |          [.custom "Surface" [("shape", "CircleShape"), ("color", toString resolvedColor)]
                |            [.sizeDp (Jvm.i32ToFloat32 (if isActive then 24 else 16)).toBits,
                |             .custom "shadowElevation" [toString (Jvm.i32ToFloat32 (if isActive then 4 else 0)).toBits]] []]] := by
                |  have heq : UiCells.RealJvmBytecode.SelectionHandleKt_SelectionHandle_prog =
                |      UiCells.KotlinJvmBytecode.SelectionHandleKt_SelectionHandle_prog := rfl
                |  have heqSing :
                |      UiCells.RealJvmBytecode.ComposableSingletons_SelectionHandleKt_clinit_prog =
                |      UiCells.KotlinJvmBytecode.ComposableSingletons_SelectionHandleKt_clinit_prog := rfl
                |  have _ := heqSing
                |  rw [heq]
                |  have ⟨endSt, hr, hn, _⟩ := selectionHandle_ui_tree_equiv isActive useDefaultColor customColor
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-cells",
            classResourcePath = "com/alexvanyo/composelife/ui/cells/SelectionHandleKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/cells/ComposableSingletons\$SelectionHandleKt.class",
            ),
            realBytecodeNamespace = "UiCells.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "SelectionHandleKt_SelectionHandle_prog",
                "ComposableSingletons_SelectionHandleKt_clinit_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.SelectionHandleUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCells.KotlinJvmVerification",
            ),
        )
    }
}

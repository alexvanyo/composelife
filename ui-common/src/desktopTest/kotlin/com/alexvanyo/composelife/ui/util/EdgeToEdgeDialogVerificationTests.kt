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

package com.alexvanyo.composelife.ui.util

import com.alexvanyo.composelife.lean.JvmBytecodeVerificationSpec
import com.alexvanyo.composelife.lean.verifyTheorem
import kotlin.test.Test

/**
 * Standard `@Test` suite verifying `@Composable PlatformEdgeToEdgeDialog` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking `Dialog` delegation and default `DialogProperties`.
 */
class EdgeToEdgeDialogVerificationTests {
    @Test
    fun edgeToEdgeDialog_delegation_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_edgeToEdgeDialog_equiv",
            leanBody = """
                |theorem real_edgeToEdgeDialog_equiv
                |    (useDefaultProps back outside platWidth : Bool) (changed defMask : UInt32) :
                |    let propsArg : DialogVal :=
                |      if useDefaultProps then .null else .ext (.user (.dialogProps back outside platWidth))
                |    let expectedProps : String :=
                |      if useDefaultProps then defaultDialogPropsTag else formatDialogProps back outside platWidth
                |    (∃ endSt,
                |      Jvm.runJvmRes dialogHooks 180
                |        UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
                |        (initComposeState
                |          [(0, .ext (.lambda "onDismiss" 0)), (1, propsArg),
                |           (2, .ext (.lambda "dialogContent" 0)),
                |           (3, .ext .composer), (4, .i32 0), (5, .i32 (if useDefaultProps then 2 else 0))]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "Dialog"
                |          [("onDismissRequest", "onDismiss"), ("properties", expectedProps),
                |           ("content", "dialogContent")] [] []]) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes dialogHooks 30
                |        UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog
                |        (initComposeState
                |          [(0, .ext (.lambda "onDismiss" 0)), (1, .ext (.user (.dialogProps back outside platWidth))),
                |           (2, .ext (.lambda "dialogContent" 0)), (3, .i32 changed), (4, .i32 defMask),
                |           (5, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1) := by
                |  have heq : UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog =
                |      UiCommon.KotlinJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog := rfl
                |  have heq0 :
                |      UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog =
                |      UiCommon.KotlinJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog :=
                |    rfl
                |  rw [heq, heq0]
                |  have ⟨endSt, hr, hn, _⟩ := edgeToEdgeDialog_delegation_equiv useDefaultProps back outside platWidth
                |  have ⟨sr, hrr, hcr, _⟩ := edgeToEdgeDialog_recompose_equiv back outside platWidth changed defMask
                |  exact ⟨⟨endSt, hr, hn⟩, ⟨sr, hrr, hcr⟩⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt.class",
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog",
                "EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_lambda_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.EdgeToEdgeDialogUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

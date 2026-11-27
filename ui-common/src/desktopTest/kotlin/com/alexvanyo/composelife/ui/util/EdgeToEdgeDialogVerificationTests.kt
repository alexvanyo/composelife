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
                |theorem real_edgeToEdgeDialog_equiv (useDefaultProps : Bool) :
                |    let propsArg : DialogVal := if useDefaultProps then .null else .ext (.user (.dialogProps "custom"))
                |    let defMask : UInt32 := if useDefaultProps then 2 else 0
                |    let expectedProps : String := if useDefaultProps then "default" else "custom"
                |    ∃ endSt,
                |      Jvm.runJvmRes dialogHooks 180
                |        UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog
                |        (initComposeState
                |          [(0, .ext (.lambda "onDismiss" 0)), (1, propsArg),
                |           (2, .ext (.lambda "dialogContent" 0)),
                |           (3, .ext .composer), (4, .i32 0), (5, .i32 defMask)]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "Dialog"
                |          [("onDismissRequest", "onDismiss"), ("properties", expectedProps),
                |           ("content", "dialogContent")] [] []] := by
                |  have heq : UiCommon.RealJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog =
                |      UiCommon.KotlinJvmBytecode.EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog := rfl
                |  rw [heq]
                |  have ⟨endSt, hr, hn, _⟩ := edgeToEdgeDialog_delegation_equiv useDefaultProps
                |  exact ⟨endSt, hr, hn⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/EdgeToEdgeDialog_nonAndroidKt.class",
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf("EdgeToEdgeDialog_nonAndroidKt_PlatformEdgeToEdgeDialog_prog"),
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

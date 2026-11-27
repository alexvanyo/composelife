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
 * Standard `@Test` suite verifying `@Composable Crossfade` by lifting the live compiled
 * `.class` bytecode into Lean 4 and checking `AnimatedContent` delegation and default identity key.
 */
class CrossfadeUiVerificationTests {
    @Test
    fun crossfade_delegation_and_identity_key_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_crossfade_equiv",
            leanBody = """
                |theorem real_crossfade_equiv (useDefaultKey : Bool) (v : CrossfadeVal) :
                |    (∃ endSt,
                |      Jvm.runJvmRes crossfadeHooks 250 UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_prog
                |        (initComposeState
                |          [(0, .ext (.user (.targetState "S"))), (1, .ext (.modifier [])),
                |           (2, if useDefaultKey then .null else .ext (.lambda "customKey" 0)),
                |           (3, .ext (.lambda "content" 0)),
                |           (4, .ext .composer), (5, .i32 0), (6, .i32 (if useDefaultKey then 4 else 0))]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.updateScopeLambda.isSome = true) ∧
                |    Jvm.runJvm crossfadeHooks 10 UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog
                |      (initComposeState [(0, v)]) = some v := by
                |  have heq1 : UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_prog =
                |      UiCommon.KotlinJvmBytecode.CrossfadeKt_Crossfade_prog := rfl
                |  have heq2 : UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog =
                |      UiCommon.KotlinJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog := rfl
                |  rw [heq1, heq2]
                |  have ⟨endSt, hr, _, hu⟩ := crossfade_delegates_to_animatedContent_equiv useDefaultKey
                |  exact ⟨⟨endSt, hr, hu⟩, (crossfade_defaultKey_and_recompose_equiv v).1⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/CrossfadeKt.class",
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "Jvm.JvmInstr",
            requiredProgs = listOf(
                "CrossfadeKt_Crossfade_prog",
                "CrossfadeKt_Crossfade_lambda_0_0_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "proofs.KotlinJvmEquiv.CrossfadeUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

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
                |set_option maxRecDepth 4000
                |
                |theorem real_crossfade_equiv
                |    (label : String) (useDefaultKey : Bool) (v : CrossfadeVal) (changed defMask : UInt32) :
                |    let expectedKey : String :=
                |      if useDefaultKey then
                |        "REF_invokeStatic com/alexvanyo/composelife/ui/util/CrossfadeKt." ++
                |          "Crossfade${'$'}lambda${'$'}0${'$'}0:(Ljava/lang/Object;)Ljava/lang/Object;"
                |      else "customKey"
                |    (∃ endSt,
                |      Jvm.runJvmRes crossfadeHooks 250 UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_prog
                |        (initComposeState
                |          [(0, .ext (.user (.targetState label))), (1, .ext (.modifier [])),
                |           (2, if useDefaultKey then .null else .ext (.lambda "customKey" 0)),
                |           (3, .ext (.lambda "content" 0)),
                |           (4, .ext .composer), (5, .i32 0), (6, .i32 (if useDefaultKey then 4 else 0))]) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.custom "AnimatedContent"
                |          [("target", label), ("animateInternalContentSizeChanges", "false"),
                |           ("contentKey", expectedKey), ("content", "content")] [] []] ∧
                |      endSt.heap.updateScopeLambda.isSome = true) ∧
                |    Jvm.runJvm crossfadeHooks 10 UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog
                |      (initComposeState [(0, v)]) = some v ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes crossfadeHooks 30 UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_1_prog
                |        (initComposeState
                |          [(0, .ext (.user (.targetState label))), (1, .ext (.modifier [])),
                |           (2, .ext (.lambda "customKey" 0)), (3, .ext (.lambda "content" 0)),
                |           (4, .i32 changed), (5, .i32 defMask), (6, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1) := by
                |  have heq1 : UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_prog =
                |      UiCommon.KotlinJvmBytecode.CrossfadeKt_Crossfade_prog := rfl
                |  have heq2 : UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog =
                |      UiCommon.KotlinJvmBytecode.CrossfadeKt_Crossfade_lambda_0_0_prog := rfl
                |  have heq3 : UiCommon.RealJvmBytecode.CrossfadeKt_Crossfade_lambda_1_prog =
                |      UiCommon.KotlinJvmBytecode.CrossfadeKt_Crossfade_lambda_1_prog := rfl
                |  rw [heq1, heq2, heq3]
                |  have ⟨hid, ⟨sr, hrr, hcr, _⟩⟩ := crossfade_defaultKey_and_recompose_equiv v label changed defMask
                |  exact ⟨crossfade_delegates_to_animatedContent_equiv label useDefaultKey, hid, ⟨sr, hrr, hcr⟩⟩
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
                "CrossfadeKt_Crossfade_lambda_1_prog",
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

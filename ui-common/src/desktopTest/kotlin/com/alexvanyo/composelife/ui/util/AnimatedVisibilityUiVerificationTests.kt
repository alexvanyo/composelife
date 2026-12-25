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
 * Standard `@Test` suite verifying `@Composable AnimatedVisibility` (top-level and `ColumnScope` overloads)
 * by lifting the live compiled `.class` bytecode into Lean 4 and checking UI-tree & skipping theorems.
 */
class AnimatedVisibilityUiVerificationTests {
    @Test
    fun animatedVisibility_ui_tree_and_skipping_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_animatedVisibility_ui_bytecode_equiv",
            leanBody = """
                |theorem real_animatedVisibility_ui_bytecode_equiv
                |    (vis : Bool) (contentNodes : List UiNode) (changed defMask : UInt32) :
                |    (∃ endSt,
                |      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 250
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_prog
                |        (initComposeState
                |          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
                |           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
                |           (4, .ext (.lambda "contentSlot" 0 2)), (5, .ext .composer), (6, .i32 0), (7, .i32 0)]
                |          avEndToEndInitHeap) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.animatedVisibility vis [] (animatedVisibilityInnerUi vis contentNodes)] ∧
                |      endSt.heap.updateScopeLambda.isSome = true) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes (avOuterHooks (avExecInnerLambda contentNodes)) 260
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_1_prog
                |        (initComposeState
                |          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
                |           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
                |           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0 2)),
                |           (6, .ext .composer), (7, .i32 0), (8, .i32 0)]
                |          avEndToEndInitHeap) =
                |        some (.unit, endSt) ∧
                |      endSt.heap.rootNodes =
                |        [.animatedVisibility vis [] (columnAnimatedVisibilityInnerUi vis contentNodes)] ∧
                |      endSt.heap.updateScopeLambda.isSome = true) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes avLeafHooks 100
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog
                |        (initComposeState
                |          [(0, .ext (.lambda "contentSlot" 0 2)), (1, .i32 (if vis then 1 else 0)),
                |           (2, .ext .composer), (3, .i32 0)]
                |          (avLambdaInitHeap contentNodes)) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.rootNodes = animatedVisibilityInnerUi vis contentNodes) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes avLeafHooks 100
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog
                |        (initComposeState
                |          [(0, .ext (.lambda "contentSlot" 0 2)), (1, .i32 (if vis then 1 else 0)),
                |           (2, .ext .composer), (3, .i32 0)]
                |          (avLambdaInitHeap contentNodes)) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.rootNodes = columnAnimatedVisibilityInnerUi vis contentNodes) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes avLeafHooks 30
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog
                |        (initComposeState
                |          [(0, .ext (.user (.targetState vis))), (1, .ext (.modifier [])),
                |           (2, .ext (.alignment "TopStart")), (3, .ext .animationSpec),
                |           (4, .ext (.lambda "contentSlot" 0 2)), (5, .i32 changed), (6, .i32 defMask),
                |           (7, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1) ∧
                |    (∃ endSt,
                |      Jvm.runJvmRes avLeafHooks 30
                |        UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog
                |        (initComposeState
                |          [(0, .ext .columnScope), (1, .ext (.user (.targetState vis))),
                |           (2, .ext (.modifier [])), (3, .ext (.alignment "TopStart")),
                |           (4, .ext .animationSpec), (5, .ext (.lambda "contentSlot" 0 2)),
                |           (6, .i32 changed), (7, .i32 defMask), (8, .ext .composer)]) =
                |        some (.ext .unitObj, endSt) ∧
                |      endSt.heap.recomposeCalls = 1) := by
                |  have heq1 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_prog := rfl
                |  have heq2 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_1_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_1_prog := rfl
                |  have heq3 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog := rfl
                |  have heq4 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog := rfl
                |  have heq5 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog := rfl
                |  have heq6 : UiCommon.RealJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog =
                |      UiCommon.KotlinJvmBytecode.AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog := rfl
                |  rw [heq1, heq2, heq3, heq4, heq5, heq6]
                |  have ⟨⟨s1, hr1, hc1, _⟩, ⟨s3, hr3, hc3, _⟩⟩ :=
                |    animatedVisibility_updateScope_lambdas_equiv vis changed defMask
                |  exact ⟨animatedVisibility_endToEnd_ui_equiv vis contentNodes,
                |    columnAnimatedVisibility_endToEnd_ui_equiv vis contentNodes,
                |    animatedVisibility_lambda0_ui_equiv vis contentNodes,
                |    columnAnimatedVisibility_lambda2_ui_equiv vis contentNodes,
                |    ⟨s1, hr1, hc1⟩, ⟨s3, hr3, hc3⟩⟩
            """.trimMargin(),
        )
    }

    companion object {
        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/AnimatedVisibilityKt.class",
            realBytecodeNamespace = "UiCommon.RealJvmBytecode",
            instrType = "UiCommon.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "AnimatedVisibilityKt_AnimatedVisibility_prog",
                "AnimatedVisibilityKt_AnimatedVisibility_1_prog",
                "AnimatedVisibilityKt_AnimatedVisibility_lambda_0_prog",
                "AnimatedVisibilityKt_AnimatedVisibility_lambda_1_prog",
                "AnimatedVisibilityKt_AnimatedVisibility_lambda_2_prog",
                "AnimatedVisibilityKt_AnimatedVisibility_lambda_3_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "ComposeJvmSemantics",
                "KotlinJvmBytecode",
                "models.AnimatedVisibilityUiModel",
                "theorems.AnimatedVisibilityUiModelTheorems",
                "proofs.KotlinJvmEquiv.AnimatedVisibilityUi",
            ),
            defaultOpens = listOf(
                "ComposeJvm",
                "UiCommon.AnimatedVisibilityUiModel",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

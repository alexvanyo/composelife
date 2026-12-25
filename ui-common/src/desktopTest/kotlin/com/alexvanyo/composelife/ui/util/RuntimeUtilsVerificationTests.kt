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
 * Standard `@Test` suite verifying `PredictiveBackHandlerKt`, `CompletablePredictiveBackState$Running`,
 * `CompletablePredictiveBackStateInfo`, `AnimatedWindowInsetsPaddingKt`, `SealedEnumLayoutKt`, and
 * `AnimatedContentKt` helper classes by lifting the live compiled `.class` bytecode into Lean 4.
 */
class RuntimeUtilsVerificationTests {
    @Test
    fun runtime_utils_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_runtimeUtils_bytecode_equiv",
            leanBody = """
                |set_option maxRecDepth 8000
                |
                |theorem real_runtimeUtils_bytecode_equiv
                |    (enumVals : List String) (ms : List (String × String)) (constraints : UInt64)
                |    (ts : TargetState String Unit) (a b : String)
                |    (curAnim : Option AnimatableIntState) (isPlaced isRtl : Bool) (label : String)
                |    (tw cw : WindowInsetsValues) (holderId : String) (ev : NavigationEventSnapshot)
                |    (enabled isCompleted : Bool) (hp : RuntimeHeap)
                |    (hlenM : ms.length < 2 ^ 32) (hlenE : enumVals.length < 2 ^ 32)
                |    (hValid : checkSealedEnumBijection enumVals.length ms = true)
                |    (hExec : hp.composerShouldExecute = true) (hChanged : hp.composerChanged = true) :
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog ∧
                |  $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog =
                |    $K.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_0_0_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_0_0_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_3_0_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_3_0_prog ∧
                |  $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_1_0_prog =
                |    $K.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_1_0_prog ∧
                |  $R.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog =
                |    $K.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog ∧
                |  $R.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog =
                |    $K.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog ∧
                |  $R.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog =
                |    $K.PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_isCompleted_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_isCompleted_prog ∧
                |  $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog =
                |    $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog ∧
                |  $R.CompletablePredictiveBackState_Running_init_prog =
                |    $K.CompletablePredictiveBackState_Running_init_prog ∧
                |  $R.CompletablePredictiveBackState_Running_getTouchX_prog =
                |    $K.CompletablePredictiveBackState_Running_getTouchX_prog ∧
                |  $R.CompletablePredictiveBackState_Running_getTouchY_prog =
                |    $K.CompletablePredictiveBackState_Running_getTouchY_prog ∧
                |  $R.CompletablePredictiveBackState_Running_getProgress_prog =
                |    $K.CompletablePredictiveBackState_Running_getProgress_prog ∧
                |  $R.CompletablePredictiveBackState_Running_getBackEventEdge_prog =
                |    $K.CompletablePredictiveBackState_Running_getBackEventEdge_prog ∧
                |  $R.CompletablePredictiveBackState_Running_component1_prog =
                |    $K.CompletablePredictiveBackState_Running_component1_prog ∧
                |  $R.CompletablePredictiveBackState_Running_component2_prog =
                |    $K.CompletablePredictiveBackState_Running_component2_prog ∧
                |  $R.CompletablePredictiveBackState_Running_component3_prog =
                |    $K.CompletablePredictiveBackState_Running_component3_prog ∧
                |  $R.CompletablePredictiveBackState_Running_component4_prog =
                |    $K.CompletablePredictiveBackState_Running_component4_prog ∧
                |  $R.CompletablePredictiveBackState_Running_copy_prog =
                |    $K.CompletablePredictiveBackState_Running_copy_prog ∧
                |  $R.CompletablePredictiveBackState_Running_copy_default_prog =
                |    $K.CompletablePredictiveBackState_Running_copy_default_prog ∧
                |  $R.CompletablePredictiveBackState_Running_toString_prog =
                |    $K.CompletablePredictiveBackState_Running_toString_prog ∧
                |  $R.CompletablePredictiveBackState_Running_hashCode_prog =
                |    $K.CompletablePredictiveBackState_Running_hashCode_prog ∧
                |  $R.CompletablePredictiveBackState_Running_equals_prog =
                |    $K.CompletablePredictiveBackState_Running_equals_prog ∧
                |  $R.CompletablePredictiveBackState_Running_clinit_prog =
                |    $K.CompletablePredictiveBackState_Running_clinit_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_init_prog =
                |    $K.CompletablePredictiveBackStateInfo_init_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_getId_prog =
                |    $K.CompletablePredictiveBackStateInfo_getId_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_component1_prog =
                |    $K.CompletablePredictiveBackStateInfo_component1_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_copy_prog =
                |    $K.CompletablePredictiveBackStateInfo_copy_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_copy_default_prog =
                |    $K.CompletablePredictiveBackStateInfo_copy_default_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_toString_prog =
                |    $K.CompletablePredictiveBackStateInfo_toString_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_hashCode_prog =
                |    $K.CompletablePredictiveBackStateInfo_hashCode_prog ∧
                |  $R.CompletablePredictiveBackStateInfo_equals_prog =
                |    $K.CompletablePredictiveBackStateInfo_equals_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_9_0_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_9_0_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_10_0_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_10_0_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog ∧
                |  $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_prog =
                |    $K.SealedEnumLayoutKt_Layout_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_1_1_init_prog =
                |    $K.SealedEnumLayoutKt_Layout_1_1_init_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_1_1_minIntrinsicWidth_prog =
                |    $K.SealedEnumLayoutKt_Layout_1_1_minIntrinsicWidth_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_1_1_minIntrinsicHeight_prog =
                |    $K.SealedEnumLayoutKt_Layout_1_1_minIntrinsicHeight_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_1_1_maxIntrinsicWidth_prog =
                |    $K.SealedEnumLayoutKt_Layout_1_1_maxIntrinsicWidth_prog ∧
                |  $R.SealedEnumLayoutKt_Layout_1_1_maxIntrinsicHeight_prog =
                |    $K.SealedEnumLayoutKt_Layout_1_1_maxIntrinsicHeight_prog ∧
                |  $R.AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_init_prog =
                |    $K.AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_init_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_ConstraintsCache_init_prog =
                |    $K.AnimatedContentKt_AnimatedContent_ConstraintsCache_init_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_ConstraintsCache_getCache_prog =
                |    $K.AnimatedContentKt_AnimatedContent_ConstraintsCache_getCache_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_getValue_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_getValue_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_component1_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_component1_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_default_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_default_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_toString_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_toString_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_hashCode_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_hashCode_prog ∧
                |  $R.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog =
                |    $K.AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog ∧
                |  (∃ endSt,
                |    Jvm.runJvmRes seacHooks1 (21 * ms.length + 80)
                |      $R.SealedEnumLayoutKt_Layout_1_1_measure_prog
                |      (initRuntimeJvmState
                |        [(0, .heapRef 0), (1, .ext .measureScope),
                |         (2, .ext (.measurableList ms)), (3, .i64 constraints)]
                |        hp
                |        { objects := #[.instance
                |            ("com/alexvanyo/composelife/ui/util/" ++
                |              "SealedEnumLayoutKt${'$'}Layout${'$'}1${'$'}1")
                |            [("${'$'}layoutIdTypes", .ext (.sealedEnum enumVals)),
                |             ("${'$'}measurePolicy", .ext .sealedEnumMeasurePolicy)]] }) =
                |      some (.ext (.measureResult enumVals.length constraints), endSt)) ∧
                |  Jvm.runJvm seacHooks1 120
                |    $R.AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog
                |    (initRuntimeJvmState [(0, .heapRef 1), (1, .str a), (2, .str b)] hp
                |      { objects := #[
                |          match ts with
                |          | .single c => .instance
                |              "com/alexvanyo/composelife/ui/util/TargetState${'$'}Single"
                |              [("current", .str c)]
                |          | .inProgress c p _ _ => .instance
                |              "com/alexvanyo/composelife/ui/util/TargetState${'$'}InProgress"
                |              [("current", .str c), ("provisional", .str p)],
                |          .instance
                |            ("com/alexvanyo/composelife/ui/util/" ++
                |              "AnimatedContentKt${'$'}defaultTargetRenderingComparator" ++
                |              "${'$'}${'$'}inlined${'$'}compareBy${'$'}1")
                |            [("${'$'}targetState${'$'}inlined", .heapRef 0)]
                |        ] }) =
                |    some (.i32 (defaultTargetRenderingCompare ts a b).toUInt32) ∧
                |  Jvm.runJvm awiHooks2 35
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog
                |    (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))]
                |      hp (mkAnimatedInsetsHeap label isPlaced tw cw curAnim)) =
                |    some (.i32 (animatedInsetsGetLeft hp.excludeInsets tw cw curAnim isPlaced label).returnedValue) ∧
                |  Jvm.runJvm awiHooks2 35
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog
                |    (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)]
                |      hp (mkAnimatedInsetsHeap label isPlaced tw cw curAnim)) =
                |    some (.i32 (animatedInsetsGetTop hp.excludeInsets tw cw curAnim isPlaced label).returnedValue) ∧
                |  Jvm.runJvm awiHooks2 35
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog
                |    (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density), (2, .ext (.layoutDir isRtl))]
                |      hp (mkAnimatedInsetsHeap label isPlaced tw cw curAnim)) =
                |    some (.i32 (animatedInsetsGetRight hp.excludeInsets tw cw curAnim isPlaced label).returnedValue) ∧
                |  Jvm.runJvm awiHooks2 35
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog
                |    (initRuntimeJvmState [(0, .heapRef 0), (1, .ext .density)]
                |      hp (mkAnimatedInsetsHeap label isPlaced tw cw curAnim)) =
                |    some (.i32 (animatedInsetsGetBottom hp.excludeInsets tw cw curAnim isPlaced label).returnedValue) ∧
                |  (∃ holderAddr runAddr endSt,
                |    Jvm.runJvmRes pbHooks2 350
                |      $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog
                |      (initRuntimeJvmState [(0, .ext .composer), (1, .i32 0)]
                |        { randomUuid := holderId, hasDispatcherOwner := true,
                |          historyMerged := [some holderId], historyCurrentIndex := 0,
                |          transitionState := .inProgress ev } {}) =
                |      some (.heapRef holderAddr, endSt) ∧
                |    Jvm.runJvm pbHooks2 20
                |      $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog
                |      (initRuntimeJvmState [(0, .heapRef holderAddr)] endSt.heap endSt.jvmHeap) =
                |      some (.heapRef runAddr) ∧
                |    rGetField? endSt.jvmHeap runAddr "touchX" = some (.f32 ev.touchX) ∧
                |    rGetField? endSt.jvmHeap runAddr "touchY" = some (.f32 ev.touchY) ∧
                |    rGetField? endSt.jvmHeap runAddr "progress" = some (.f32 ev.progress) ∧
                |    rGetField? endSt.jvmHeap runAddr "backEventEdge" =
                |      some (.ext (.backEventEdge (edgeOfSwipeEdge ev.swipeEdge))) ∧
                |    resolvePreCompletedState holderId (some holderId) (.inProgress ev) =
                |      .running ev.touchX ev.touchY ev.progress (edgeOfSwipeEdge ev.swipeEdge)) ∧
                |  ((∃ endSt,
                |    Jvm.runJvmRes pbHooks2 260
                |      $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog
                |      (initRuntimeJvmState
                |        [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
                |         (3, .ext .composer), (4, .i32 0)]
                |        hp (mkHolderHeap holderId isCompleted (.ext .backStateNotRunning))) =
                |      some (.unit, endSt) ∧
                |    endSt.heap.navBackHandlerCalls =
                |      hp.navBackHandlerCalls ++
                |        [(holderId, isHandlerBackEnabled enabled (holderValue isCompleted .notRunning))]) ∧
                |  (∃ endSt,
                |    Jvm.runJvmRes pbHooks3 30
                |      $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog
                |      (initRuntimeJvmState
                |        [(0, .heapRef 2), (1, .bool enabled), (2, .ext (.callback "onBack")),
                |         (3, .i32 0), (4, .ext .composer), (5, .i32 0)]
                |        hp (mkHolderHeap holderId isCompleted (.ext .backStateNotRunning))) =
                |      some (.ext .unitObj, endSt) ∧
                |    endSt.heap.navBackHandlerCalls =
                |      hp.navBackHandlerCalls ++
                |        [(holderId, isHandlerBackEnabled enabled (holderValue isCompleted .notRunning))])) := by
                |  have heq1 : $R.SealedEnumLayoutKt_Layout_1_1_measure_prog =
                |      $K.SealedEnumLayoutKt_Layout_1_1_measure_prog := rfl
                |  have heq2 :
                |      $R.AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog =
                |      $K.AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog := rfl
                |  have heq3 :
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog :=
                |    rfl
                |  have heq4 :
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog :=
                |    rfl
                |  have heq5 :
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog :=
                |    rfl
                |  have heq6 :
                |    $R.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog =
                |    $K.AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog :=
                |    rfl
                |  have heq7 :
                |      $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog =
                |      $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog := rfl
                |  have heq8 :
                |      $R.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog =
                |      $K.PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog := rfl
                |  have heq9 :
                |      $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog =
                |      $K.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog := rfl
                |  have heq10 :
                |      $R.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog =
                |      $K.PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog := rfl
                |  rw [heq1, heq2, heq3, heq4, heq5, heq6, heq7, heq8, heq9, heq10]
                |  have hSides := animatedInsets_four_sides_equiv curAnim isPlaced isRtl label tw cw hp
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl,
                |    sealedEnumLayout_measure_valid_equiv enumVals ms constraints hp hlenM hlenE hValid,
                |    defaultTargetRenderingComparator_compare_equiv ts a b hp,
                |    hSides.1, hSides.2.1, hSides.2.2.1, hSides.2.2.2,
                |    rememberHolder_matched_inProgress_equiv holderId ev,
                |    predictiveBackStateHandler_and_recompose_equiv holderId enabled isCompleted hp hExec hChanged⟩
            """.trimMargin(),
        )
    }

    companion object {
        private const val R = "UiCommon.RealJvmBytecode"
        private const val K = "UiCommon.KotlinJvmBytecode"

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/PredictiveBackHandlerKt.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/util/" +
                    "PredictiveBackHandlerKt\$rememberCompletablePredictiveBackStateHolder\$1\$1.class",
                "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackState\$Running.class",
                "com/alexvanyo/composelife/ui/util/CompletablePredictiveBackStateInfo.class",
                "com/alexvanyo/composelife/ui/util/AnimatedWindowInsetsPaddingKt.class",
                "com/alexvanyo/composelife/ui/util/" +
                    "AnimatedWindowInsetsPaddingKt\$animatedWindowInsetsPadding\$1\$animatedInsets\$1\$1.class",
                "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt.class",
                "com/alexvanyo/composelife/ui/util/SealedEnumLayoutKt\$Layout\$1\$1.class",
                "com/alexvanyo/composelife/ui/util/" +
                    "AnimatedContentKt\$defaultTargetRenderingComparator\$\$inlined\$compareBy\$1.class",
                "com/alexvanyo/composelife/ui/util/" +
                    "AnimatedContentKt\$AnimatedContent\$ConstraintsCache.class",
                "com/alexvanyo/composelife/ui/util/" +
                    "AnimatedContentKt\$AnimatedContent\$TargetStateLayoutId.class",
            ),
            realBytecodeNamespace = R,
            instrType = "UiCommon.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_prog",
                "PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_1_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_2_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_4_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_5_prog",
                "PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_0_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_0_0_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_lambda_3_0_prog",
                "PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_1_0_prog",
                "PredictiveBackHandlerKt_CompletablePredictiveBackStateHandler_lambda_2_prog",
                "PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_4_prog",
                "PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_5_prog",
                "PredictiveBackHandlerKt_access_rememberCompletablePredictiveBackStateHolder_lambda_2_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_init_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getId_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_isCompleted_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_setCompleted_prog",
                "PredictiveBackHandlerKt_rememberCompletablePredictiveBackStateHolder_1_1_getValue_prog",
                "CompletablePredictiveBackState_Running_init_prog",
                "CompletablePredictiveBackState_Running_getTouchX_prog",
                "CompletablePredictiveBackState_Running_getTouchY_prog",
                "CompletablePredictiveBackState_Running_getProgress_prog",
                "CompletablePredictiveBackState_Running_getBackEventEdge_prog",
                "CompletablePredictiveBackState_Running_component1_prog",
                "CompletablePredictiveBackState_Running_component2_prog",
                "CompletablePredictiveBackState_Running_component3_prog",
                "CompletablePredictiveBackState_Running_component4_prog",
                "CompletablePredictiveBackState_Running_copy_prog",
                "CompletablePredictiveBackState_Running_copy_default_prog",
                "CompletablePredictiveBackState_Running_toString_prog",
                "CompletablePredictiveBackState_Running_hashCode_prog",
                "CompletablePredictiveBackState_Running_equals_prog",
                "CompletablePredictiveBackState_Running_clinit_prog",
                "CompletablePredictiveBackStateInfo_init_prog",
                "CompletablePredictiveBackStateInfo_getId_prog",
                "CompletablePredictiveBackStateInfo_component1_prog",
                "CompletablePredictiveBackStateInfo_copy_prog",
                "CompletablePredictiveBackStateInfo_copy_default_prog",
                "CompletablePredictiveBackStateInfo_toString_prog",
                "CompletablePredictiveBackStateInfo_hashCode_prog",
                "CompletablePredictiveBackStateInfo_equals_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_default_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_5_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_6_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_9_0_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_10_0_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_lambda_0_prog",
                "AnimatedWindowInsetsPaddingKt_access_animatedWindowInsetsPadding_lambda_0_5_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_init_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_animateTo_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getBottom_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getLeft_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getRight_prog",
                "AnimatedWindowInsetsPaddingKt_animatedWindowInsetsPadding_1_animatedInsets_1_1_getTop_prog",
                "SealedEnumLayoutKt_Layout_prog",
                "SealedEnumLayoutKt_Layout_1_1_init_prog",
                "SealedEnumLayoutKt_Layout_1_1_measure_prog",
                "SealedEnumLayoutKt_Layout_1_1_minIntrinsicWidth_prog",
                "SealedEnumLayoutKt_Layout_1_1_minIntrinsicHeight_prog",
                "SealedEnumLayoutKt_Layout_1_1_maxIntrinsicWidth_prog",
                "SealedEnumLayoutKt_Layout_1_1_maxIntrinsicHeight_prog",
                "AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_init_prog",
                "AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog",
                "AnimatedContentKt_AnimatedContent_ConstraintsCache_init_prog",
                "AnimatedContentKt_AnimatedContent_ConstraintsCache_getCache_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_init_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_getValue_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_component1_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_copy_default_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_toString_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_hashCode_prog",
                "AnimatedContentKt_AnimatedContent_TargetStateLayoutId_equals_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "RuntimeUtilsJvmSemantics",
                "KotlinJvmBytecode",
                "models.RuntimeUtilsModel",
                "theorems.RuntimeUtilsModelTheorems",
                "proofs.KotlinJvmEquiv.SealedEnumAndAnimContent",
                "proofs.KotlinJvmEquiv.AnimatedWindowInsetsComposed",
                "proofs.KotlinJvmEquiv.AnimatedWindowInsets",
                "proofs.KotlinJvmEquiv.PredictiveBackTypes",
                "proofs.KotlinJvmEquiv.PredictiveBackRemember",
                "proofs.KotlinJvmEquiv.PredictiveBackHandler",
            ),
            defaultOpens = listOf(
                "UiCommon.Model",
                "UiCommon.RuntimeUtilsJvmSemantics",
                "UiCommon.RuntimeUtilsModel",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

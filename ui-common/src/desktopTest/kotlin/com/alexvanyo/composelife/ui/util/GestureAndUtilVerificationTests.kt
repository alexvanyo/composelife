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
 * Standard `@Test` suite verifying `TouchSlopDetector`, `CustomDragGestureDetectorKt`,
 * `CustomTransformGestureDetectorKt`, `TrimWhitespace`, `TrimWhitespaceKt`,
 * `CompositionLocalSharedTransitionScopeKt`, and `LayoutDirectionAwareScopeKt` by lifting
 * the live compiled `.class` bytecode into Lean 4.
 */
class GestureAndUtilVerificationTests {
    @Test
    fun gesture_and_util_bytecode_equiv() {
        spec.verifyTheorem(
            ownerClass = javaClass,
            theoremName = "real_gestureAndUtil_bytecode_equiv",
            leanBody = """
                |set_option maxRecDepth 8000
                |
                |theorem real_gestureAndUtil_bytecode_equiv
                |    (isRtl : Bool) (tag : String) (changes : List PointerChange)
                |    (excluded : List UInt32) (useCurrent : Bool) (pid : UInt64)
                |    (hp : GestureHeap) (hlen : changes.length < 2 ^ 31) :
                |    $R.TouchSlopDetector_init_prog =
                |      $K.TouchSlopDetector_init_prog ∧
                |    $R.TouchSlopDetector_init_1_prog =
                |      $K.TouchSlopDetector_init_1_prog ∧
                |    $R.TouchSlopDetector_getOrientation_prog =
                |      $K.TouchSlopDetector_getOrientation_prog ∧
                |    $R.TouchSlopDetector_mainAxis_prog =
                |      $K.TouchSlopDetector_mainAxis_prog ∧
                |    $R.TouchSlopDetector_crossAxis_prog =
                |      $K.TouchSlopDetector_crossAxis_prog ∧
                |    $R.TouchSlopDetector_addPointerInputChange_prog =
                |      $K.TouchSlopDetector_addPointerInputChange_prog ∧
                |    $R.TouchSlopDetector_reset_prog =
                |      $K.TouchSlopDetector_reset_prog ∧
                |    $R.TouchSlopDetector_calculatePostSlopOffset_prog =
                |      $K.TouchSlopDetector_calculatePostSlopOffset_prog ∧
                |    $R.TouchSlopDetector_init_2_prog =
                |      $K.TouchSlopDetector_init_2_prog ∧
                |    $R.TouchSlopDetector_clinit_prog =
                |      $K.TouchSlopDetector_clinit_prog ∧
                |    $R.CustomDragGestureDetectorKt_detectDragGestures_prog =
                |      $K.CustomDragGestureDetectorKt_detectDragGestures_prog ∧
                |    $R.CustomDragGestureDetectorKt_detectDragGestures_default_prog =
                |      $K.CustomDragGestureDetectorKt_detectDragGestures_default_prog ∧
                |    $R.CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog =
                |      $K.CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog ∧
                |    $R.CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_pn7EDYM__forInline_prog =
                |      $K.CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_pn7EDYM__forInline_prog ∧
                |    $R.CustomDragGestureDetectorKt_pointerSlop_prog =
                |      $K.CustomDragGestureDetectorKt_pointerSlop_prog ∧
                |    $R.CustomDragGestureDetectorKt_detectDragGestures_lambda_0_prog =
                |      $K.CustomDragGestureDetectorKt_detectDragGestures_lambda_0_prog ∧
                |    $R.CustomDragGestureDetectorKt_detectDragGestures_lambda_1_prog =
                |      $K.CustomDragGestureDetectorKt_detectDragGestures_lambda_1_prog ∧
                |    $R.CustomDragGestureDetectorKt_detectDragGestures_lambda_2_prog =
                |      $K.CustomDragGestureDetectorKt_detectDragGestures_lambda_2_prog ∧
                |    $R.CustomDragGestureDetectorKt_access_pointerSlop_prog =
                |      $K.CustomDragGestureDetectorKt_access_pointerSlop_prog ∧
                |    $R.CustomDragGestureDetectorKt_clinit_prog =
                |      $K.CustomDragGestureDetectorKt_clinit_prog ∧
                |    $R.CustomTransformGestureDetectorKt_detectTransformGestures_prog =
                |      $K.CustomTransformGestureDetectorKt_detectTransformGestures_prog ∧
                |    $R.CustomTransformGestureDetectorKt_detectTransformGestures_default_prog =
                |      $K.CustomTransformGestureDetectorKt_detectTransformGestures_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateRotation_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateRotation_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateRotation_default_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateRotation_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_angle_prog =
                |      $K.CustomTransformGestureDetectorKt_angle_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateZoom_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateZoom_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateZoom_default_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateZoom_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculatePan_prog =
                |      $K.CustomTransformGestureDetectorKt_calculatePan_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculatePan_default_prog =
                |      $K.CustomTransformGestureDetectorKt_calculatePan_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateCentroidSize_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateCentroidSize_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_calculateCentroid_default_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateCentroid_default_prog ∧
                |    $R.CustomTransformGestureDetectorKt_detectTransformGestures_lambda_0_prog =
                |      $K.CustomTransformGestureDetectorKt_detectTransformGestures_lambda_0_prog ∧
                |    $R.CustomTransformGestureDetectorKt_detectTransformGestures_lambda_1_prog =
                |      $K.CustomTransformGestureDetectorKt_detectTransformGestures_lambda_1_prog ∧
                |    $R.TrimWhitespace_init_prog =
                |      $K.TrimWhitespace_init_prog ∧
                |    $R.TrimWhitespace_transformInput_prog =
                |      $K.TrimWhitespace_transformInput_prog ∧
                |    $R.TrimWhitespace_applySemantics_prog =
                |      $K.TrimWhitespace_applySemantics_prog ∧
                |    $R.TrimWhitespace_getKeyboardOptions_prog =
                |      $K.TrimWhitespace_getKeyboardOptions_prog ∧
                |    $R.TrimWhitespace_clinit_prog =
                |      $K.TrimWhitespace_clinit_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_annotations_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_annotations_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_annotations_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_annotations_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_trySharedElement_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_trySharedElement_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_trySharedBounds_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_trySharedBounds_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_trySharedElementWithCallerManagedVisibility_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_trySharedElementWithCallerManagedVisibility_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_annotations_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_annotations_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getParentClip_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getParentClip_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_getParentClip_annotations_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_getParentClip_annotations_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_LocalSharedTransitionScope_lambda_0_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_LocalSharedTransitionScope_lambda_0_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_LocalAnimatedVisibilityScope_lambda_0_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_LocalAnimatedVisibilityScope_lambda_0_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_DefaultBoundsTransform_lambda_0_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_DefaultBoundsTransform_lambda_0_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_clinit_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_clinit_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_ParentClip_1_init_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_ParentClip_1_init_prog ∧
                |    $R.CompositionLocalSharedTransitionScopeKt_ParentClip_1_getClipPath_prog =
                |      $K.CompositionLocalSharedTransitionScopeKt_ParentClip_1_getClipPath_prog ∧
                |    $R.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_prog =
                |      $K.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_prog ∧
                |    $R.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_init_prog =
                |      $K.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_init_prog ∧
                |    Jvm.runJvm gestureBaseHooks (28 * changes.length + 40)
                |      $R.CustomDragGestureDetectorKt_isPointerUp_prog
                |      (initGestureJvmState [(0, .ext (.pointerEvent changes)), (1, .i64 pid)] hp {}) =
                |      some (.i32 (if isPointerUp changes pid then 1 else 0)) ∧
                |    Jvm.runJvm gestureBaseHooks (65 * changes.length + 80)
                |      $R.CustomTransformGestureDetectorKt_calculateCentroid_prog
                |      (initGestureJvmState
                |        [(0, .ext (.pointerEvent changes)), (1, .ext (.pointerTypeSet excluded)),
                |         (2, .bool useCurrent)] hp {}) =
                |      some (.i64 (calculateCentroid hp.ops excluded useCurrent changes)) ∧
                |    Jvm.runJvm sharedUtilHooks 15
                |      $R.TrimWhitespaceKt_trimWhitespace_prog
                |      (initGestureJvmState [(0, .ext (.inputTransform tag))] hp
                |        { objects := #[.instance "com/alexvanyo/composelife/ui/util/TrimWhitespace" []],
                |          statics := [("com/alexvanyo/composelife/ui/util/TrimWhitespace",
                |            "INSTANCE", .heapRef 0)] }) =
                |      some (.ext (.composedInputTransform (.inputTransform tag)
                |        (.inputTransform "com/alexvanyo/composelife/ui/util/TrimWhitespace"))) ∧
                |    Jvm.runJvm sharedUtilHooks 10
                |      $R.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog
                |      (initGestureJvmState [(0, .heapRef 0)] hp
                |        { objects := #[.instance
                |            ("com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt" ++
                |              "${'$'}asLayoutDirectionAwareScope${'$'}1")
                |            [("${'$'}this_asLayoutDirectionAwareScope", .ext (.measureScope isRtl))]] }) =
                |      some (.ext (.layoutDir (asLayoutDirectionAwareScopeModel isRtl).layoutDirection)) := by
                |  have heq1 : $R.CustomDragGestureDetectorKt_isPointerUp_prog =
                |      $K.CustomDragGestureDetectorKt_isPointerUp_prog := rfl
                |  have heq2 : $R.CustomTransformGestureDetectorKt_calculateCentroid_prog =
                |      $K.CustomTransformGestureDetectorKt_calculateCentroid_prog := rfl
                |  have heq3 : $R.TrimWhitespaceKt_trimWhitespace_prog =
                |      $K.TrimWhitespaceKt_trimWhitespace_prog := rfl
                |  have heq4 :
                |      $R.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog =
                |      $K.LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog := rfl
                |  rw [heq1, heq2, heq3, heq4]
                |  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                |    customDrag_isPointerUp_equiv changes pid hp hlen,
                |    customTransform_calculateCentroid_equiv changes excluded useCurrent hp hlen,
                |    trimWhitespaceKt_trimWhitespace_equiv tag hp,
                |    layoutDirScope_inner_getLayoutDirection_equiv isRtl hp⟩
            """.trimMargin(),
        )
    }

    companion object {
        private const val R = "UiCommon.RealJvmBytecode"
        private const val K = "UiCommon.KotlinJvmBytecode"

        private val spec = JvmBytecodeVerificationSpec(
            moduleDirName = "ui-common",
            classResourcePath = "com/alexvanyo/composelife/ui/util/TouchSlopDetector.class",
            extraClassResourcePaths = listOf(
                "com/alexvanyo/composelife/ui/util/CustomDragGestureDetectorKt.class",
                "com/alexvanyo/composelife/ui/util/CustomTransformGestureDetectorKt.class",
                "com/alexvanyo/composelife/ui/util/TrimWhitespace.class",
                "com/alexvanyo/composelife/ui/util/TrimWhitespaceKt.class",
                "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt.class",
                "com/alexvanyo/composelife/ui/util/CompositionLocalSharedTransitionScopeKt\$ParentClip\$1.class",
                "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScopeKt.class",
                "com/alexvanyo/composelife/ui/util/" +
                    "LayoutDirectionAwareScopeKt\$asLayoutDirectionAwareScope\$1.class",
            ),
            realBytecodeNamespace = R,
            instrType = "UiCommon.JvmVerification.JvmInstr",
            requiredProgs = listOf(
                "TouchSlopDetector_init_prog",
                "TouchSlopDetector_init_1_prog",
                "TouchSlopDetector_getOrientation_prog",
                "TouchSlopDetector_mainAxis_prog",
                "TouchSlopDetector_crossAxis_prog",
                "TouchSlopDetector_addPointerInputChange_prog",
                "TouchSlopDetector_reset_prog",
                "TouchSlopDetector_calculatePostSlopOffset_prog",
                "TouchSlopDetector_init_2_prog",
                "TouchSlopDetector_clinit_prog",
                "CustomDragGestureDetectorKt_detectDragGestures_prog",
                "CustomDragGestureDetectorKt_detectDragGestures_default_prog",
                "CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_prog",
                "CustomDragGestureDetectorKt_awaitPointerSlopOrCancellation_pn7EDYM__forInline_prog",
                "CustomDragGestureDetectorKt_isPointerUp_prog",
                "CustomDragGestureDetectorKt_pointerSlop_prog",
                "CustomDragGestureDetectorKt_detectDragGestures_lambda_0_prog",
                "CustomDragGestureDetectorKt_detectDragGestures_lambda_1_prog",
                "CustomDragGestureDetectorKt_detectDragGestures_lambda_2_prog",
                "CustomDragGestureDetectorKt_access_pointerSlop_prog",
                "CustomDragGestureDetectorKt_clinit_prog",
                "CustomTransformGestureDetectorKt_detectTransformGestures_prog",
                "CustomTransformGestureDetectorKt_detectTransformGestures_default_prog",
                "CustomTransformGestureDetectorKt_calculateRotation_prog",
                "CustomTransformGestureDetectorKt_calculateRotation_default_prog",
                "CustomTransformGestureDetectorKt_angle_prog",
                "CustomTransformGestureDetectorKt_calculateZoom_prog",
                "CustomTransformGestureDetectorKt_calculateZoom_default_prog",
                "CustomTransformGestureDetectorKt_calculatePan_prog",
                "CustomTransformGestureDetectorKt_calculatePan_default_prog",
                "CustomTransformGestureDetectorKt_calculateCentroidSize_prog",
                "CustomTransformGestureDetectorKt_calculateCentroidSize_default_prog",
                "CustomTransformGestureDetectorKt_calculateCentroid_prog",
                "CustomTransformGestureDetectorKt_calculateCentroid_default_prog",
                "CustomTransformGestureDetectorKt_detectTransformGestures_lambda_0_prog",
                "CustomTransformGestureDetectorKt_detectTransformGestures_lambda_1_prog",
                "TrimWhitespace_init_prog",
                "TrimWhitespace_transformInput_prog",
                "TrimWhitespace_applySemantics_prog",
                "TrimWhitespace_getKeyboardOptions_prog",
                "TrimWhitespace_clinit_prog",
                "TrimWhitespaceKt_trimWhitespace_prog",
                "CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_prog",
                "CompositionLocalSharedTransitionScopeKt_getLocalSharedTransitionScope_annotations_prog",
                "CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_prog",
                "CompositionLocalSharedTransitionScopeKt_getLocalAnimatedVisibilityScope_annotations_prog",
                "CompositionLocalSharedTransitionScopeKt_trySharedElement_prog",
                "CompositionLocalSharedTransitionScopeKt_trySharedBounds_prog",
                "CompositionLocalSharedTransitionScopeKt_trySharedElementWithCallerManagedVisibility_prog",
                "CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_prog",
                "CompositionLocalSharedTransitionScopeKt_getDefaultBoundsTransform_annotations_prog",
                "CompositionLocalSharedTransitionScopeKt_getParentClip_prog",
                "CompositionLocalSharedTransitionScopeKt_getParentClip_annotations_prog",
                "CompositionLocalSharedTransitionScopeKt_LocalSharedTransitionScope_lambda_0_prog",
                "CompositionLocalSharedTransitionScopeKt_LocalAnimatedVisibilityScope_lambda_0_prog",
                "CompositionLocalSharedTransitionScopeKt_DefaultBoundsTransform_lambda_0_prog",
                "CompositionLocalSharedTransitionScopeKt_clinit_prog",
                "CompositionLocalSharedTransitionScopeKt_ParentClip_1_init_prog",
                "CompositionLocalSharedTransitionScopeKt_ParentClip_1_getClipPath_prog",
                "LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_prog",
                "LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_init_prog",
                "LayoutDirectionAwareScopeKt_asLayoutDirectionAwareScope_1_getLayoutDirection_prog",
            ),
            defaultImports = listOf(
                "Jvm.Semantics",
                "GestureUtilJvmSemantics",
                "KotlinJvmBytecode",
                "models.GestureAndUtilModel",
                "theorems.GestureAndUtilModelTheorems",
                "proofs.KotlinJvmEquiv.SharedTransitionAndUtil",
                "proofs.KotlinJvmEquiv.TouchSlop",
                "proofs.KotlinJvmEquiv.DragGesture",
                "proofs.KotlinJvmEquiv.TransformGesture",
                "proofs.KotlinJvmEquiv.TransformSizeZoom",
                "proofs.KotlinJvmEquiv.TransformRotation",
            ),
            defaultOpens = listOf(
                "UiCommon.GestureUtilJvmSemantics",
                "UiCommon.GestureAndUtilModel",
                "UiCommon.KotlinJvmVerification",
            ),
        )
    }
}

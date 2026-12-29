/-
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
 -/

import Jvm.Audit
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.TargetState
import proofs.KotlinJvmEquiv.EasingPiecewise
import proofs.KotlinJvmEquiv.EasingLambda
import proofs.KotlinJvmEquiv.EasingFactory
import proofs.KotlinJvmEquiv.ColorComponent
import proofs.KotlinJvmEquiv.UiUtil
import proofs.KotlinJvmEquiv.LayoutAndAnchors
import proofs.KotlinJvmEquiv.AnimatedVisibilityUi
import proofs.KotlinJvmEquiv.CrossfadeUi
import proofs.KotlinJvmEquiv.EdgeToEdgeDialogUi
import proofs.KotlinJvmEquiv.SharedTransitionAndUtil
import proofs.KotlinJvmEquiv.TouchSlop
import proofs.KotlinJvmEquiv.DragGesture
import proofs.KotlinJvmEquiv.TransformGesture
import proofs.KotlinJvmEquiv.TransformSizeZoom
import proofs.KotlinJvmEquiv.TransformRotation
import proofs.KotlinJvmEquiv.SealedEnumAndAnimContent
import proofs.KotlinJvmEquiv.AnimatedWindowInsetsComposed
import proofs.KotlinJvmEquiv.AnimatedWindowInsets
import proofs.KotlinJvmEquiv.PredictiveBackTypes
import proofs.KotlinJvmEquiv.PredictiveBackRemember
import proofs.KotlinJvmEquiv.PredictiveBackHandler
import proofs.KotlinJvmEquiv.AnchoredDraggable2DHelpers
import proofs.KotlinJvmEquiv.AnimatedContentSingletons
import proofs.KotlinJvmEquiv.AnchoredDraggable2DState
import proofs.KotlinJvmEquiv.UiCommonRemainingHelpers
import proofs.KotlinJvmEquiv.AnchoredDraggable2DLambdas
import proofs.KotlinJvmEquiv.AnchoredDragCoroutineCancellation
import proofs.KotlinJvmEquiv.AnchoredDraggable2DKt
import proofs.KotlinJvmEquiv.DragGestureAndNode
import proofs.KotlinJvmEquiv.SizeAnimationModifier
import proofs.KotlinJvmEquiv.ClipboardImpls
import proofs.KotlinJvmEquiv.FullscreenAndWindowShape
import proofs.KotlinJvmEquiv.TimeZoneHolderEquiv
import proofs.KotlinJvmEquiv.AnimatedContentIntrinsicsEquiv
import proofs.KotlinJvmEquiv.AnimatedContentLayoutEquiv
import proofs.KotlinJvmEquiv.AnimatedContentStateInnerEquiv
import proofs.KotlinJvmEquiv.AnimatedContentMainEquiv

#audit_jvm_equiv_axioms UiCommon.KotlinJvmVerification UiCommon.KotlinJvmBytecode

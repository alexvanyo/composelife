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

import models.GestureAndUtilModel
import proofs.GestureAndUtilModelProofs

namespace UiCommon.GestureAndUtilTheorems

open UiCommon.GestureAndUtilModel

theorem touchSlop_reset_clears_delta (zero : UInt64) (s : TouchSlopState) :
    (s.reset zero).totalPositionChange = zero ∧
    (s.reset zero).orientation = s.orientation :=
  touchSlop_reset_clears_delta_Impl zero s

theorem touchSlop_mainAxis_crossAxis_packOffset (x y : Float32) :
    TouchSlopState.mainAxis (some .horizontal) (packOffset x y) = Float32.ofBits x.toBits ∧
    TouchSlopState.crossAxis (some .horizontal) (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.mainAxis (some .vertical) (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.crossAxis (some .vertical) (packOffset x y) = Float32.ofBits x.toBits ∧
    TouchSlopState.mainAxis none (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.crossAxis none (packOffset x y) = Float32.ofBits x.toBits :=
  touchSlop_mainAxis_crossAxis_packOffset_Impl x y

theorem isPointerUp_empty_and_missing (changes : List PointerChange) (pointerId : UInt64)
    (hnone : changes.find? (fun c => c.id == pointerId) = none) :
    isPointerUp [] pointerId = true ∧ isPointerUp changes pointerId = true :=
  isPointerUp_empty_and_missing_Impl changes pointerId hnone

theorem pointerSlop_mouse_vs_other (touchSlop ratio : Float32) (mouseType pointerType : UInt32) :
    pointerSlop touchSlop ratio mouseType mouseType = touchSlop * ratio ∧
    (pointerType ≠ mouseType → pointerSlop touchSlop ratio mouseType pointerType = touchSlop) :=
  pointerSlop_mouse_vs_other_Impl touchSlop ratio mouseType pointerType

theorem calculateCentroid_no_active_pointers (ops : OffsetOps) (excluded : List UInt32)
    (useCurrent : Bool) (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateCentroid ops excluded useCurrent changes = ops.unspecified :=
  calculateCentroid_no_active_pointers_Impl ops excluded useCurrent changes h

theorem calculateCentroidSize_no_active_pointers (ops : OffsetOps) (excluded : List UInt32)
    (useCurrent : Bool) (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateCentroidSize ops excluded useCurrent changes = Float32.ofBits 0 :=
  calculateCentroidSize_no_active_pointers_Impl ops excluded useCurrent changes h

theorem calculatePan_no_active_pointers (ops : OffsetOps) (excluded : List UInt32)
    (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculatePan ops excluded changes = ops.zero :=
  calculatePan_no_active_pointers_Impl ops excluded changes h

theorem calculateZoom_no_active_pointers (ops : OffsetOps) (excluded : List UInt32)
    (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateZoom ops excluded changes = Float32.ofBits 1065353216 :=
  calculateZoom_no_active_pointers_Impl ops excluded changes h

theorem calculateRotation_fewer_than_two_active (ops : OffsetOps) (atan2Fn : Float → Float → Float)
    (excluded : List UInt32) (changes : List PointerChange)
    (h : (activePointerChanges excluded changes).length < 2) :
    calculateRotation ops atan2Fn excluded changes = Float32.ofBits 0 :=
  calculateRotation_fewer_than_two_active_Impl ops atan2Fn excluded changes h

theorem offsetAngle_zero_is_zero (atan2Fn : Float → Float → Float) :
    offsetAngle atan2Fn offsetZero = Float32.ofBits 0 :=
  offsetAngle_zero_is_zero_Impl atan2Fn

theorem trimWhitespace_skips_collapsed (isWs : Char → Bool)
    (changes : List TextChangeEntry)
    (h : ∀ c ∈ changes, c.collapsed = true) :
    trimWhitespaceReplacements isWs changes = [] :=
  trimWhitespace_skips_collapsed_Impl isWs changes h

theorem trimWhitespace_removes_whitespace (isWs : Char → Bool) (c : TextChangeEntry)
    (hnc : c.collapsed = false) :
    ∃ out,
      trimWhitespaceReplacements isWs [c] = [(c.rangeMin, c.rangeMax, out)] ∧
      ∀ ch ∈ out.toList, isWs ch = false :=
  trimWhitespace_removes_whitespace_Impl isWs c hnc

theorem trySharedElement_null_scope_identity {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkShared : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S)
    (hid : composeThen base identityMod = base)
    (hnull : animScope = none ∨ sharedScope = none) :
    trySharedElementModel composeThen identityMod mkShared base animScope sharedScope = base :=
  trySharedElement_null_scope_identity_Impl composeThen identityMod mkShared base animScope sharedScope hid hnull

theorem trySharedBounds_null_scope_identity {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkSharedBounds : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S)
    (hid : composeThen base identityMod = base)
    (hnull : animScope = none ∨ sharedScope = none) :
    trySharedBoundsModel composeThen identityMod mkSharedBounds base animScope sharedScope = base :=
  trySharedBounds_null_scope_identity_Impl composeThen identityMod mkSharedBounds base animScope sharedScope hid hnull

theorem trySharedElementWithCallerManagedVisibility_null_scope_identity {M S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkShared : S → M)
    (base : M) (hid : composeThen base identityMod = base) :
    trySharedElementWithCallerManagedVisibilityModel composeThen identityMod mkShared base (none : Option S) = base :=
  trySharedElementWithCallerManagedVisibility_null_scope_identity_Impl composeThen identityMod mkShared base hid

theorem parentClipPath_none_when_no_parent {P : Type} (clip : Option P) :
    parentClipPathModel (none : Option (Option P)) = none ∧
    parentClipPathModel (some clip) = clip :=
  parentClipPath_none_when_no_parent_Impl clip

theorem asLayoutDirectionAwareScope_preserves_direction {D : Type} (dir : D) :
    (asLayoutDirectionAwareScopeModel dir).layoutDirection = dir :=
  asLayoutDirectionAwareScope_preserves_direction_Impl dir

end UiCommon.GestureAndUtilTheorems

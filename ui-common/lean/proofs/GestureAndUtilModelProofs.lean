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

namespace UiCommon.GestureAndUtilTheorems

open UiCommon.GestureAndUtilModel

private theorem unpackOffsetX_packOffset (x y : Float32) :
    unpackOffsetX (packOffset x y) = Float32.ofBits x.toBits := by
  unfold unpackOffsetX packOffset
  congr 1
  cases hx : x.toBits with | ofBitVec xb =>
  cases hy : y.toBits with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : i < 64 := by omega
  simp [hi, h1, h2, h3, BitVec.getLsbD_eq_getElem]

private theorem unpackOffsetY_packOffset (x y : Float32) :
    unpackOffsetY (packOffset x y) = Float32.ofBits y.toBits := by
  unfold unpackOffsetY packOffset
  congr 1
  cases hx : x.toBits with | ofBitVec xb =>
  cases hy : y.toBits with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_toUInt32]
  have hmask : (4294967295#32)[i] = true := by
    rw [show (4294967295#32) = BitVec.allOnes 32 from by decide]
    exact BitVec.getElem_allOnes i hi
  simp [hmask]

theorem touchSlop_reset_clears_delta_Impl (zero : UInt64) (s : TouchSlopState) :
    (s.reset zero).totalPositionChange = zero ∧
    (s.reset zero).orientation = s.orientation :=
  ⟨rfl, rfl⟩

theorem touchSlop_mainAxis_crossAxis_packOffset_Impl (x y : Float32) :
    TouchSlopState.mainAxis (some .horizontal) (packOffset x y) = Float32.ofBits x.toBits ∧
    TouchSlopState.crossAxis (some .horizontal) (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.mainAxis (some .vertical) (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.crossAxis (some .vertical) (packOffset x y) = Float32.ofBits x.toBits ∧
    TouchSlopState.mainAxis none (packOffset x y) = Float32.ofBits y.toBits ∧
    TouchSlopState.crossAxis none (packOffset x y) = Float32.ofBits x.toBits := by
  simp [TouchSlopState.mainAxis, TouchSlopState.crossAxis,
    unpackOffsetX_packOffset, unpackOffsetY_packOffset]

theorem isPointerUp_empty_and_missing_Impl (changes : List PointerChange) (pointerId : UInt64)
    (hnone : changes.find? (fun c => c.id == pointerId) = none) :
    isPointerUp [] pointerId = true ∧ isPointerUp changes pointerId = true := by
  simp [isPointerUp, hnone]

theorem pointerSlop_mouse_vs_other_Impl (touchSlop ratio : Float32) (mouseType pointerType : UInt32) :
    pointerSlop touchSlop ratio mouseType mouseType = touchSlop * ratio ∧
    (pointerType ≠ mouseType → pointerSlop touchSlop ratio mouseType pointerType = touchSlop) := by
  refine ⟨by simp [pointerSlop], ?_⟩
  intro hne
  have hb : (pointerType == mouseType) = false := beq_eq_false_iff_ne.mpr hne
  simp [pointerSlop, hb]

private theorem centroidAccum_inactive (ops : OffsetOps) (useCurrent : Bool) :
    ∀ (xs : List PointerChange) (acc : UInt64) (cnt : UInt32),
      (∀ c ∈ xs, (c.pressed && c.previousPressed) = false) →
      centroidAccum ops useCurrent acc cnt xs = (acc, cnt)
  | [], _, _, _ => rfl
  | c :: rest, acc, cnt, h => by
    have hc : (c.pressed && c.previousPressed) = false := h c (List.Mem.head _)
    simp only [centroidAccum, hc, Bool.false_eq_true, ↓reduceIte]
    exact centroidAccum_inactive ops useCurrent rest acc cnt (fun x hx => h x (List.Mem.tail _ hx))

private theorem filterPointerChanges_inactive (excluded : List UInt32) (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    ∀ c ∈ filterPointerChanges excluded changes, (c.pressed && c.previousPressed) = false := by
  intro c hc
  cases hb : (c.pressed && c.previousPressed) with
  | false => rfl
  | true =>
    have hmem : c ∈ activePointerChanges excluded changes := by
      unfold activePointerChanges
      rw [List.mem_filter]
      exact ⟨hc, hb⟩
    rw [h] at hmem
    cases hmem

theorem calculateCentroid_no_active_pointers_Impl (ops : OffsetOps) (excluded : List UInt32)
    (useCurrent : Bool) (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateCentroid ops excluded useCurrent changes = ops.unspecified := by
  unfold calculateCentroid
  rw [centroidAccum_inactive ops useCurrent _ ops.zero 0 (filterPointerChanges_inactive excluded changes h)]
  rfl

theorem calculateCentroidSize_no_active_pointers_Impl (ops : OffsetOps) (excluded : List UInt32)
    (useCurrent : Bool) (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateCentroidSize ops excluded useCurrent changes = Float32.ofBits 0 := by
  unfold calculateCentroidSize
  rw [calculateCentroid_no_active_pointers_Impl ops excluded useCurrent changes h]
  simp

theorem calculatePan_no_active_pointers_Impl (ops : OffsetOps) (excluded : List UInt32)
    (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculatePan ops excluded changes = ops.zero := by
  unfold calculatePan
  rw [calculateCentroid_no_active_pointers_Impl ops excluded true changes h]
  simp

theorem calculateZoom_no_active_pointers_Impl (ops : OffsetOps) (excluded : List UInt32)
    (changes : List PointerChange)
    (h : activePointerChanges excluded changes = []) :
    calculateZoom ops excluded changes = Float32.ofBits 1065353216 := by
  unfold calculateZoom
  rw [calculateCentroidSize_no_active_pointers_Impl ops excluded true changes h]
  have hz : (Float32.ofBits 0 == Float32.ofBits 0) = true := by decide
  simp [hz]

private theorem countActivePointers_eq_add :
    ∀ (xs : List PointerChange) (acc : UInt32),
      countActivePointers acc xs = acc + UInt32.ofNat (xs.filter (fun c => c.pressed && c.previousPressed)).length
  | [], acc => by simp [countActivePointers]
  | c :: rest, acc => by
    simp only [countActivePointers, List.filter_cons]
    cases hp : c.pressed <;> cases hpp : c.previousPressed <;> simp [countActivePointers_eq_add rest]
    · rw [UInt32.add_assoc, UInt32.add_comm 1, ← UInt32.add_assoc]

theorem calculateRotation_fewer_than_two_active_Impl (ops : OffsetOps) (atan2Fn : Float → Float → Float)
    (excluded : List UInt32) (changes : List PointerChange)
    (h : (activePointerChanges excluded changes).length < 2) :
    calculateRotation ops atan2Fn excluded changes = Float32.ofBits 0 := by
  unfold calculateRotation
  dsimp only
  rw [countActivePointers_eq_add]
  have hlen : (List.filter (fun c => c.pressed && c.previousPressed)
      (filterPointerChanges excluded changes)).length < 2 := h
  have hslt : (0 + UInt32.ofNat (List.filter (fun c => c.pressed && c.previousPressed)
      (filterPointerChanges excluded changes)).length).toBitVec.slt 2#32 = true := by
    have hor : (List.filter (fun c => c.pressed && c.previousPressed)
        (filterPointerChanges excluded changes)).length = 0 ∨
        (List.filter (fun c => c.pressed && c.previousPressed)
        (filterPointerChanges excluded changes)).length = 1 := by omega
    rcases hor with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hslt]
  rfl

theorem offsetAngle_zero_is_zero_Impl (atan2Fn : Float → Float → Float) :
    offsetAngle atan2Fn offsetZero = Float32.ofBits 0 := by
  unfold offsetAngle offsetZero unpackOffsetX unpackOffsetY
  have hz : (Float32.ofBits 0 == Float32.ofBits 0) = true := by decide
  simp [hz]

theorem trimWhitespace_skips_collapsed_Impl (isWs : Char → Bool) :
    ∀ (changes : List TextChangeEntry),
      (∀ c ∈ changes, c.collapsed = true) →
      trimWhitespaceReplacements isWs changes = []
  | [], _ => rfl
  | c :: rest, h => by
    have hc : c.collapsed = true := h c (List.Mem.head _)
    simp only [trimWhitespaceReplacements, hc, ↓reduceIte]
    exact trimWhitespace_skips_collapsed_Impl isWs rest (fun x hx => h x (List.Mem.tail _ hx))

theorem trimWhitespace_removes_whitespace_Impl (isWs : Char → Bool) (c : TextChangeEntry)
    (hnc : c.collapsed = false) :
    ∃ out,
      trimWhitespaceReplacements isWs [c] = [(c.rangeMin, c.rangeMax, out)] ∧
      ∀ ch ∈ out.toList, isWs ch = false := by
  refine ⟨filterNonWhitespace isWs c.substring, ?_, ?_⟩
  · simp [trimWhitespaceReplacements, hnc]
  · intro ch hmem
    unfold filterNonWhitespace at hmem
    rw [String.toList_ofList, List.mem_filter] at hmem
    simpa using hmem.2

theorem trySharedElement_null_scope_identity_Impl {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkShared : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S)
    (hid : composeThen base identityMod = base)
    (hnull : animScope = none ∨ sharedScope = none) :
    trySharedElementModel composeThen identityMod mkShared base animScope sharedScope = base := by
  rcases hnull with rfl | rfl
  · simp [trySharedElementModel, hid]
  · cases animScope <;> simp [trySharedElementModel, hid]

theorem trySharedBounds_null_scope_identity_Impl {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkSharedBounds : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S)
    (hid : composeThen base identityMod = base)
    (hnull : animScope = none ∨ sharedScope = none) :
    trySharedBoundsModel composeThen identityMod mkSharedBounds base animScope sharedScope = base := by
  rcases hnull with rfl | rfl
  · simp [trySharedBoundsModel, hid]
  · cases animScope <;> simp [trySharedBoundsModel, hid]

theorem trySharedElementWithCallerManagedVisibility_null_scope_identity_Impl {M S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkShared : S → M)
    (base : M) (hid : composeThen base identityMod = base) :
    trySharedElementWithCallerManagedVisibilityModel composeThen identityMod mkShared base (none : Option S) = base := by
  simp [trySharedElementWithCallerManagedVisibilityModel, hid]

theorem parentClipPath_none_when_no_parent_Impl {P : Type} (clip : Option P) :
    parentClipPathModel (none : Option (Option P)) = none ∧
    parentClipPathModel (some clip) = clip :=
  ⟨rfl, rfl⟩

theorem asLayoutDirectionAwareScope_preserves_direction_Impl {D : Type} (dir : D) :
    (asLayoutDirectionAwareScopeModel dir).layoutDirection = dir :=
  rfl

end UiCommon.GestureAndUtilTheorems

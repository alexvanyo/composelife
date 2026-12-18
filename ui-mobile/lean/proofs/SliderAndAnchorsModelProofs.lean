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

import models.SliderAndAnchorsModel

namespace UiMobile.SliderAndAnchorsModel
open ComposeJvm

/-! ### Private `Float32` IEEE-754 Order Helpers -/

private theorem f32_decide_lt_eq (a b : Float32) : decide (a < b) = a.toModel.lt b.toModel := by
  cases h : a.toModel.lt b.toModel with
  | true => exact decide_eq_true (show a.lt b = true from decide_eq_true h)
  | false =>
    apply decide_eq_false
    intro hc
    have hc' : decide (a.toModel.lt b.toModel = true) = true := hc
    rw [h] at hc'
    contradiction

private theorem f32_decide_le_eq (a b : Float32) : decide (a ≤ b) = a.toModel.le b.toModel := by
  cases h : a.toModel.le b.toModel with
  | true => exact decide_eq_true (show a.le b = true from decide_eq_true h)
  | false =>
    apply decide_eq_false
    intro hc
    have hc' : decide (a.toModel.le b.toModel = true) = true := hc
    rw [h] at hc'
    contradiction

private theorem int_compare_swap (a b : Int) :
    compare a b = (compare b a).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    have h3 : ¬(b = a) := by omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.swap]
    · have h3 : b < a := by omega
      simp [h1, h2, h3, Ordering.swap]

private theorem nat_compare_swap (a b : Nat) :
    compare a b = (compare b a).swap := by
  simp only [compare, compareOfLessAndEq]
  by_cases h1 : a < b
  · have h2 : ¬(b < a) := by omega
    have h3 : ¬(b = a) := by omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [Ordering.swap]
    · have h3 : b < a := by omega
      simp [h1, h2, h3, Ordering.swap]

private theorem ordering_then_swap (o₁ o₂ : Ordering) :
    (o₁.then o₂).swap = o₁.swap.then o₂.swap := by
  cases o₁ <;> cases o₂ <;> rfl

private theorem unpackedCompare_swap (x y : Float.Model.UnpackedFloat) :
    x.compare y = (y.compare x).map Ordering.swap := by
  cases x with
  | notANumber => cases y <;> rfl
  | infinity s₁ =>
    cases y with
    | notANumber => rfl
    | infinity s₂ => cases s₁ <;> cases s₂ <;> rfl
    | zero _ => cases s₁ <;> rfl
    | finite _ _ _ _ => cases s₁ <;> rfl
  | zero _ =>
    cases y with
    | notANumber => rfl
    | infinity s₂ => cases s₂ <;> rfl
    | zero _ => rfl
    | finite s₂ _ _ _ => cases s₂ <;> rfl
  | finite s₁ m₁ e₁ _ =>
    cases y with
    | notANumber => rfl
    | infinity s₂ => cases s₂ <;> rfl
    | zero _ => cases s₁ <;> rfl
    | finite s₂ m₂ e₂ _ =>
      cases s₁ <;> cases s₂
      · simp only [Float.Model.UnpackedFloat.compare, Option.map]
        rw [int_compare_swap e₁ e₂, nat_compare_swap m₁ m₂, ← ordering_then_swap]
      · rfl
      · rfl
      · simp only [Float.Model.UnpackedFloat.compare, Option.map]
        rw [int_compare_swap e₁ e₂, nat_compare_swap m₁ m₂, ← ordering_then_swap]

private theorem unpackedCompare_isSome_of_not_isNaN (a b : Float32)
    (ha : a.isNaN = false) (hb : b.isNaN = false) :
    (a.toModel.unpack.compare b.toModel.unpack).isSome = true := by
  have hna : a.toModel.unpack ≠ .notANumber := by
    intro h
    have : a.isNaN = true := by
      change a.toModel.isNaN = true
      simp [Float32.Model.isNaN, h, Float.Model.UnpackedFloat.isNaN]
    simp [ha] at this
  have hnb : b.toModel.unpack ≠ .notANumber := by
    intro h
    have : b.isNaN = true := by
      change b.toModel.isNaN = true
      simp [Float32.Model.isNaN, h, Float.Model.UnpackedFloat.isNaN]
    simp [hb] at this
  cases hca : a.toModel.unpack with
  | notANumber => exact absurd hca hna
  | infinity s1 =>
    cases hcb : b.toModel.unpack with
    | notANumber => exact absurd hcb hnb
    | infinity s2 => cases s1 <;> cases s2 <;> rfl
    | zero _ => cases s1 <;> rfl
    | finite _ _ _ _ => cases s1 <;> rfl
  | zero _ =>
    cases hcb : b.toModel.unpack with
    | notANumber => exact absurd hcb hnb
    | infinity s2 => cases s2 <;> rfl
    | zero _ => rfl
    | finite s2 _ _ _ => cases s2 <;> rfl
  | finite s1 _ _ _ =>
    cases hcb : b.toModel.unpack with
    | notANumber => exact absurd hcb hnb
    | infinity s2 => cases s2 <;> rfl
    | zero _ => cases s1 <;> rfl
    | finite s2 _ _ _ => cases s1 <;> cases s2 <;> rfl

theorem fcmpgLe_eq_decide_le (a b : Float32) : fcmpgLe a b = decide (a ≤ b) := by
  unfold fcmpgLe
  rw [f32_decide_lt_eq, f32_decide_le_eq]
  change ((a.toModel.unpack.compare b.toModel.unpack == some .lt) ||
    (a.toModel.unpack.compare b.toModel.unpack == some .eq)) =
    (Option.any (·.isLE) (a.toModel.unpack.compare b.toModel.unpack))
  cases a.toModel.unpack.compare b.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

theorem fcmplGe_eq_decide_ge (a b : Float32) : fcmplGe a b = decide (b ≤ a) := by
  unfold fcmplGe
  rw [f32_decide_lt_eq, f32_decide_le_eq]
  change ((b.toModel.unpack.compare a.toModel.unpack == some .lt) ||
    (a.toModel.unpack.compare b.toModel.unpack == some .eq)) =
    (Option.any (·.isLE) (b.toModel.unpack.compare a.toModel.unpack))
  rw [unpackedCompare_swap a.toModel.unpack b.toModel.unpack]
  cases b.toModel.unpack.compare a.toModel.unpack with
  | none => rfl
  | some o => cases o <;> rfl

theorem fcmpgLe_false_iff_gt (a b : Float32) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    fcmpgLe a b = false ↔ b < a := by
  rw [fcmpgLe_eq_decide_le, f32_decide_le_eq]
  have hlt_iff : (b < a) ↔ (b.toModel.lt a.toModel = true) := by
    rw [← f32_decide_lt_eq]; simp
  rw [hlt_iff]
  change (Option.any (·.isLE) (a.toModel.unpack.compare b.toModel.unpack) = false) ↔
    ((b.toModel.unpack.compare a.toModel.unpack == some .lt) = true)
  have hcmp := unpackedCompare_isSome_of_not_isNaN a b ha hb
  rw [unpackedCompare_swap b.toModel.unpack a.toModel.unpack]
  cases hc : a.toModel.unpack.compare b.toModel.unpack with
  | none => simp [hc] at hcmp
  | some o => cases o <;> simp [Ordering.swap, Ordering.isLE]

theorem fcmplGe_false_iff_lt (a b : Float32) (ha : a.isNaN = false) (hb : b.isNaN = false) :
    fcmplGe a b = false ↔ a < b := by
  rw [fcmplGe_eq_decide_ge, f32_decide_le_eq]
  have hlt_iff : (a < b) ↔ (a.toModel.lt b.toModel = true) := by
    rw [← f32_decide_lt_eq]; simp
  rw [hlt_iff]
  change (Option.any (·.isLE) (b.toModel.unpack.compare a.toModel.unpack) = false) ↔
    ((a.toModel.unpack.compare b.toModel.unpack == some .lt) = true)
  have hcmp := unpackedCompare_isSome_of_not_isNaN a b ha hb
  rw [unpackedCompare_swap b.toModel.unpack a.toModel.unpack]
  cases hc : a.toModel.unpack.compare b.toModel.unpack with
  | none => simp [hc] at hcmp
  | some o => cases o <;> simp [Ordering.swap, Ordering.isLE]

/-! ### `ContinuousDraggableAnchors` Master Theorem Proofs -/

theorem closestAnchorDirectional_upwards_none_iff_Impl
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hPos : pos.isNaN = false) (hMax : a.maxPos.isNaN = false) :
    a.closestAnchorDirectional pos true = none ↔ a.maxPos < pos := by
  unfold ContinuousDraggableAnchorsModel.closestAnchorDirectional
  simp only [↓reduceIte]
  rw [← fcmpgLe_false_iff_gt pos a.maxPos hPos hMax]
  cases h : fcmpgLe pos a.maxPos <;> simp

theorem closestAnchorDirectional_downwards_none_iff_Impl
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hPos : pos.isNaN = false) (hMin : a.minPos.isNaN = false) :
    a.closestAnchorDirectional pos false = none ↔ pos < a.minPos := by
  unfold ContinuousDraggableAnchorsModel.closestAnchorDirectional
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← fcmplGe_false_iff_lt pos a.minPos hPos hMin]
  cases h : fcmplGe pos a.minPos <;> simp

theorem closestAnchorDirectional_inRange_some_Impl
    (a : ContinuousDraggableAnchorsModel) (pos : Float32)
    (hLo : a.minPos ≤ pos) (hHi : pos ≤ a.maxPos) (searchUpwards : Bool) :
    a.closestAnchorDirectional pos searchUpwards = some (a.closestAnchor pos) := by
  unfold ContinuousDraggableAnchorsModel.closestAnchorDirectional
  cases searchUpwards with
  | true =>
    have h : fcmpgLe pos a.maxPos = true := by rw [fcmpgLe_eq_decide_le]; exact decide_eq_true hHi
    simp [h]
  | false =>
    have h : fcmplGe pos a.minPos = true := by rw [fcmplGe_eq_decide_ge]; exact decide_eq_true hLo
    simp [h]

theorem hasPositionFor_iff_in_position_range_Impl
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) :
    a.hasPositionFor anchor = true ↔ a.minPos ≤ anchor ∧ anchor ≤ a.maxPos := by
  unfold ContinuousDraggableAnchorsModel.hasPositionFor
  rw [fcmpgLe_eq_decide_le, fcmpgLe_eq_decide_le]
  simp [Bool.and_eq_true, and_comm]

theorem continuousDraggableAnchors_equals_refl_Impl (a : ContinuousDraggableAnchorsModel) :
    a.equals a = true := by
  have hfc : ∀ x : Float32, floatCompare x x = 0 := by
    intro x
    unfold floatCompare
    have hnl : ¬(x < x) := by
      intro h
      have h' : decide (x < x) = true := decide_eq_true h
      rw [f32_decide_lt_eq] at h'
      change (x.toModel.unpack.compare x.toModel.unpack == some .lt) = true at h'
      have hsym := unpackedCompare_swap x.toModel.unpack x.toModel.unpack
      cases hc : x.toModel.unpack.compare x.toModel.unpack with
      | none => simp [hc] at h'
      | some o =>
        rw [hc] at hsym
        cases o <;> simp [hc, Ordering.swap] at h' hsym
    simp [hnl]
  simp [ContinuousDraggableAnchorsModel.equals, hfc]

/-! ### `SliderBijection` & `stepsToTickFractions` Master Theorem Proofs -/

theorem identitySliderBijection_involution_Impl (x : Float32) :
    identitySliderBijection.sliderToValue (identitySliderBijection.valueToSlider x) = x :=
  rfl

theorem identitySliderBijection_range_roundtrip_Impl (lo hi : Float32) :
    let r := identitySliderBijection.rangeToSlider lo hi
    identitySliderBijection.rangeToValue r.1 r.2 = (lo, hi) :=
  rfl

theorem stepsToTickFractions_zero_Impl :
    stepsToTickFractions 0 = [] :=
  rfl

theorem stepsToTickFractions_length_Impl (steps : Nat) (h : steps > 0) :
    (stepsToTickFractions steps).length = steps + 2 := by
  have hne : (steps == 0) = false := by
    cases steps with
    | zero => omega
    | succ _ => rfl
  simp [stepsToTickFractions, stepsToTickFractionsRat, hne]

theorem stepsToTickFractionsRat_endpoints_Impl (steps : Nat) (h : steps > 0) :
    (stepsToTickFractionsRat steps).length = steps + 2 ∧
    (stepsToTickFractionsRat steps).head? = some (0, steps + 1) ∧
    (stepsToTickFractionsRat steps).getLast? = some (steps + 1, steps + 1) := by
  cases steps with
  | zero => omega
  | succ k =>
    refine ⟨?_, ?_, ?_⟩
    · simp [stepsToTickFractionsRat]
    · simp [stepsToTickFractionsRat, List.range_succ_eq_map]
    · simp [stepsToTickFractionsRat, List.range_succ]

/-! ### `LabeledSlider` `setProgress` & UI Structure Master Theorem Proofs -/

private theorem allNodesList_append (xs ys : List UiNode) :
    UiNode.allNodesList (xs ++ ys) = UiNode.allNodesList xs ++ UiNode.allNodesList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [UiNode.allNodesList, ih, List.append_assoc]

theorem setProgress_unchanged_returns_false_Impl {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (sliderValue targetValue : Float32)
    (hUnchanged : (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue == sliderValue) = true) :
    runSetProgress bijection rStart rEnd steps tickFractions sliderValue targetValue =
      { changed := false, emittedValue := none } := by
  simp [runSetProgress, hUnchanged]

theorem setProgress_changed_emits_value_Impl {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (sliderValue targetValue : Float32)
    (hChanged : (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue == sliderValue) = false) :
    runSetProgress bijection rStart rEnd steps tickFractions sliderValue targetValue =
      { changed := true,
        emittedValue := some (bijection.sliderToValue
          (resolveSliderProgressValue rStart rEnd steps tickFractions targetValue)) } := by
  simp [runSetProgress, hChanged]

theorem labeledSliderUi_has_progress_and_semantics_Impl
    (mods : List ModAttr) (labelSlotNodes overlayNodes : List UiNode)
    (sliderValue rStart rEnd : Float32) (steps : UInt32) (enabled hasOnFinished : Bool)
    (onValueChangeTarget semTarget colorsTag : String) :
    UiNode.existsNode
      (fun
        | .layout "Box" boxMods cs =>
          boxMods.contains (.clearAndSetSemantics semTarget) &&
          boxMods.contains (.custom "progressSemantics"
            [Nat.repr sliderValue.toBits.toNat,
             formatSliderFloatRange rStart rEnd,
             Nat.repr steps.toNat]) &&
          cs.any (fun | .custom "PlatformSlider" _ _ _ => true | _ => false)
        | _ => false)
      (labeledSliderUi mods labelSlotNodes overlayNodes sliderValue rStart rEnd steps
        enabled hasOnFinished onValueChangeTarget semTarget colorsTag) = true := by
  simp [labeledSliderUi, UiNode.existsNode, UiNode.allNodes, UiNode.allNodesList, UiNode.allNodesOne,
    allNodesList_append]

end UiMobile.SliderAndAnchorsModel

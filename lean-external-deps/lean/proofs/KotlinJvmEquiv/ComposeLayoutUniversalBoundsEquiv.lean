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

import JvmSemantics
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ComposeLayoutMeasureAndModifiersEquiv

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Universal $N$-Child Inductive Layout Bounds over Compose Foundation Layout Bytecode

Proves universally quantified, $N$-child inductive layout bounds and symbolic constraint-preservation
theorems directly over Compose's real lifted JVM bytecode:
1. `BoxMeasurePolicy.measure` (`BoxMeasurePolicy_measure_prog`) & `BoxMeasurePolicy.measure$lambda$4`
   (`BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog`) for arbitrary `children : List LayChildSpec`
   of length `N < 2^31` and arbitrary `Constraints`.
2. `RowColumnMeasurePolicyKt.measure` (`RowColumnMeasurePolicyKt_measure_prog`, 579 instructions)
   for arbitrary `children : List LayChildSpec` of length `N < 2^31` (both Row and Column, LTR and
   RTL), proving both unconditional clamped container bounds and exact non-overflow sum, cross-axis
   maximum, and non-overlapping placement intervals within container bounds.
3. `PaddingNode.measure` (`PaddingNode_measure_prog`) and `SizeNode.measure` (`SizeNode_measure_prog`,
   both `enforceIncoming = true` and `requiredSize` `enforceIncoming = false`) universally over
   symbolic valid `Constraints`, symbolic densities `roundToPx`, and symbolic child sizes.
-/

/-! ## Section 1: Pure Signed-32, Bit-Packed `Constraints`, and Layout Arithmetic Lemmas -/

section PureBoundsLemmas

private theorem u64_toUInt32_toBitVec (x : UInt64) :
    x.toUInt32.toBitVec = BitVec.setWidth 32 x.toBitVec := rfl

private theorem u64_shr_getLsbD (c : UInt64) (k : Nat) (hk : k < 64) (i : Nat) :
    (c >>> UInt64.ofNat k).toBitVec.getLsbD i = c.toBitVec.getLsbD (k + i) := by
  have hk_eq : ((UInt64.ofNat k).toBitVec % 64#64).toNat = k := by
    have h1 : (UInt64.ofNat k).toBitVec.toNat = k := by
      change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
    change (UInt64.ofNat k).toBitVec.toNat % 64 = k
    rw [h1]; exact Nat.mod_eq_of_lt hk
  rw [UInt64.toBitVec_shiftRight]
  change (c.toBitVec >>> ((UInt64.ofNat k).toBitVec % 64#64).toNat).getLsbD i = _
  rw [hk_eq, BitVec.getLsbD_ushiftRight]

private theorem lay_sle_iff_toInt (a b : UInt32) :
    a.toBitVec.sle b.toBitVec = true ↔ a.toBitVec.toInt ≤ b.toBitVec.toInt := by
  rw [BitVec.sle_eq_decide, decide_eq_true_eq]

private theorem lay_slt_iff_toInt (a b : UInt32) :
    a.toBitVec.slt b.toBitVec = true ↔ a.toBitVec.toInt < b.toBitVec.toInt := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq]

private theorem lay_sle_zero_iff_toNat_lt (x : UInt32) :
    (0#32).sle x.toBitVec = true ↔ x.toNat < 2 ^ 31 := by
  rw [BitVec.sle_eq_decide]
  simp only [decide_eq_true_eq, BitVec.toInt_zero]
  constructor
  · intro h
    by_cases hlt : x.toNat < 2 ^ 31
    · exact hlt
    · exfalso
      have hneg : x.toBitVec.toInt < 0 := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hsz : x.toBitVec.toNat = x.toNat := rfl
        rw [hsz]
        split
        · omega
        · have hbound : x.toNat < 2 ^ 32 := x.toFin.isLt
          omega
      omega
  · intro hlt
    rw [Jvm.u32_toInt_eq_toNat hlt]
    omega

private theorem lay_sle_refl (a : UInt32) : a.toBitVec.sle a.toBitVec = true := by
  rw [lay_sle_iff_toInt]
  exact Int.le_refl _

private theorem lay_sle_trans {a b c : UInt32}
    (hab : a.toBitVec.sle b.toBitVec = true) (hbc : b.toBitVec.sle c.toBitVec = true) :
    a.toBitVec.sle c.toBitVec = true := by
  rw [lay_sle_iff_toInt] at hab hbc ⊢
  exact Int.le_trans hab hbc

theorem layMaxI32_ge_left (a b : UInt32) :
    a.toBitVec.sle (layMaxI32 a b).toBitVec = true := by
  unfold layMaxI32
  cases h : a.toBitVec.slt b.toBitVec with
  | true =>
    simp only [↓reduceIte]
    rw [lay_slt_iff_toInt] at h
    rw [lay_sle_iff_toInt]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact lay_sle_refl a

theorem layMaxI32_ge_right (a b : UInt32) :
    b.toBitVec.sle (layMaxI32 a b).toBitVec = true := by
  unfold layMaxI32
  cases h : a.toBitVec.slt b.toBitVec with
  | true =>
    simp only [↓reduceIte]
    exact lay_sle_refl b
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at h
    rw [lay_sle_iff_toInt]
    omega

theorem layMaxI32_le_of_le {a b hi : UInt32}
    (ha : a.toBitVec.sle hi.toBitVec = true) (hb : b.toBitVec.sle hi.toBitVec = true) :
    (layMaxI32 a b).toBitVec.sle hi.toBitVec = true := by
  unfold layMaxI32
  split <;> assumption

theorem layMinI32_le_left (a b : UInt32) :
    (layMinI32 a b).toBitVec.sle a.toBitVec = true := by
  unfold layMinI32
  cases h : a.toBitVec.slt b.toBitVec with
  | true =>
    simp only [↓reduceIte]
    exact lay_sle_refl a
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at h
    rw [lay_sle_iff_toInt]
    omega

theorem layMinI32_le_right (a b : UInt32) :
    (layMinI32 a b).toBitVec.sle b.toBitVec = true := by
  unfold layMinI32
  cases h : a.toBitVec.slt b.toBitVec with
  | true =>
    simp only [↓reduceIte]
    rw [lay_slt_iff_toInt] at h
    rw [lay_sle_iff_toInt]
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact lay_sle_refl b

theorem layMinI32_ge_of_ge {a b lo : UInt32}
    (ha : lo.toBitVec.sle a.toBitVec = true) (hb : lo.toBitVec.sle b.toBitVec = true) :
    lo.toBitVec.sle (layMinI32 a b).toBitVec = true := by
  unfold layMinI32
  split <;> assumption

theorem layFastCoerceIn_ge_lo (v lo hi : UInt32) (hlo : lo.toBitVec.sle hi.toBitVec = true) :
    lo.toBitVec.sle (layFastCoerceIn v lo hi).toBitVec = true := by
  unfold layFastCoerceIn
  dsimp only
  cases h1 : v.toBitVec.slt lo.toBitVec with
  | true =>
    simp only [↓reduceIte]
    split
    · exact hlo
    · exact lay_sle_refl lo
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact hlo
    · rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at h1
      rw [lay_sle_iff_toInt]
      omega

theorem layFastCoerceIn_le_hi (v lo hi : UInt32) :
    (layFastCoerceIn v lo hi).toBitVec.sle hi.toBitVec = true := by
  unfold layFastCoerceIn
  dsimp only
  generalize (if v.toBitVec.slt lo.toBitVec then lo else v) = v1
  cases h2 : hi.toBitVec.slt v1.toBitVec with
  | true =>
    simp only [↓reduceIte]
    exact lay_sle_refl hi
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at h2
    rw [lay_sle_iff_toInt]
    omega

theorem layFastCoerceIn_eq_of_bounds {v lo hi : UInt32}
    (hlo : lo.toBitVec.sle v.toBitVec = true) (hhi : v.toBitVec.sle hi.toBitVec = true) :
    layFastCoerceIn v lo hi = v := by
  unfold layFastCoerceIn
  rw [lay_sle_iff_toInt] at hlo hhi
  have h1 : v.toBitVec.slt lo.toBitVec = false := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not]; omega
  have h2 : hi.toBitVec.slt v.toBitVec = false := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not]; omega
  simp [h1, h2]

/-- Fold-maximum over a list using signed 32-bit `layMaxI32`. -/
def layFoldMax {α : Type} (f : α → UInt32) (init : UInt32) (xs : List α) : UInt32 :=
  xs.foldl (fun acc x => layMaxI32 acc (f x)) init

theorem layFoldMax_nil {α : Type} (f : α → UInt32) (init : UInt32) :
    layFoldMax f init [] = init := rfl

theorem layFoldMax_cons {α : Type} (f : α → UInt32) (init : UInt32) (x : α) (xs : List α) :
    layFoldMax f init (x :: xs) = layFoldMax f (layMaxI32 init (f x)) xs := rfl

theorem layFoldMax_ge_init {α : Type} (f : α → UInt32) (xs : List α) (init : UInt32) :
    init.toBitVec.sle (layFoldMax f init xs).toBitVec = true := by
  induction xs generalizing init with
  | nil => exact lay_sle_refl init
  | cons x rest ih =>
    rw [layFoldMax_cons]
    exact lay_sle_trans (layMaxI32_ge_left init (f x)) (ih (layMaxI32 init (f x)))

theorem layFoldMax_ge_mem {α : Type} (f : α → UInt32) (xs : List α) (init : UInt32)
    {x : α} (hx : x ∈ xs) :
    (f x).toBitVec.sle (layFoldMax f init xs).toBitVec = true := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y rest ih =>
    rw [layFoldMax_cons]
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      exact lay_sle_trans (layMaxI32_ge_right init (f x)) (layFoldMax_ge_init f rest _)
    | inr hmem =>
      exact ih (layMaxI32 init (f y)) hmem

theorem layFoldMax_le_of_all_le {α : Type} (f : α → UInt32) (xs : List α) (init hi : UInt32)
    (hinit : init.toBitVec.sle hi.toBitVec = true)
    (hall : ∀ x ∈ xs, (f x).toBitVec.sle hi.toBitVec = true) :
    (layFoldMax f init xs).toBitVec.sle hi.toBitVec = true := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    rw [layFoldMax_cons]
    exact ih (layMaxI32 init (f x))
      (layMaxI32_le_of_le hinit (hall x List.mem_cons_self))
      (fun y hy => hall y (List.mem_cons_of_mem x hy))

/-! ### Exact `layClearMinConstraints` Bitfield Preservation -/

private theorem layFocusIndex_layClearMinConstraints (c : UInt64) :
    layFocusIndex (layClearMinConstraints c) = layFocusIndex c := by
  unfold layFocusIndex layClearMinConstraints
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [u64_toUInt32_toBitVec, u64_toUInt32_toBitVec]
  simp only [UInt64.toBitVec_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_and]
  have h3 : (3 : UInt64).toBitVec.getLsbD i = decide (i < 2) := by
    change Nat.testBit 3 i = decide (i < 2)
    match i with
    | 0 | 1 => decide
    | n + 2 =>
      have : ¬ (n + 2 < 2) := by omega
      simp [this, Nat.testBit_lt_two_pow (show 3 < 2 ^ (n + 2) by
        calc 3 < 4 := by omega
          _ = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega))]
  rw [h3]
  by_cases hi : i < 2
  · have hmask : (18446744065119617027#64).getLsbD i = true := by
      match i, hi with
      | 0, _ => decide
      | 1, _ => decide
    have hmask' : (18446744065119617027 : UInt64).toBitVec.getLsbD i = true := hmask
    rw [hmask']
    simp [hi]
  · simp [hi]

private theorem lay_clearMask_bit_ge33 (j : Nat) (hj1 : 33 ≤ j) (hj2 : j < 64) :
    (18446744065119617027 : UInt64).toBitVec.getLsbD j = true := by
  have hall : ∀ k : Fin 64, 33 ≤ k.val →
      (18446744065119617027 : UInt64).toBitVec.getLsbD k.val = true := by decide
  exact hall ⟨j, hj2⟩ hj1

private theorem lay_clearMask_bit_mid (j : Nat) (hj1 : 2 ≤ j) (hj2 : j < 33) :
    (18446744065119617027 : UInt64).toBitVec.getLsbD j = false := by
  have hall : ∀ k : Fin 33, 2 ≤ k.val →
      (18446744065119617027 : UInt64).toBitVec.getLsbD k.val = false := by decide
  exact hall ⟨j, hj2⟩ hj1

private theorem lay_shr_clearMask_eq_of_ge33 (c : UInt64) (k : Nat) (hk1 : 33 ≤ k) (hk2 : k < 64) :
    ((layClearMinConstraints c) >>> (UInt64.ofNat k)).toUInt32 = (c >>> (UInt64.ofNat k)).toUInt32 := by
  unfold layClearMinConstraints
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [u64_toUInt32_toBitVec, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  rw [u64_shr_getLsbD _ k hk2 i, u64_shr_getLsbD _ k hk2 i]
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and]
  by_cases hi : i < 32
  · by_cases hsum : k + i < 64
    · rw [lay_clearMask_bit_ge33 (k + i) (by omega) hsum]
      simp [hi]
    · have hge64 : 64 ≤ k + i := by omega
      have hfalse : c.toBitVec.getLsbD (k + i) = false := by
        change Nat.testBit c.toNat (k + i) = false
        have hc : c.toNat < 2 ^ 64 := c.toFin.isLt
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hge64))
      rw [hfalse]
      simp [hi]
  · simp [hi]

theorem layGetMaxWidth_layClearMinConstraints (c : UInt64) :
    layGetMaxWidth (layClearMinConstraints c) = layGetMaxWidth c := by
  unfold layGetMaxWidth layGetMaxWidthEnc layWidthMaskOf layBitOffsetOf
  rw [layFocusIndex_layClearMinConstraints]
  have hsh : ((layClearMinConstraints c) >>> 33).toUInt32 = (c >>> 33).toUInt32 :=
    lay_shr_clearMask_eq_of_ge33 c 33 (by omega) (by omega)
  rw [hsh]

private theorem layFocusIndex_cases (c : UInt64) :
    layFocusIndex c = 0 ∨ layFocusIndex c = 1 ∨ layFocusIndex c = 2 ∨ layFocusIndex c = 3 := by
  have hlt : (layFocusIndex c).toNat < 4 := by
    unfold layFocusIndex
    change ((c.toNat &&& 3) % 2 ^ 32) < 4
    have h : (c.toNat &&& 3) < 4 := by
      have := Nat.and_le_right (n := c.toNat) (m := 3)
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    exact h
  match h : (layFocusIndex c).toNat with
  | 0 => left; exact UInt32.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; exact h)
  | 1 => right; left; exact UInt32.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; exact h)
  | 2 => right; right; left; exact UInt32.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; exact h)
  | 3 => right; right; right; exact UInt32.eq_of_toBitVec_eq (by apply BitVec.eq_of_toNat_eq; exact h)
  | n + 4 => omega

theorem layGetMaxHeight_layClearMinConstraints (c : UInt64) :
    layGetMaxHeight (layClearMinConstraints c) = layGetMaxHeight c := by
  unfold layGetMaxHeight layGetMaxHeightEnc layHeightMaskOf layMaxHeightOffsetOf
    layMinHeightOffsetOf layBitOffsetOf
  rw [layFocusIndex_layClearMinConstraints]
  rcases layFocusIndex_cases c with h | h | h | h <;> rw [h]
  · have hsh : ((layClearMinConstraints c) >>> (layMinHeightOffsets (layIndexToBitOffset 0) + 31 &&& 63).toUInt64).toUInt32 =
        (c >>> (layMinHeightOffsets (layIndexToBitOffset 0) + 31 &&& 63).toUInt64).toUInt32 :=
      lay_shr_clearMask_eq_of_ge33 c 46 (by omega) (by omega)
    rw [hsh]
  · have hsh : ((layClearMinConstraints c) >>> (layMinHeightOffsets (layIndexToBitOffset 1) + 31 &&& 63).toUInt64).toUInt32 =
        (c >>> (layMinHeightOffsets (layIndexToBitOffset 1) + 31 &&& 63).toUInt64).toUInt32 :=
      lay_shr_clearMask_eq_of_ge33 c 48 (by omega) (by omega)
    rw [hsh]
  · have hsh : ((layClearMinConstraints c) >>> (layMinHeightOffsets (layIndexToBitOffset 2) + 31 &&& 63).toUInt64).toUInt32 =
        (c >>> (layMinHeightOffsets (layIndexToBitOffset 2) + 31 &&& 63).toUInt64).toUInt32 :=
      lay_shr_clearMask_eq_of_ge33 c 49 (by omega) (by omega)
    rw [hsh]
  · have hsh : ((layClearMinConstraints c) >>> (layMinHeightOffsets (layIndexToBitOffset 3) + 31 &&& 63).toUInt64).toUInt32 =
        (c >>> (layMinHeightOffsets (layIndexToBitOffset 3) + 31 &&& 63).toUInt64).toUInt32 :=
      lay_shr_clearMask_eq_of_ge33 c 51 (by omega) (by omega)
    rw [hsh]

private theorem lay_clearMask_field_zero (c : UInt64) (off w : Nat) (mask : UInt32)
    (hoff : 2 ≤ off) (hsum : off + w ≤ 33) (hmask_lt : mask.toNat < 2 ^ w) :
    ((layClearMinConstraints c) >>> (UInt64.ofNat off)).toUInt32 &&& mask = 0 := by
  unfold layClearMinConstraints
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth,
    u64_shr_getLsbD _ off (by omega) i, UInt64.toBitVec_and, BitVec.getLsbD_and,
    UInt32.toBitVec_zero, BitVec.getLsbD_zero]
  by_cases hi : i < w
  · rw [lay_clearMask_bit_mid (off + i) (by omega) (by omega)]
    simp
  · have hmask : mask.toBitVec.getLsbD i = false := by
      change Nat.testBit mask.toNat i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmask_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hmask]
    simp

theorem layGetMinWidth_layClearMinConstraints (c : UInt64) :
    layGetMinWidth (layClearMinConstraints c) = 0 := by
  unfold layGetMinWidth layWidthMaskOf layBitOffsetOf
  rw [layFocusIndex_layClearMinConstraints]
  rcases layFocusIndex_cases c with h | h | h | h <;> rw [h]
  · exact lay_clearMask_field_zero c 2 13 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 2 15 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 2 16 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 2 18 _ (by omega) (by omega) (by decide)

theorem layGetMinHeight_layClearMinConstraints (c : UInt64) :
    layGetMinHeight (layClearMinConstraints c) = 0 := by
  unfold layGetMinHeight layHeightMaskOf layMinHeightOffsetOf layBitOffsetOf
  rw [layFocusIndex_layClearMinConstraints]
  rcases layFocusIndex_cases c with h | h | h | h <;> rw [h]
  · exact lay_clearMask_field_zero c 15 18 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 17 16 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 18 15 _ (by omega) (by omega) (by decide)
  · exact lay_clearMask_field_zero c 20 13 _ (by omega) (by omega) (by decide)

theorem layConstrainWidth_le_max (c : UInt64) (w : UInt32) :
    (layConstrainWidth c w).toBitVec.sle (layGetMaxWidth c).toBitVec = true :=
  layFastCoerceIn_le_hi w (layGetMinWidth c) (layGetMaxWidth c)

theorem layConstrainHeight_le_max (c : UInt64) (h : UInt32) :
    (layConstrainHeight c h).toBitVec.sle (layGetMaxHeight c).toBitVec = true :=
  layFastCoerceIn_le_hi h (layGetMinHeight c) (layGetMaxHeight c)

theorem layConstrainWidth_ge_min (c : UInt64) (w : UInt32)
    (hvalid : (layGetMinWidth c).toBitVec.sle (layGetMaxWidth c).toBitVec = true) :
    (layGetMinWidth c).toBitVec.sle (layConstrainWidth c w).toBitVec = true :=
  layFastCoerceIn_ge_lo w (layGetMinWidth c) (layGetMaxWidth c) hvalid

theorem layConstrainHeight_ge_min (c : UInt64) (h : UInt32)
    (hvalid : (layGetMinHeight c).toBitVec.sle (layGetMaxHeight c).toBitVec = true) :
    (layGetMinHeight c).toBitVec.sle (layConstrainHeight c h).toBitVec = true :=
  layFastCoerceIn_ge_lo h (layGetMinHeight c) (layGetMaxHeight c) hvalid

/-! ### Exact `Constraints` Bit-Packing Round-Trip, Budget Monotonicity, `offset`, and `constrain` -/

private theorem u64_shl_getLsbD (v : UInt64) (k : Nat) (hk : k < 64) (i : Nat) :
    (v <<< UInt64.ofNat k).toBitVec.getLsbD i =
      (decide (k ≤ i) && decide (i < 64) && v.toBitVec.getLsbD (i - k)) := by
  have hk_eq : ((UInt64.ofNat k).toBitVec % 64#64).toNat = k := by
    have h1 : (UInt64.ofNat k).toBitVec.toNat = k := by
      change k % 2 ^ 64 = k; exact Nat.mod_eq_of_lt (by omega)
    change (UInt64.ofNat k).toBitVec.toNat % 64 = k
    rw [h1]; exact Nat.mod_eq_of_lt hk
  rw [UInt64.toBitVec_shiftLeft]
  change (v.toBitVec <<< ((UInt64.ofNat k).toBitVec % 64#64).toNat).getLsbD i = _
  rw [hk_eq, BitVec.getLsbD_shiftLeft]
  by_cases hi64 : i < 64
  · by_cases hki : k ≤ i
    · have hnot : ¬ (i < k) := by omega
      simp [hi64, hki, hnot]
    · have hlt : i < k := by omega
      simp [hi64, hki, hlt]
  · simp [hi64]

private theorem layI2L_getLsbD_of_lt31 (x : UInt32) (hx : x.toNat < 2 ^ 31) (i : Nat) :
    (layI2L x).toBitVec.getLsbD i = (decide (i < 32) && x.toBitVec.getLsbD i) := by
  unfold layI2L
  change (BitVec.signExtend 64 x.toBitVec).getLsbD i = _
  rw [BitVec.getLsbD_signExtend]
  by_cases hi32 : i < 32
  · have hi64 : i < 64 := by omega
    simp [hi32, hi64]
  · have hmsb : x.toBitVec.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      change Nat.testBit x.toNat 31 = false
      exact Nat.testBit_lt_two_pow hx
    simp [hi32, hmsb]

private theorem layI2L_getLsbD_false_of_ge {x : UInt32} {w : Nat}
    (hw : w ≤ 31) (hx : x.toNat < 2 ^ w) (i : Nat) (hi : w ≤ i) :
    (layI2L x).toBitVec.getLsbD i = false := by
  have hx31 : x.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hw)
  rw [layI2L_getLsbD_of_lt31 x hx31 i]
  have hf : x.toBitVec.getLsbD i = false := by
    change Nat.testBit x.toNat i = false
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  rw [hf, Bool.and_false]

private theorem layEncodeMaxBound_infinity : layEncodeMaxBound layInfinity = 0 := by decide

private theorem layEncodeMaxBound_finite {m : UInt32} (hm : m.toNat < 2 ^ 31 - 1) :
    layEncodeMaxBound m = m + 1 := by
  unfold layEncodeMaxBound
  dsimp only
  have ht_lt : (m + 1).toNat < 2 ^ 31 := by
    change (m.toNat + 1) % 2 ^ 32 < 2 ^ 31
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsh : UInt32.ofBitVec ((m + 1).toBitVec.sshiftRight 31) = 0 := by
    apply UInt32.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    rw [UInt32.toBitVec_zero, BitVec.getLsbD_zero]
    change ((m + 1).toBitVec.sshiftRight 31).getLsbD i = false
    rw [BitVec.getLsbD_sshiftRight]
    have hmsb : (m + 1).toBitVec.msb = false := by
      rw [BitVec.msb_eq_getLsbD_last]
      change Nat.testBit (m + 1).toNat 31 = false
      exact Nat.testBit_lt_two_pow ht_lt
    by_cases hlt : 31 + i < 32
    · have hi0 : i = 0 := by omega
      subst hi0
      change Nat.testBit (m + 1).toNat 31 = false
      exact Nat.testBit_lt_two_pow ht_lt
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
      simp only [hmsb, Bool.and_false]
  rw [hsh]
  have hmask : (0 : UInt32) ^^^ 4294967295 = 4294967295 := by decide
  rw [hmask]
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi32
  rw [UInt32.toBitVec_and, BitVec.getLsbD_and]
  have hall : ∀ k : Fin 32, (4294967295 : UInt32).toBitVec.getLsbD k.val = true := by decide
  rw [hall ⟨i, hi32⟩, Bool.and_true]

private theorem lay_mask_getLsbD {w : Nat} (mask : UInt32)
    (hmask : mask.toNat = 2 ^ w - 1) (_hw : w ≤ 31) (i : Nat) :
    mask.toBitVec.getLsbD i = decide (i < w) := by
  change Nat.testBit mask.toNat i = decide (i < w)
  rw [hmask]
  by_cases hi : i < w
  · simp only [hi, decide_true]
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hpow : 2 ^ w = 2 ^ i * 2 ^ (w - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by decide)
    have hpos_d : 2 ≤ 2 ^ (w - i) := by
      obtain ⟨d, hd⟩ : ∃ d, w - i = d + 1 := ⟨w - i - 1, by omega⟩
      rw [hd, Nat.pow_succ]
      have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
      omega
    have hdiv : (2 ^ w - 1) / 2 ^ i = 2 ^ (w - i) - 1 := by
      rw [hpow]
      have hmul : 2 ^ i * 2 ^ (w - i) - 1 = (2 ^ (w - i) - 1) * 2 ^ i + (2 ^ i - 1) := by
        have h1 := Nat.sub_mul (2 ^ (w - i)) 1 (2 ^ i)
        rw [Nat.one_mul] at h1
        rw [h1, Nat.mul_comm (2 ^ i) (2 ^ (w - i))]
        have hle : 2 ^ i ≤ 2 ^ (w - i) * 2 ^ i := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hmul, Nat.add_comm, Nat.add_mul_div_right _ _ hpos_i,
        Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hdiv]
    obtain ⟨d, hd⟩ : ∃ d, w - i = d + 1 := ⟨w - i - 1, by omega⟩
    rw [hd, Nat.pow_succ]
    have : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    omega
  · simp only [hi, decide_false]
    have h1 : 2 ^ w - 1 < 2 ^ w := by have := Nat.one_le_pow w 2 (by decide); omega
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Generic bit-packing extraction for all 4 valid Compose `Constraints` focus layouts. -/
private theorem lay_pack_unpack_fields
    (fi wb : Nat) (hfi : fi < 4) (hwb1 : 13 ≤ wb) (hwb2 : wb ≤ 18)
    (minW maxWEnc minH maxHEnc maskW maskH : UInt32)
    (hminW : minW.toNat < 2 ^ wb) (hmaxW : maxWEnc.toNat < 2 ^ wb)
    (hminH : minH.toNat < 2 ^ (31 - wb)) (hmaxH : maxHEnc.toNat < 2 ^ (31 - wb))
    (hmaskW : maskW.toNat = 2 ^ wb - 1) (hmaskH : maskH.toNat = 2 ^ (31 - wb) - 1) :
    let raw : UInt64 :=
      layI2L (UInt32.ofNat fi) |||
      (layI2L minW <<< UInt64.ofNat 2) |||
      (layI2L maxWEnc <<< UInt64.ofNat 33) |||
      (layI2L minH <<< UInt64.ofNat (2 + wb)) |||
      (layI2L maxHEnc <<< UInt64.ofNat (33 + wb))
    layFocusIndex raw = UInt32.ofNat fi ∧
    ((raw >>> UInt64.ofNat 2).toUInt32 &&& maskW) = minW ∧
    ((raw >>> UInt64.ofNat 33).toUInt32 &&& maskW) = maxWEnc ∧
    ((raw >>> UInt64.ofNat (2 + wb)).toUInt32 &&& maskH) = minH ∧
    ((raw >>> UInt64.ofNat (33 + wb)).toUInt32 &&& maskH) = maxHEnc := by
  intro raw
  have hfi_toNat : (UInt32.ofNat fi).toNat = fi := Jvm.ui32_ofNat_toNat_of_lt fi (by omega)
  have hfi_lt : (UInt32.ofNat fi).toNat < 2 ^ 2 := by rw [hfi_toNat]; omega
  have hfi_lt31 : (UInt32.ofNat fi).toNat < 2 ^ 31 := by omega
  have hminW31 : minW.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hminW (Nat.pow_le_pow_right (by decide) (by omega))
  have hmaxW31 : maxWEnc.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hmaxW (Nat.pow_le_pow_right (by decide) (by omega))
  have hminH31 : minH.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hminH (Nat.pow_le_pow_right (by decide) (by omega))
  have hmaxH31 : maxHEnc.toNat < 2 ^ 31 :=
    Nat.lt_of_lt_of_le hmaxH (Nat.pow_le_pow_right (by decide) (by omega))
  have hraw_bit : ∀ j : Nat, raw.toBitVec.getLsbD j =
      ((layI2L (UInt32.ofNat fi)).toBitVec.getLsbD j ||
       (decide (2 ≤ j) && decide (j < 64) && (layI2L minW).toBitVec.getLsbD (j - 2)) ||
       (decide (33 ≤ j) && decide (j < 64) && (layI2L maxWEnc).toBitVec.getLsbD (j - 33)) ||
       (decide (2 + wb ≤ j) && decide (j < 64) && (layI2L minH).toBitVec.getLsbD (j - (2 + wb))) ||
       (decide (33 + wb ≤ j) && decide (j < 64) && (layI2L maxHEnc).toBitVec.getLsbD (j - (33 + wb)))) := by
    intro j
    dsimp only [raw]
    simp only [UInt64.toBitVec_or, BitVec.getLsbD_or]
    rw [u64_shl_getLsbD _ 2 (by omega), u64_shl_getLsbD _ 33 (by omega),
      u64_shl_getLsbD _ (2 + wb) (by omega), u64_shl_getLsbD _ (33 + wb) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold layFocusIndex
    apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi32
    rw [u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth, UInt64.toBitVec_and, BitVec.getLsbD_and, hraw_bit]
    have h3 : (3 : UInt64).toBitVec.getLsbD i = decide (i < 2) := by
      change Nat.testBit 3 i = decide (i < 2)
      match i with
      | 0 | 1 => decide
      | n + 2 =>
        simp only [show ¬ (n + 2 < 2) by omega, decide_false]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 3 < 2 ^ 2 by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h3]
    by_cases hi : i < 2
    · rw [layI2L_getLsbD_of_lt31 _ hfi_lt31]
      simp [hi, hi32, show ¬ (2 ≤ i) by omega, show ¬ (33 ≤ i) by omega,
        show ¬ (2 + wb ≤ i) by omega, show ¬ (33 + wb ≤ i) by omega]
    · have hf : (UInt32.ofNat fi).toBitVec.getLsbD i = false := by
        change Nat.testBit (UInt32.ofNat fi).toNat i = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hfi_lt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp [hi]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi32
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth,
      u64_shr_getLsbD _ 2 (by omega), hraw_bit, lay_mask_getLsbD maskW hmaskW (by omega)]
    by_cases hi : i < wb
    · rw [layI2L_getLsbD_false_of_ge (by omega) hfi_lt (2 + i) (by omega),
        show 2 + i - 2 = i by omega, layI2L_getLsbD_of_lt31 minW hminW31 i]
      simp [hi, hi32, show 2 + i < 64 by omega, show ¬ (33 ≤ 2 + i) by omega,
        show ¬ (2 + wb ≤ 2 + i) by omega, show ¬ (33 + wb ≤ 2 + i) by omega]
    · have hf : minW.toBitVec.getLsbD i = false := by
        change Nat.testBit minW.toNat i = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hminW (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp [hi]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi32
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth,
      u64_shr_getLsbD _ 33 (by omega), hraw_bit, lay_mask_getLsbD maskW hmaskW (by omega)]
    by_cases hi : i < wb
    · rw [layI2L_getLsbD_false_of_ge (by omega) hfi_lt (33 + i) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hminW (33 + i - 2) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hminH (33 + i - (2 + wb)) (by omega),
        show 33 + i - 33 = i by omega, layI2L_getLsbD_of_lt31 maxWEnc hmaxW31 i]
      simp [hi, hi32, show 33 + i < 64 by omega, show 2 ≤ 33 + i by omega,
        show 2 + wb ≤ 33 + i by omega, show ¬ (33 + wb ≤ 33 + i) by omega]
    · have hf : maxWEnc.toBitVec.getLsbD i = false := by
        change Nat.testBit maxWEnc.toNat i = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmaxW (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp [hi]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi32
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth,
      u64_shr_getLsbD _ (2 + wb) (by omega), hraw_bit, lay_mask_getLsbD maskH hmaskH (by omega)]
    by_cases hi : i < 31 - wb
    · rw [layI2L_getLsbD_false_of_ge (by omega) hfi_lt (2 + wb + i) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hminW (2 + wb + i - 2) (by omega),
        show 2 + wb + i - (2 + wb) = i by omega, layI2L_getLsbD_of_lt31 minH hminH31 i]
      simp [hi, hi32, show 2 + wb + i < 64 by omega, show 2 ≤ 2 + wb + i by omega,
        show ¬ (33 ≤ 2 + wb + i) by omega, show ¬ (33 + wb ≤ 2 + wb + i) by omega]
    · have hf : minH.toBitVec.getLsbD i = false := by
        change Nat.testBit minH.toNat i = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hminH (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp [hi]
  · apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro i hi32
    rw [UInt32.toBitVec_and, BitVec.getLsbD_and, u64_toUInt32_toBitVec, BitVec.getLsbD_setWidth,
      u64_shr_getLsbD _ (33 + wb) (by omega), hraw_bit, lay_mask_getLsbD maskH hmaskH (by omega)]
    by_cases hi : i < 31 - wb
    · rw [layI2L_getLsbD_false_of_ge (by omega) hfi_lt (33 + wb + i) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hminW (33 + wb + i - 2) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hmaxW (33 + wb + i - 33) (by omega),
        layI2L_getLsbD_false_of_ge (by omega) hminH (33 + wb + i - (2 + wb)) (by omega),
        show 33 + wb + i - (33 + wb) = i by omega, layI2L_getLsbD_of_lt31 maxHEnc hmaxH31 i]
      simp [hi, hi32, show 33 + wb + i < 64 by omega, show 2 ≤ 33 + wb + i by omega,
        show 33 ≤ 33 + wb + i by omega, show 2 + wb ≤ 33 + wb + i by omega]
    · have hf : maxHEnc.toBitVec.getLsbD i = false := by
        change Nat.testBit maxHEnc.toNat i = false
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hmaxH (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hf]; simp [hi]

private theorem layBitsNeedForSize_spec (x : UInt32) (hx : x.toNat < 2 ^ 31) :
    (layBitsNeedForSize x = 13 ∧ x.toNat < 8191) ∨
    (layBitsNeedForSize x = 15 ∧ 8191 ≤ x.toNat ∧ x.toNat < 32767) ∨
    (layBitsNeedForSize x = 16 ∧ 32767 ≤ x.toNat ∧ x.toNat < 65535) ∨
    (layBitsNeedForSize x = 18 ∧ 65535 ≤ x.toNat ∧ x.toNat < 262143) ∨
    (layBitsNeedForSize x = 255 ∧ 262143 ≤ x.toNat) := by
  unfold layBitsNeedForSize
  have hlt_iff : ∀ (k : UInt32), k.toNat < 2 ^ 31 → (x.toBitVec.slt k.toBitVec = true ↔ x.toNat < k.toNat) := by
    intro k hk
    rw [lay_slt_iff_toInt, Jvm.u32_toInt_eq_toNat hx, Jvm.u32_toInt_eq_toNat hk]
    omega
  by_cases h1 : x.toNat < 8191
  · left; exact ⟨by rw [(hlt_iff 8191 (by decide)).mpr h1]; rfl, h1⟩
  · have h1f : x.toBitVec.slt (8191 : UInt32).toBitVec = false :=
      Bool.eq_false_iff.mpr fun ht => h1 ((hlt_iff 8191 (by decide)).mp ht)
    by_cases h2 : x.toNat < 32767
    · right; left; exact ⟨by rw [h1f, (hlt_iff 32767 (by decide)).mpr h2]; rfl, by omega, h2⟩
    · have h2f : x.toBitVec.slt (32767 : UInt32).toBitVec = false :=
        Bool.eq_false_iff.mpr fun ht => h2 ((hlt_iff 32767 (by decide)).mp ht)
      by_cases h3 : x.toNat < 65535
      · right; right; left; exact ⟨by rw [h1f, h2f, (hlt_iff 65535 (by decide)).mpr h3]; rfl, by omega, h3⟩
      · have h3f : x.toBitVec.slt (65535 : UInt32).toBitVec = false :=
          Bool.eq_false_iff.mpr fun ht => h3 ((hlt_iff 65535 (by decide)).mp ht)
        by_cases h4 : x.toNat < 262143
        · right; right; right; left; exact ⟨by rw [h1f, h2f, h3f, (hlt_iff 262143 (by decide)).mpr h4]; rfl, by omega, h4⟩
        · have h4f : x.toBitVec.slt (262143 : UInt32).toBitVec = false :=
            Bool.eq_false_iff.mpr fun ht => h4 ((hlt_iff 262143 (by decide)).mp ht)
          right; right; right; right; exact ⟨by rw [h1f, h2f, h3f, h4f]; rfl, by omega⟩

private theorem layEncodeMaxBound_decode (m : UInt32) (wb : Nat) (hwb : wb ≤ 18)
    (hm_lt : (if m == layInfinity then 0 else m.toNat) < 2 ^ wb - 1) :
    (layEncodeMaxBound m).toNat < 2 ^ wb ∧
    (if layEncodeMaxBound m == 0 then layInfinity else layEncodeMaxBound m - 1) = m := by
  by_cases hinf : m == layInfinity
  · have hm_eq : m = layInfinity := eq_of_beq hinf
    subst hm_eq
    rw [layEncodeMaxBound_infinity]
    exact ⟨Nat.pow_pos (by decide), by decide⟩
  · simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hm_lt
    have hpow_le : 2 ^ wb ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hwb
    have hm_lt_inf : m.toNat < 2 ^ 31 - 1 := by omega
    rw [layEncodeMaxBound_finite hm_lt_inf]
    have hadd_nat : (m + 1).toNat = m.toNat + 1 := by
      change (m.toNat + 1) % 2 ^ 32 = m.toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    have hne0 : ((m + 1) == 0) = false := by
      simp only [beq_eq_false_iff_ne]
      intro h0; have := congrArg UInt32.toNat h0; rw [hadd_nat] at this; change m.toNat + 1 = 0 at this; omega
    have hsub : m + 1 - 1 = m := by
      apply UInt32.toBitVec_inj.mp
      simp
    exact ⟨by rw [hadd_nat]; omega, by simp [hne0, hsub]⟩

private theorem layConstraints_roundtrip_wb
    (minW maxW minH maxH : UInt32) (wb fi : Nat)
    (hwb_eq : layBitsNeedForSize (if maxW == layInfinity then minW else maxW) = UInt32.ofNat wb)
    (hfi_eq_nat : layBitOffsetToIndex (UInt32.ofNat wb - 13) = UInt32.ofNat fi)
    (hidx_rt : layIndexToBitOffset (UInt32.ofNat fi) = UInt32.ofNat wb - 13)
    (hminHOff : (layMinHeightOffsets (UInt32.ofNat wb - 13) &&& 63).toUInt64 = UInt64.ofNat (2 + wb))
    (hmaxHOff : ((layMinHeightOffsets (UInt32.ofNat wb - 13) + 31) &&& 63).toUInt64 = UInt64.ofNat (33 + wb))
    (hmaskW : (layWidthMask (UInt32.ofNat wb - 13)).toNat = 2 ^ wb - 1)
    (hmaskH : (layHeightMask (UInt32.ofNat wb - 13)).toNat = 2 ^ (31 - wb) - 1)
    (hfi : fi < 4) (hwb1 : 13 ≤ wb) (hwb2 : wb ≤ 18)
    (hminW : minW.toNat < 2 ^ wb)
    (hmaxW_b : (if maxW == layInfinity then 0 else maxW.toNat) < 2 ^ wb - 1)
    (hminH : minH.toNat < 2 ^ (31 - wb))
    (hmaxH_b : (if maxH == layInfinity then 0 else maxH.toNat) < 2 ^ (31 - wb) - 1) :
    let c := layConstraints minW maxW minH maxH
    layGetMinWidth c = minW ∧
    layGetMaxWidth c = maxW ∧
    layGetMinHeight c = minH ∧
    layGetMaxHeight c = maxH := by
  obtain ⟨hmaxW_enc_lt, hmaxW_dec⟩ := layEncodeMaxBound_decode maxW wb hwb2 hmaxW_b
  obtain ⟨hmaxH_enc_lt, hmaxH_dec⟩ := layEncodeMaxBound_decode maxH (31 - wb) (by omega) hmaxH_b
  have hpack := lay_pack_unpack_fields fi wb hfi hwb1 hwb2
    minW (layEncodeMaxBound maxW) minH (layEncodeMaxBound maxH)
    (layWidthMask (UInt32.ofNat wb - 13)) (layHeightMask (UInt32.ofNat wb - 13))
    hminW hmaxW_enc_lt hminH hmaxH_enc_lt hmaskW hmaskH
  dsimp only at hpack
  obtain ⟨hfi_res, hminW_res, hmaxW_res, hminH_res, hmaxH_res⟩ := hpack
  have hc_eq : layConstraints minW maxW minH maxH =
      layI2L (UInt32.ofNat fi) |||
      (layI2L minW <<< UInt64.ofNat 2) |||
      (layI2L (layEncodeMaxBound maxW) <<< UInt64.ofNat 33) |||
      (layI2L minH <<< UInt64.ofNat (2 + wb)) |||
      (layI2L (layEncodeMaxBound maxH) <<< UInt64.ofNat (33 + wb)) := by
    unfold layConstraints layCreateConstraintsRaw
    dsimp only
    rw [hwb_eq, hfi_eq_nat, hminHOff, hmaxHOff]
    rfl
  dsimp only
  rw [hc_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold layGetMinWidth layWidthMaskOf layBitOffsetOf
    rw [hfi_res, hidx_rt]; exact hminW_res
  · unfold layGetMaxWidth layGetMaxWidthEnc layWidthMaskOf layBitOffsetOf
    rw [hfi_res, hidx_rt]; dsimp only
    change (if (((_ >>> UInt64.ofNat 33).toUInt32 &&& _) == 0) = true then layInfinity else ((_ >>> UInt64.ofNat 33).toUInt32 &&& _) - 1) = maxW
    rw [hmaxW_res]; exact hmaxW_dec
  · unfold layGetMinHeight layHeightMaskOf layMinHeightOffsetOf layBitOffsetOf
    rw [hfi_res, hidx_rt, hminHOff]; exact hminH_res
  · unfold layGetMaxHeight layGetMaxHeightEnc layHeightMaskOf layMaxHeightOffsetOf layMinHeightOffsetOf layBitOffsetOf
    rw [hfi_res, hidx_rt, hmaxHOff]; dsimp only; rw [hmaxH_res]; exact hmaxH_dec

/-- Exact round-trip extraction theorem for `layConstraints` under valid bounds and Compose's 31-bit budget. -/
theorem layConstraints_roundtrip (minW maxW minH maxH : UInt32)
    (hValid : layValidBounds minW maxW minH maxH = true)
    (hBudget : layConstraintsFitsBudget minW maxW minH maxH = true) :
    let c := layConstraints minW maxW minH maxH
    layGetMinWidth c = minW ∧
    layGetMaxWidth c = maxW ∧
    layGetMinHeight c = minH ∧
    layGetMaxHeight c = maxH := by
  unfold layValidBounds at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid
  obtain ⟨⟨⟨hWle, hHle⟩, hW0⟩, hH0⟩ := hValid
  have hminW_lt31 : minW.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at hW0; omega
  have hminH_lt31 : minH.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at hH0; omega
  have hmaxW_lt31 : maxW.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at hWle
    have := Jvm.u32_toInt_eq_toNat hminW_lt31; omega
  have hmaxH_lt31 : maxH.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at hHle
    have := Jvm.u32_toInt_eq_toNat hminH_lt31; omega
  have hminW_le_maxW : minW.toNat ≤ maxW.toNat := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
      Jvm.u32_toInt_eq_toNat hmaxW_lt31, Jvm.u32_toInt_eq_toNat hminW_lt31] at hWle; omega
  have hminH_le_maxH : minH.toNat ≤ maxH.toNat := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
      Jvm.u32_toInt_eq_toNat hmaxH_lt31, Jvm.u32_toInt_eq_toNat hminH_lt31] at hHle; omega
  let wVal := if maxW == layInfinity then minW else maxW
  let hVal := if maxH == layInfinity then minH else maxH
  have hwVal_lt31 : wVal.toNat < 2 ^ 31 := by dsimp only [wVal]; split <;> assumption
  have hhVal_lt31 : hVal.toNat < 2 ^ 31 := by dsimp only [hVal]; split <;> assumption
  have hminW_le_wVal : minW.toNat ≤ wVal.toNat := by dsimp only [wVal]; split <;> omega
  have hminH_le_hVal : minH.toNat ≤ hVal.toNat := by dsimp only [hVal]; split <;> omega
  have hbud : (layBitsNeedForSize wVal + layBitsNeedForSize hVal).toBitVec.sle (31 : UInt32).toBitVec = true := hBudget
  rcases layBitsNeedForSize_spec wVal hwVal_lt31 with ⟨hwb, hwlt⟩ | ⟨hwb, _, hwlt⟩ | ⟨hwb, _, hwlt⟩ | ⟨hwb, _, hwlt⟩ | ⟨hwb, _⟩ <;>
  rcases layBitsNeedForSize_spec hVal hhVal_lt31 with ⟨hhb, hhlt⟩ | ⟨hhb, _, hhlt⟩ | ⟨hhb, _, hhlt⟩ | ⟨hhb, _, hhlt⟩ | ⟨hhb, _⟩ <;>
  (rw [hwb, hhb] at hbud; try (exfalso; revert hbud; decide))
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 13 0 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 13 0 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 13 0 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 13 0 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 15 1 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 15 1 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 15 1 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 16 2 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 16 2 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)
  · exact layConstraints_roundtrip_wb minW maxW minH maxH 18 3 hwb rfl rfl rfl rfl (by decide) (by decide)
      (by omega) (by omega) (by omega) (by omega)
      (by dsimp only [wVal] at hwlt; split at hwlt <;> rename_i h <;> simp [h] <;> omega) (by omega)
      (by dsimp only [hVal] at hhlt; split at hhlt <;> rename_i h <;> simp [h] <;> omega)

private theorem layBitsNeedForSize_mono {a b : UInt32}
    (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) (hle : a.toNat ≤ b.toNat) :
    (layBitsNeedForSize a).toNat ≤ (layBitsNeedForSize b).toNat := by
  rcases layBitsNeedForSize_spec a ha with ⟨ha1, ha2⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2, ha3⟩ | ⟨ha1, ha2⟩ <;>
  rcases layBitsNeedForSize_spec b hb with ⟨hb1, hb2⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2, hb3⟩ | ⟨hb1, hb2⟩ <;>
  rw [ha1, hb1] <;> (try decide) <;> omega

theorem layConstraintsFitsBudget_mono
    {minW1 maxW1 minH1 maxH1 minW2 maxW2 minH2 maxH2 : UInt32}
    (hbud : layConstraintsFitsBudget minW2 maxW2 minH2 maxH2 = true)
    (hW1 : (if maxW1 == layInfinity then minW1 else maxW1).toNat ≤
           (if maxW2 == layInfinity then minW2 else maxW2).toNat)
    (hH1 : (if maxH1 == layInfinity then minH1 else maxH1).toNat ≤
           (if maxH2 == layInfinity then minH2 else maxH2).toNat)
    (hW2 : (if maxW2 == layInfinity then minW2 else maxW2).toNat < 2 ^ 31)
    (hH2 : (if maxH2 == layInfinity then minH2 else maxH2).toNat < 2 ^ 31) :
    layConstraintsFitsBudget minW1 maxW1 minH1 maxH1 = true := by
  unfold layConstraintsFitsBudget at hbud ⊢
  dsimp only at hbud ⊢
  have hbw := layBitsNeedForSize_mono (Nat.lt_of_le_of_lt hW1 hW2) hW2 hW1
  have hbh := layBitsNeedForSize_mono (Nat.lt_of_le_of_lt hH1 hH2) hH2 hH1
  have hle_sum : ∀ (x y : UInt32), (x.toNat ≤ 255) → (y.toNat ≤ 255) →
      ((x + y).toBitVec.sle (31 : UInt32).toBitVec = true ↔ x.toNat + y.toNat ≤ 31) := by
    intro x y hx hy
    have hsum_nat : (x + y).toNat = x.toNat + y.toNat := by
      change (x.toNat + y.toNat) % 2 ^ 32 = x.toNat + y.toNat
      exact Nat.mod_eq_of_lt (by omega)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by rw [hsum_nat]; omega), hsum_nat]
    have h31 : (31 : UInt32).toBitVec.toInt = 31 := by decide
    rw [h31]; omega
  have hbits_le255 : ∀ z : UInt32, z.toNat < 2 ^ 31 → (layBitsNeedForSize z).toNat ≤ 255 := by
    intro z hz
    rcases layBitsNeedForSize_spec z hz with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  rw [hle_sum _ _ (hbits_le255 _ (Nat.lt_of_le_of_lt hW1 hW2)) (hbits_le255 _ (Nat.lt_of_le_of_lt hH1 hH2))]
  rw [hle_sum _ _ (hbits_le255 _ hW2) (hbits_le255 _ hH2)] at hbud
  omega

/-- Valid Compose constraints predicate: `0 ≤ minW ≤ maxW`, `0 ≤ minH ≤ maxH`, and fits 31-bit budget. -/
def layIsValidConstraints (c : UInt64) : Prop :=
  layValidBounds (layGetMinWidth c) (layGetMaxWidth c) (layGetMinHeight c) (layGetMaxHeight c) = true ∧
  layConstraintsFitsBudget (layGetMinWidth c) (layGetMaxWidth c) (layGetMinHeight c) (layGetMaxHeight c) = true

theorem layConstraints?_of_subrange_row (mainMax crossMax r : UInt32)
    (hValid : layValidBounds 0 mainMax 0 crossMax = true)
    (hBudget : layConstraintsFitsBudget 0 mainMax 0 crossMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hr : r.toNat ≤ mainMax.toNat) :
    layConstraints? 0 r 0 crossMax = some (layConstraints 0 r 0 crossMax) := by
  have hrLt : r.toNat < 2 ^ 31 := by omega
  have hrFin : (r == layInfinity) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have hinf : mainMax.toNat < 2147483647 := by
      have hne : mainMax ≠ layInfinity := by intro h; rw [h] at hFinMain; exact absurd hFinMain (by decide)
      have hne_nat : mainMax.toNat ≠ layInfinity.toNat := fun hn => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      change mainMax.toNat ≠ 2147483647 at hne_nat
      omega
    have := congrArg UInt32.toNat heq
    change r.toNat = 2147483647 at this
    omega
  have hvr : layValidBounds 0 r 0 crossMax = true := by
    unfold layValidBounds at hValid ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid ⊢
    refine ⟨⟨⟨?_, hValid.1.1.2⟩, hValid.1.2⟩, hValid.2⟩
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, Jvm.u32_toInt_eq_toNat hrLt]
    simp only [UInt32.toBitVec_zero, BitVec.toInt_zero]; omega
  have hbr : layConstraintsFitsBudget 0 r 0 crossMax = true := by
    refine layConstraintsFitsBudget_mono hBudget ?_ ?_ ?_ ?_
    · simp [hFinMain, hrFin, hr]
    · exact Nat.le_refl _
    · simp [hFinMain, hMainLt]
    · split
      · decide
      · exact hCrossLt
  unfold layConstraints? layConstraints
  simp [hvr, hbr]

theorem layConstraints?_of_subrange_col (mainMax crossMax r : UInt32)
    (hValid : layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hr : r.toNat ≤ mainMax.toNat) :
    layConstraints? 0 crossMax 0 r = some (layConstraints 0 crossMax 0 r) := by
  have hrLt : r.toNat < 2 ^ 31 := by omega
  have hrFin : (r == layInfinity) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have hinf : mainMax.toNat < 2147483647 := by
      have hne : mainMax ≠ layInfinity := by intro h; rw [h] at hFinMain; exact absurd hFinMain (by decide)
      have hne_nat : mainMax.toNat ≠ layInfinity.toNat := fun hn => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      change mainMax.toNat ≠ 2147483647 at hne_nat
      omega
    have := congrArg UInt32.toNat heq
    change r.toNat = 2147483647 at this
    omega
  have hvr : layValidBounds 0 crossMax 0 r = true := by
    unfold layValidBounds at hValid ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid ⊢
    refine ⟨⟨⟨hValid.1.1.1, ?_⟩, hValid.1.2⟩, hValid.2⟩
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, Jvm.u32_toInt_eq_toNat hrLt]
    simp only [UInt32.toBitVec_zero, BitVec.toInt_zero]; omega
  have hbr : layConstraintsFitsBudget 0 crossMax 0 r = true := by
    refine layConstraintsFitsBudget_mono hBudget ?_ ?_ ?_ ?_
    · exact Nat.le_refl _
    · simp [hFinMain, hrFin, hr]
    · split
      · decide
      · exact hCrossLt
    · simp [hFinMain, hMainLt]
  unfold layConstraints? layConstraints
  simp [hvr, hbr]

end PureBoundsLemmas

/-! ## Section 2: Universal $N$-Child `BoxMeasurePolicy.measure` & `measure$lambda$4` -/

section BoxUniversalNChildren

/-- Child measurement constraints passed by `BoxMeasurePolicy.measure`. -/
def layBoxChildC (c : UInt64) (propMin : Bool) : UInt64 :=
  if propMin then c else layClearMinConstraints c

/-- Measured width of a child under `BoxMeasurePolicy`'s child constraints. -/
def layBoxChildW (c : UInt64) (propMin : Bool) (ch : LayChildSpec) : UInt32 :=
  layConstrainWidth (layBoxChildC c propMin) ch.width

/-- Measured height of a child under `BoxMeasurePolicy`'s child constraints. -/
def layBoxChildH (c : UInt64) (propMin : Bool) (ch : LayChildSpec) : UInt32 :=
  layConstrainHeight (layBoxChildC c propMin) ch.height

/-- Placeable produced by measuring `ch` under `childC`. -/
def layBoxMeasuredPlaceable (childC : UInt64) (ch : LayChildSpec) : LayVal :=
  .ext (.placeable ch.id (layConstrainWidth childC ch.width)
    (layConstrainHeight childC ch.height) ch.parentData?)

/-- Exact universal width computed by `BoxMeasurePolicy.measure` for `N` normal children. -/
def layBoxWidthSpec (c : UInt64) (propMin : Bool) (children : List LayChildSpec) : UInt32 :=
  layFoldMax (layBoxChildW c propMin) (layGetMinWidth c) children

/-- Exact universal height computed by `BoxMeasurePolicy.measure` for `N` normal children. -/
def layBoxHeightSpec (c : UInt64) (propMin : Bool) (children : List LayChildSpec) : UInt32 :=
  layFoldMax (layBoxChildH c propMin) (layGetMinHeight c) children

/-- Pure bounds on `layBoxWidthSpec`:
`minWidth ≤ₛ boxWidth ≤ₛ maxWidth`, and every child's measured width is `≤ₛ boxWidth`. -/
theorem layBoxWidthSpec_bounds (c : UInt64) (propMin : Bool) (children : List LayChildSpec)
    (hValidW : (layGetMinWidth c).toBitVec.sle (layGetMaxWidth c).toBitVec = true) :
    (layGetMinWidth c).toBitVec.sle (layBoxWidthSpec c propMin children).toBitVec = true ∧
    (layBoxWidthSpec c propMin children).toBitVec.sle (layGetMaxWidth c).toBitVec = true ∧
    (∀ ch ∈ children,
      (layBoxChildW c propMin ch).toBitVec.sle
        (layBoxWidthSpec c propMin children).toBitVec = true) := by
  have hmaxEq : layGetMaxWidth (layBoxChildC c propMin) = layGetMaxWidth c := by
    cases propMin
    · exact layGetMaxWidth_layClearMinConstraints c
    · rfl
  have hall : ∀ ch ∈ children, (layBoxChildW c propMin ch).toBitVec.sle (layGetMaxWidth c).toBitVec = true := by
    intro ch _
    unfold layBoxChildW
    rw [← hmaxEq]
    exact layConstrainWidth_le_max (layBoxChildC c propMin) ch.width
  exact ⟨layFoldMax_ge_init (layBoxChildW c propMin) children (layGetMinWidth c),
    layFoldMax_le_of_all_le (layBoxChildW c propMin) children (layGetMinWidth c) (layGetMaxWidth c) hValidW hall,
    fun _ hmem => layFoldMax_ge_mem (layBoxChildW c propMin) children (layGetMinWidth c) hmem⟩

/-- Pure bounds on `layBoxHeightSpec`:
`minHeight ≤ₛ boxHeight ≤ₛ maxHeight`, and every child's measured height is `≤ₛ boxHeight`. -/
theorem layBoxHeightSpec_bounds (c : UInt64) (propMin : Bool) (children : List LayChildSpec)
    (hValidH : (layGetMinHeight c).toBitVec.sle (layGetMaxHeight c).toBitVec = true) :
    (layGetMinHeight c).toBitVec.sle (layBoxHeightSpec c propMin children).toBitVec = true ∧
    (layBoxHeightSpec c propMin children).toBitVec.sle (layGetMaxHeight c).toBitVec = true ∧
    (∀ ch ∈ children,
      (layBoxChildH c propMin ch).toBitVec.sle
        (layBoxHeightSpec c propMin children).toBitVec = true) := by
  have hmaxEq : layGetMaxHeight (layBoxChildC c propMin) = layGetMaxHeight c := by
    cases propMin
    · exact layGetMaxHeight_layClearMinConstraints c
    · rfl
  have hall : ∀ ch ∈ children, (layBoxChildH c propMin ch).toBitVec.sle (layGetMaxHeight c).toBitVec = true := by
    intro ch _
    unfold layBoxChildH
    rw [← hmaxEq]
    exact layConstrainHeight_le_max (layBoxChildC c propMin) ch.height
  exact ⟨layFoldMax_ge_init (layBoxChildH c propMin) children (layGetMinHeight c),
    layFoldMax_le_of_all_le (layBoxChildH c propMin) children (layGetMinHeight c) (layGetMaxHeight c) hValidH hall,
    fun _ hmem => layFoldMax_ge_mem (layBoxChildH c propMin) children (layGetMinHeight c) hmem⟩

/-! ### Reusable `runJvmResFast` Step Helpers for Inductive Loop Proofs -/

local instance : Jvm.HasDefaultIsZero layHooks := ⟨rfl⟩

private theorem univ_if_icmpge_branch {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem univ_if_icmpge_fall {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem univ_if_icmpne_branch {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = false) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem univ_step_aastore_placeable {f pc addr : Nat} {prog rest : List JvmInstr}
    {idx : UInt32} {pid : Nat} {w h : UInt32} {pd? : Option LayParentData}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    {elems : Array LayVal}
    (hget : jh.get? addr = some (.objArray "androidx/compose/ui/layout/Placeable" elems))
    (hslt : idx.toBitVec.slt 0#32 = false) (hlt : idx.toNat < elems.size) :
    Jvm.runJvmResFast layHooks (f + 1) prog pc (.aastore :: rest)
        ⟨pc, .ext (.placeable pid w h pd?) :: .i32 idx :: .heapRef addr :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f prog (pc + 1) rest
        ⟨pc + 1, srest, locs,
          jh.set addr (.objArray "androidx/compose/ui/layout/Placeable"
            (elems.set idx.toNat (.ext (.placeable pid w h pd?)) hlt)), hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp)
    (Jvm.stepInstr_aastore layHooks (v := .ext (.placeable pid w h pd?)) rfl hget hslt hlt) rfl

private theorem univ_step_list_get {f pc : Nat} {prog rest : List JvmInstr}
    {items : List LayChildSpec} {idx : UInt32} {ch : LayChildSpec}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (hget : items[idx.toNat]? = some ch) :
    Jvm.runJvmResFast layHooks (f + 1) prog pc
        (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;" :: rest)
        ⟨pc, .i32 idx :: .ext (.measurableList items) :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f prog (pc + 1) rest
        ⟨pc + 1, .ext (.measurable ch) :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) ?_ rfl
  change (match items[idx.toNat]? with
    | some c => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.ext (LayExt.measurable c) :: srest) locs jh hp))
    | none => Sum.inr none) = _
  rw [hget]

private theorem univ_u32_ofNat_add_one (i : Nat) :
    UInt32.ofNat i + (1 : Int32).toUInt32 = UInt32.ofNat (i + 1) := by
  change UInt32.ofNat i + 1 = UInt32.ofNat (i + 1)
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  change (i % 2 ^ 32 + 1) % 2 ^ 32 = (i + 1) % 2 ^ 32
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem univ_sle_false_of_lt {i n : Nat} (hlt : i < n) (hn : n < 2 ^ 31) :
    (UInt32.ofNat n).toBitVec.sle (UInt32.ofNat i).toBitVec = false := by
  have hi31 : i < 2 ^ 31 := by omega
  rw [BitVec.sle_eq_decide]
  have h1 : (UInt32.ofNat i).toBitVec.toInt = (i : Int) := by
    rw [Jvm.u32_toInt_eq_toNat (by rw [Jvm.ui32_ofNat_toNat_of_lt _ hi31]; exact hi31),
      Jvm.ui32_ofNat_toNat_of_lt _ hi31]
  have h2 : (UInt32.ofNat n).toBitVec.toInt = (n : Int) := by
    rw [Jvm.u32_toInt_eq_toNat (by rw [Jvm.ui32_ofNat_toNat_of_lt _ hn]; exact hn),
      Jvm.ui32_ofNat_toNat_of_lt _ hn]
  rw [h1, h2]
  simp only [decide_eq_false_iff_not]
  omega

/-- Concrete local-variable frame for the Pass-1 loop of `BoxMeasurePolicy.measure` at PC 126. -/
private def boxPass1Locals (isLtr : Bool) (children : List LayChildSpec) (c childC : UInt64)
    (i : Nat) (v15 v16 v17 v18 v19 : LayVal) : Nat → LayVal
  | 0 => .heapRef 0
  | 1 => .ext (.measureScope isLtr)
  | 2 => .ext (.measurableList children)
  | 3 => .i64 c
  | 5 => .i64 childC
  | 7 => .heapRef 1
  | 8 => .i32 0
  | 9 => .heapRef 2
  | 10 => .heapRef 3
  | 11 => .ext (.measurableList children)
  | 13 => .i32 (UInt32.ofNat i)
  | 14 => .i32 (UInt32.ofNat children.length)
  | 15 => v15
  | 16 => v16
  | 17 => v17
  | 18 => v18
  | 19 => v19
  | _ => .i32 0

/-- Inductive Pass-1 loop invariant for `BoxMeasurePolicy_measure_prog` starting at PC 126
over arbitrary remaining children `rem = children.length - i`. -/
private theorem boxMeasurePolicy_measure_pass1_loop
    (c : UInt64) (propMin isLtr : Bool) (align : LayVal)
    (children : List LayChildSpec) (hsz : children.length < 2 ^ 31)
    (hNoMatch : ∀ ch ∈ children, ch.matchesParentSize = false) :
    let childC := layBoxChildC c propMin
    ∀ (rem i extraFuel : Nat) (curW curH : UInt32) (placeables : Array LayVal)
      (logAcc : List (Nat × UInt64)) (v15 v16 v17 v18 v19 : LayVal)
      (hlen : i + rem = children.length),
      placeables.size = children.length →
      (∀ (k : Nat) (hk : k < i),
        placeables[k]? = some (layBoxMeasuredPlaceable childC (children.get ⟨k, by omega⟩))) →
      let jh : Jvm.JvmHeap LayExt := {
        objects := #[
          layBoxPolicyObj align propMin,
          .objArray "androidx/compose/ui/layout/Placeable" placeables,
          layIntRefObj curW,
          layIntRefObj curH
        ]
      }
      let finalW := layFoldMax (layBoxChildW c propMin) curW (children.drop i)
      let finalH := layFoldMax (layBoxChildH c propMin) curH (children.drop i)
      ∃ endSt finalPlaceables,
        Jvm.runJvmResFast layHooks (extraFuel + (55 * rem + 40)) BoxMeasurePolicy_measure_prog 126
          (BoxMeasurePolicy_measure_prog.drop 126)
          ⟨126, [], boxPass1Locals isLtr children c childC i v15 v16 v17 v18 v19, jh, { measuredLog := logAcc }⟩ =
          some (.ext (.measureResult finalW finalH "BoxMeasurePolicy.lambda$4"), endSt) ∧
        endSt.heap.measuredLog = logAcc ++ (children.drop i).map (fun ch => (ch.id, childC)) ∧
        endSt.jvmHeap.get? 1 = some (.objArray "androidx/compose/ui/layout/Placeable" finalPlaceables) ∧
        finalPlaceables.size = children.length ∧
        (∀ (k : Nat) (hk : k < children.length),
          finalPlaceables[k]? = some (layBoxMeasuredPlaceable childC (children.get ⟨k, hk⟩))) := by
  intro childC rem
  let prog := BoxMeasurePolicy_measure_prog
  induction rem with
  | zero =>
    intro i extraFuel curW curH placeables logAcc v15 v16 v17 v18 v19 hlen hpsz hprev
    have hieq : i = children.length := by omega
    subst hieq
    have hdrop : children.drop children.length = [] := List.drop_length
    simp only [hdrop, layFoldMax_nil, List.map_nil, List.append_nil]
    let locs := boxPass1Locals isLtr children c childC children.length v15 v16 v17 v18 v19
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" placeables,
        layIntRefObj curW, layIntRefObj curH]
    }
    let hp : LayHeap := { measuredLog := logAcc }
    have h126_128 : Jvm.stepFastUntil layHooks 128 (extraFuel + 40) prog 126 (prog.drop 126)
        ⟨126, [], locs, jh, hp⟩ =
        some (extraFuel + 38, prog.drop 128,
          ⟨128, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩) := by
      jvm_rfl
    have h173_end : Jvm.runJvmResFast layHooks (extraFuel + 37) prog 173 (prog.drop 173)
        ⟨173, [], locs, jh, hp⟩ =
        some (.ext (.measureResult curW curH "BoxMeasurePolicy.lambda$4"),
          ⟨261, [.ext (.measureResult curW curH "BoxMeasurePolicy.lambda$4")], locs, jh, hp⟩) := by
      have h173 : Jvm.stepFastUntil layHooks 261 (extraFuel + 37) prog 173 (prog.drop 173)
          ⟨173, [], locs, jh, hp⟩ =
          some (extraFuel + 18, prog.drop 261,
            ⟨261, [.ext (.measureResult curW curH "BoxMeasurePolicy.lambda$4")], locs, jh, hp⟩) := by
        jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h173]
      rfl
    refine ⟨⟨261, [.ext (.measureResult curW curH "BoxMeasurePolicy.lambda$4")], locs, jh, hp⟩,
      placeables, ?_, rfl, rfl, hpsz, hprev⟩
    have hf0 : extraFuel + (55 * 0 + 40) = extraFuel + 40 := by omega
    rw [hf0, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h126_128]
    have hbr : Jvm.runJvmResFast layHooks (extraFuel + 38) prog 128 (prog.drop 128)
        ⟨128, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks (extraFuel + 37) prog 173 (prog.drop 173) ⟨173, [], locs, jh, hp⟩ :=
      univ_if_icmpge_branch (lay_sle_refl _)
    rw [hbr, h173_end]
  | succ rem ih =>
    intro i extraFuel curW curH placeables logAcc v15 v16 v17 v18 v19 hlen hpsz hprev
    have hilt : i < children.length := by omega
    have hi31 : i < 2 ^ 31 := by omega
    have hidx_nat : (UInt32.ofNat i).toNat = i := Jvm.ui32_ofNat_toNat_of_lt i hi31
    have hslt0 : (UInt32.ofNat i).toBitVec.slt 0#32 = false := Jvm.ui32_slt_zero_of_lt i hi31
    have hge : (UInt32.ofNat children.length).toBitVec.sle (UInt32.ofNat i).toBitVec = false :=
      univ_sle_false_of_lt hilt hsz
    have hdrop : children.drop i = children[i] :: children.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [hdrop]
    simp only [layFoldMax_cons, List.map_cons]
    let ch := children[i]
    have hch_mem : ch ∈ children := List.getElem_mem hilt
    have hch_noMatch : ch.matchesParentSize = false := hNoMatch ch hch_mem
    have hlist_get : children[(UInt32.ofNat i).toNat]? = some ch := by
      rw [hidx_nat]; exact List.getElem?_eq_getElem hilt
    let mw := layConstrainWidth childC ch.width
    let mh := layConstrainHeight childC ch.height
    let p : LayVal := layBoxMeasuredPlaceable childC ch
    let curW' := layMaxI32 curW mw
    let curH' := layMaxI32 curH mh
    let locs := boxPass1Locals isLtr children c childC i v15 v16 v17 v18 v19
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" placeables,
        layIntRefObj curW, layIntRefObj curH]
    }
    let hp : LayHeap := { measuredLog := logAcc }
    let hp' : LayHeap := { measuredLog := logAcc ++ [(ch.id, childC)] }
    have hlt_arr : (UInt32.ofNat i).toNat < placeables.size := by omega
    let placeables' := placeables.set (UInt32.ofNat i).toNat p hlt_arr
    let jh1 : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" placeables',
        layIntRefObj curW, layIntRefObj curH]
    }
    let jh' : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" placeables',
        layIntRefObj curW', layIntRefObj curH']
    }
    let F := extraFuel + (55 * rem + 40)
    have hfuel : extraFuel + (55 * (rem + 1) + 40) = F + 55 := by omega
    -- Segment 1: PC 126 -> 128
    have h126_128 : Jvm.stepFastUntil layHooks 128 (F + 55) prog 126 (prog.drop 126)
        ⟨126, [], locs, jh, hp⟩ =
        some (F + 53, prog.drop 128,
          ⟨128, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩) := by
      jvm_rfl
    -- Segment 2: PC 129 -> 131
    have h129_131 : Jvm.stepFastUntil layHooks 131 (F + 52) prog 129 (prog.drop 129)
        ⟨129, [], locs, jh, hp⟩ =
        some (F + 50, prog.drop 131,
          ⟨131, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs, jh, hp⟩) := by
      jvm_rfl
    -- Segment 3: PC 132 -> 143 (until ifne 167)
    let locs1 := boxPass1Locals isLtr children c childC i
      (.ext (.measurable ch)) (.ext (.measurable ch)) (.i32 (UInt32.ofNat i)) (.i32 0) v19
    have h132_143 : Jvm.stepFastUntil layHooks 143 (F + 49) prog 132 (prog.drop 132)
        ⟨132, [.ext (.measurable ch)], locs, jh, hp⟩ =
        some (F + 38, prog.drop 143,
          ⟨143, [.i32 (layBoolI32 ch.matchesParentSize)],
            layStores locs [(15, .ext (.measurable ch)), (16, .ext (.measurable ch)),
              (17, .i32 (UInt32.ofNat i)), (18, .i32 0)], jh, hp⟩) := by
      jvm_rfl
    have hlocs1_eq : layStores locs [(15, .ext (.measurable ch)), (16, .ext (.measurable ch)),
        (17, .i32 (UInt32.ofNat i)), (18, .i32 0)] = locs1 := by
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19 => rfl
      | _ + 20 => rfl
    -- Segment 4: PC 144 -> 151 (until aastore)
    let locs2 := boxPass1Locals isLtr children c childC i
      (.ext (.measurable ch)) (.ext (.measurable ch)) (.i32 (UInt32.ofNat i)) (.i32 0) p
    have h144_151 : Jvm.stepFastUntil layHooks 151 (F + 37) prog 144 (prog.drop 144)
        ⟨144, [], locs1, jh, hp⟩ =
        some (F + 30, prog.drop 151,
          ⟨151, [p, .i32 (UInt32.ofNat i), .heapRef 1], Jvm.setLocal locs1 19 p, jh, hp'⟩) := by
      jvm_rfl
    have hlocs2_eq : Jvm.setLocal locs1 19 p = locs2 := by
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19 => rfl
      | _ + 20 => rfl
    -- Segment 5: PC 152 -> 126 (update boxW & boxH, goto 169, iinc 13 1, goto 126!)
    let locs_next := boxPass1Locals isLtr children c childC (i + 1)
      (.ext (.measurable ch)) (.ext (.measurable ch)) (.i32 (UInt32.ofNat i)) (.i32 0) p
    have h152_126 : Jvm.stepFastUntil layHooks 126 (F + 29) prog 152 (prog.drop 152)
        ⟨152, [], locs2, jh1, hp'⟩ =
        some (F + 10, prog.drop 126,
          ⟨126, [], Jvm.setLocal locs2 13 (.i32 (UInt32.ofNat i + (1 : Int32).toUInt32)), jh', hp'⟩) := by
      jvm_rfl
    have hlocs_next_eq : Jvm.setLocal locs2 13 (.i32 (UInt32.ofNat i + (1 : Int32).toUInt32)) = locs_next := by
      rw [univ_u32_ofNat_add_one]
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19 => rfl
      | _ + 20 => rfl
    -- Apply IH to remaining `rem` children with `extraFuel + 10`
    have hpsz' : placeables'.size = children.length := by simp [placeables', hpsz]
    have hprev' : ∀ (k : Nat) (hk : k < i + 1),
        placeables'[k]? = some (layBoxMeasuredPlaceable childC (children.get ⟨k, by omega⟩)) := by
      intro k hk
      by_cases hki : k = i
      · subst hki
        have hget_set : placeables'[k]? = some p := by
          simp only [placeables', hidx_nat, Array.getElem?_set_self]
        rw [hget_set]; rfl
      · have hlt_i : k < i := by omega
        have hne : (UInt32.ofNat i).toNat ≠ k := by rw [hidx_nat]; omega
        simp only [placeables', Array.getElem?_set_ne hlt_arr hne]
        exact hprev k hlt_i
    obtain ⟨endSt, finalPlaceables, hih, hlog, hget1, hfsz, hfprev⟩ :=
      ih (i + 1) (extraFuel + 10) curW' curH' placeables' (logAcc ++ [(ch.id, childC)])
        (.ext (.measurable ch)) (.ext (.measurable ch)) (.i32 (UInt32.ofNat i)) (.i32 0) p
        (by omega) hpsz' hprev'
    have hF10 : F + 10 = (extraFuel + 10) + (55 * rem + 40) := by omega
    refine ⟨endSt, finalPlaceables, ?_, ?_, hget1, hfsz, hfprev⟩
    · rw [hfuel, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h126_128]
      have hbr1 : Jvm.runJvmResFast layHooks (F + 53) prog 128 (prog.drop 128)
          ⟨128, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 52) prog 129 (prog.drop 129) ⟨129, [], locs, jh, hp⟩ :=
        univ_if_icmpge_fall hge
      rw [hbr1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h129_131]
      have hget : Jvm.runJvmResFast layHooks (F + 50) prog 131 (prog.drop 131)
          ⟨131, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 49) prog 132 (prog.drop 132)
            ⟨132, [.ext (.measurable ch)], locs, jh, hp⟩ :=
        univ_step_list_get hlist_get
      rw [hget, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h132_143]
      rw [hlocs1_eq, hch_noMatch]
      simp only [layBoolI32, Bool.false_eq_true, ↓reduceIte]
      have hbr2 : Jvm.runJvmResFast layHooks (F + 38) prog 143 (prog.drop 143)
          ⟨143, [.i32 0], locs1, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 37) prog 144 (prog.drop 144) ⟨144, [], locs1, jh, hp⟩ :=
        Jvm.runJvmResFast_ifne_fallthrough layHooks rfl
      rw [hbr2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h144_151]
      rw [hlocs2_eq]
      have hast : Jvm.runJvmResFast layHooks (F + 30) prog 151 (prog.drop 151)
          ⟨151, [p, .i32 (UInt32.ofNat i), .heapRef 1], locs2, jh, hp'⟩ =
          Jvm.runJvmResFast layHooks (F + 29) prog 152 (prog.drop 152) ⟨152, [], locs2, jh1, hp'⟩ :=
        univ_step_aastore_placeable (addr := 1) (elems := placeables) rfl hslt0 hlt_arr
      rw [hast, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h152_126]
      rw [hlocs_next_eq, hF10]
      exact hih
    · rw [hlog, List.append_assoc]; rfl

private theorem boxMeasurePolicy_measure_empty_universal
    (c : UInt64) (propMin isLtr : Bool) (align : LayVal) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_measure_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [])), (3, .i64 c)]
          { objects := #[layBoxPolicyObj align propMin] }) =
        some (.ext (.measureResult (layGetMinWidth c) (layGetMinHeight c) "BoxMeasurePolicy.lambda$0"), endSt) ∧
      endSt.heap.measuredLog = [] := by
  jvm_prove

private theorem boxMeasurePolicy_measure_single_universal
    (c : UInt64) (propMin isLtr : Bool) (align : LayVal) (ch : LayChildSpec)
    (hno : ch.matchesParentSize = false) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 175 BoxMeasurePolicy_measure_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [ch])), (3, .i64 c)]
          { objects := #[layBoxPolicyObj align propMin] }) =
        some (.ext (.measureResult
          (layBoxWidthSpec c propMin [ch])
          (layBoxHeightSpec c propMin [ch])
          "BoxMeasurePolicy.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(ch.id, layBoxChildC c propMin)] := by
  cases ch with
  | mk cid cw chH cm cpd =>
    simp only at hno
    subst hno
    cases propMin <;> (
      dsimp only [layBoxWidthSpec, layBoxHeightSpec, layFoldMax, List.foldl,
        layBoxChildW, layBoxChildH, layBoxChildC]
      jvm_prove)

private theorem boxMeasurePolicy_measure_to_pc126
    (c : UInt64) (propMin isLtr : Bool) (align : LayVal)
    (c0 c1 : LayChildSpec) (rest : List LayChildSpec)
    (hxs_sz : (c0 :: c1 :: rest).length < 2 ^ 31) :
    let xs := c0 :: c1 :: rest
    let childC := layBoxChildC c propMin
    let prog := BoxMeasurePolicy_measure_prog
    let jh0 : Jvm.JvmHeap LayExt := { objects := #[layBoxPolicyObj align propMin] }
    let st0 := layInitState [
      (0, .heapRef 0), (1, .ext (.measureScope isLtr)),
      (2, .ext (.measurableList xs)), (3, .i64 c)] jh0
    let F := 55 * xs.length + 40
    let jh_loop : Jvm.JvmHeap LayExt := {
      objects := #[
        layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" (Array.replicate xs.length .null),
        layIntRefObj (layGetMinWidth c),
        layIntRefObj (layGetMinHeight c)
      ]
    }
    ∃ extra,
      Jvm.runJvmResFast layHooks (F + 80) prog 0 prog st0 =
        Jvm.runJvmResFast layHooks (F + extra) prog 126 (prog.drop 126)
          ⟨126, [], boxPass1Locals isLtr xs c childC 0 (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0), jh_loop, {}⟩ := by
  intro xs childC prog jh0 st0 F jh_loop
  have hne1 : ((UInt32.ofNat xs.length) == 1) = false := by
    have hnat : (UInt32.ofNat xs.length).toNat = xs.length :=
      Jvm.ui32_ofNat_toNat_of_lt _ hxs_sz
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt32.toNat heq
    rw [hnat] at this
    change xs.length = 1 at this
    simp [xs] at this
  have hslt_n : (UInt32.ofNat xs.length).toBitVec.slt 0#32 = false :=
    Jvm.ui32_slt_zero_of_lt _ hxs_sz
  have hlen_nat : (UInt32.ofNat xs.length).toNat = xs.length :=
    Jvm.ui32_ofNat_toNat_of_lt _ hxs_sz
  cases propMin with
  | true =>
    let locs31 := layStores st0.locals [(5, .i64 c)]
    have h1 : Jvm.stepFastUntil layHooks 31 (F + 80) prog 0 prog st0 =
        some (F + 68, prog.drop 31,
          ⟨31, [.i32 1, .i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩) := by jvm_rfl
    have h2 : Jvm.stepFastUntil layHooks 96 (F + 67) prog 94 (prog.drop 94)
        ⟨94, [], locs31, jh0, {}⟩ =
        some (F + 65, prog.drop 96,
          ⟨96, [.i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩) := by jvm_rfl
    let jh1 : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align true,
        .objArray "androidx/compose/ui/layout/Placeable" (Array.replicate xs.length .null)]
    }
    have hjh1 : (jh0.alloc (.objArray "androidx/compose/ui/layout/Placeable"
        (Array.replicate (UInt32.ofNat xs.length).toNat .null))).2 = jh1 := by
      rw [hlen_nat]; rfl
    have h3 : Jvm.stepFastUntil layHooks 126 (F + 64) prog 97 (prog.drop 97)
        ⟨97, [.heapRef 1], locs31, jh1, {}⟩ =
        some (F + 35, prog.drop 126,
          ⟨126, [], layStores locs31 [(7, .heapRef 1), (8, .i32 0), (9, .heapRef 2),
            (10, .heapRef 3), (11, .ext (.measurableList xs)), (12, .i32 0), (13, .i32 0),
            (14, .i32 (UInt32.ofNat xs.length))], jh_loop, {}⟩) := by jvm_rfl
    have hleq : layStores locs31 [(7, .heapRef 1), (8, .i32 0), (9, .heapRef 2),
        (10, .heapRef 3), (11, .ext (.measurableList xs)), (12, .i32 0), (13, .i32 0),
        (14, .i32 (UInt32.ofNat xs.length))] =
        boxPass1Locals isLtr xs c c 0 (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) := by
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19 => rfl
      | _ + 20 => rfl
    refine ⟨35, ?_⟩
    rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
    have hbr : Jvm.runJvmResFast layHooks (F + 68) prog 31 (prog.drop 31)
        ⟨31, [.i32 1, .i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 67) prog 94 (prog.drop 94) ⟨94, [], locs31, jh0, {}⟩ :=
      univ_if_icmpne_branch hne1
    rw [hbr, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
    have hanew : Jvm.runJvmResFast layHooks (F + 65) prog 96 (prog.drop 96)
        ⟨96, [.i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 64) prog 97 (prog.drop 97)
          ⟨97, [.heapRef 1], locs31,
            (jh0.alloc (.objArray "androidx/compose/ui/layout/Placeable"
              (Array.replicate (UInt32.ofNat xs.length).toNat .null))).2, {}⟩ :=
      Jvm.runJvmResFast_anewarray layHooks hslt_n
    rw [hanew, hjh1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3, hleq]
    rfl
  | false =>
    let locs31 := layStores st0.locals [(7, .i64 c), (9, .i32 0), (5, .i64 (layClearMinConstraints c))]
    have h1 : Jvm.stepFastUntil layHooks 31 (F + 80) prog 0 prog st0 =
        some (F + 62, prog.drop 31,
          ⟨31, [.i32 1, .i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩) := by jvm_rfl
    have h2 : Jvm.stepFastUntil layHooks 96 (F + 61) prog 94 (prog.drop 94)
        ⟨94, [], locs31, jh0, {}⟩ =
        some (F + 59, prog.drop 96,
          ⟨96, [.i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩) := by jvm_rfl
    let jh1 : Jvm.JvmHeap LayExt := {
      objects := #[layBoxPolicyObj align false,
        .objArray "androidx/compose/ui/layout/Placeable" (Array.replicate xs.length .null)]
    }
    have hjh1 : (jh0.alloc (.objArray "androidx/compose/ui/layout/Placeable"
        (Array.replicate (UInt32.ofNat xs.length).toNat .null))).2 = jh1 := by
      rw [hlen_nat]; rfl
    have h3 : Jvm.stepFastUntil layHooks 126 (F + 58) prog 97 (prog.drop 97)
        ⟨97, [.heapRef 1], locs31, jh1, {}⟩ =
        some (F + 29, prog.drop 126,
          ⟨126, [], layStores locs31 [(7, .heapRef 1), (8, .i32 0), (9, .heapRef 2),
            (10, .heapRef 3), (11, .ext (.measurableList xs)), (12, .i32 0), (13, .i32 0),
            (14, .i32 (UInt32.ofNat xs.length))], jh_loop, {}⟩) := by jvm_rfl
    have hleq : layStores locs31 [(7, .heapRef 1), (8, .i32 0), (9, .heapRef 2),
        (10, .heapRef 3), (11, .ext (.measurableList xs)), (12, .i32 0), (13, .i32 0),
        (14, .i32 (UInt32.ofNat xs.length))] =
        boxPass1Locals isLtr xs c (layClearMinConstraints c) 0 (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) := by
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19 => rfl
      | _ + 20 => rfl
    refine ⟨29, ?_⟩
    rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
    have hbr : Jvm.runJvmResFast layHooks (F + 62) prog 31 (prog.drop 31)
        ⟨31, [.i32 1, .i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 61) prog 94 (prog.drop 94) ⟨94, [], locs31, jh0, {}⟩ :=
      univ_if_icmpne_branch hne1
    rw [hbr, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
    have hanew : Jvm.runJvmResFast layHooks (F + 59) prog 96 (prog.drop 96)
        ⟨96, [.i32 (UInt32.ofNat xs.length)], locs31, jh0, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 58) prog 97 (prog.drop 97)
          ⟨97, [.heapRef 1], locs31,
            (jh0.alloc (.objArray "androidx/compose/ui/layout/Placeable"
              (Array.replicate (UInt32.ofNat xs.length).toNat .null))).2, {}⟩ :=
      Jvm.runJvmResFast_anewarray layHooks hslt_n
    rw [hanew, hjh1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3, hleq]
    rfl

/-- **Universal $N$-Child Theorem for `BoxMeasurePolicy.measure`**:
For ANY list of non-`matchesParentSize` children `children : List LayChildSpec` (`N = children.length < 2^31`),
ANY bit-packed `Constraints` `c`, ANY `propMin isLtr : Bool`, and ANY alignment:
1. Executes Compose's real lifted `BoxMeasurePolicy_measure_prog` from PC 0 (all 3 code paths:
   `N = 0`, `N = 1`, and the general $N$-child Pass-1 loop for `N ≥ 2`).
2. Computes exact `boxWidth = max(minWidth, max_{ch ∈ children} constrainWidth(childC, ch.width))`
   and `boxHeight = max(minHeight, max_{ch ∈ children} constrainHeight(childC, ch.height))`.
3. Logs every child measurement `(ch.id, childC)` in order, and for `N ≥ 2` stores every measured
   `Placeable` in `placeables[i]`.
4. Under valid constraints `minW ≤ₛ maxW ∧ minH ≤ₛ maxH`, proves container bounds
   `minW ≤ₛ boxW ≤ₛ maxW`, `minH ≤ₛ boxH ≤ₛ maxH`, and that EVERY child's measured dimensions fit
   within `[0, boxW] × [0, boxH]`. -/
theorem boxMeasurePolicy_measure_universal_n_children_bounds
    (c : UInt64) (propMin isLtr : Bool) (align : LayVal)
    (children : List LayChildSpec) (hsz : children.length < 2 ^ 31)
    (hNoMatch : ∀ ch ∈ children, ch.matchesParentSize = false)
    (hValidW : (layGetMinWidth c).toBitVec.sle (layGetMaxWidth c).toBitVec = true)
    (hValidH : (layGetMinHeight c).toBitVec.sle (layGetMaxHeight c).toBitVec = true) :
    let childC := layBoxChildC c propMin
    let boxW := layBoxWidthSpec c propMin children
    let boxH := layBoxHeightSpec c propMin children
    let tag := if children.isEmpty then "BoxMeasurePolicy.lambda$0"
               else if children.length == 1 then "BoxMeasurePolicy.lambda$1"
               else "BoxMeasurePolicy.lambda$4"
    ∃ endSt,
      Jvm.runJvmRes layHooks (55 * children.length + 120) BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList children)),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj align propMin] }) =
        some (.ext (.measureResult boxW boxH tag), endSt) ∧
      endSt.heap.measuredLog = children.map (fun ch => (ch.id, childC)) ∧
      (layGetMinWidth c).toBitVec.sle boxW.toBitVec = true ∧
      boxW.toBitVec.sle (layGetMaxWidth c).toBitVec = true ∧
      (layGetMinHeight c).toBitVec.sle boxH.toBitVec = true ∧
      boxH.toBitVec.sle (layGetMaxHeight c).toBitVec = true ∧
      (∀ ch ∈ children,
        (layBoxChildW c propMin ch).toBitVec.sle boxW.toBitVec = true ∧
        (layBoxChildH c propMin ch).toBitVec.sle boxH.toBitVec = true) ∧
      (2 ≤ children.length →
        ∃ placeables,
          endSt.jvmHeap.get? 1 = some (.objArray "androidx/compose/ui/layout/Placeable" placeables) ∧
          placeables.size = children.length ∧
          ∀ (k : Nat) (hk : k < children.length),
            placeables[k]? = some (layBoxMeasuredPlaceable childC (children.get ⟨k, hk⟩))) := by
  dsimp only
  have ⟨hWmin, hWmax, hWch⟩ := layBoxWidthSpec_bounds c propMin children hValidW
  have ⟨hHmin, hHmax, hHch⟩ := layBoxHeightSpec_bounds c propMin children hValidH
  have hChFit : ∀ ch ∈ children,
      (layBoxChildW c propMin ch).toBitVec.sle (layBoxWidthSpec c propMin children).toBitVec = true ∧
      (layBoxChildH c propMin ch).toBitVec.sle (layBoxHeightSpec c propMin children).toBitVec = true :=
    fun ch hmem => ⟨hWch ch hmem, hHch ch hmem⟩
  cases children with
  | nil =>
    obtain ⟨endSt, hres, hlog⟩ := boxMeasurePolicy_measure_empty_universal c propMin isLtr align
    exact ⟨endSt, hres, hlog, hWmin, hWmax, hHmin, hHmax, hChFit, fun h2 => by simp at h2⟩
  | cons c0 tail =>
    cases tail with
    | nil =>
      have hno : c0.matchesParentSize = false := hNoMatch c0 List.mem_cons_self
      obtain ⟨endSt, hres, hlog⟩ := boxMeasurePolicy_measure_single_universal c propMin isLtr align c0 hno
      exact ⟨endSt, hres, hlog, hWmin, hWmax, hHmin, hHmax, hChFit, fun h2 => by simp at h2⟩
    | cons c1 rest =>
      let xs := c0 :: c1 :: rest
      let prog := BoxMeasurePolicy_measure_prog
      let jh0 : Jvm.JvmHeap LayExt := { objects := #[layBoxPolicyObj align propMin] }
      let st0 := layInitState [
        (0, .heapRef 0), (1, .ext (.measureScope isLtr)),
        (2, .ext (.measurableList xs)), (3, .i64 c)] jh0
      let F := 55 * xs.length + 40
      have hfuel_eq : 55 * xs.length + 120 = F + 80 := by omega
      obtain ⟨extra, hreach⟩ := boxMeasurePolicy_measure_to_pc126 c propMin isLtr align c0 c1 rest hsz
      obtain ⟨endSt, finalPlaceables, hloop, hlog, hget1, hfsz, hfprev⟩ :=
        boxMeasurePolicy_measure_pass1_loop c propMin isLtr align xs hsz
          hNoMatch xs.length 0 extra (layGetMinWidth c) (layGetMinHeight c)
          (Array.replicate xs.length .null) [] (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0)
          (by omega) (by simp) (fun k hk => by omega)
      simp only [List.drop_zero, List.nil_append] at hloop hlog
      have hfull_fast :
          Jvm.runJvmResFast layHooks (55 * xs.length + 120) prog 0 prog st0 =
            some (.ext (.measureResult (layBoxWidthSpec c propMin xs) (layBoxHeightSpec c propMin xs)
              "BoxMeasurePolicy.lambda$4"), endSt) := by
        rw [hfuel_eq, hreach, show F + extra = extra + (55 * xs.length + 40) by omega]
        exact hloop
      have hfull :
          Jvm.runJvmRes layHooks (55 * xs.length + 120) prog st0 =
            some (.ext (.measureResult (layBoxWidthSpec c propMin xs) (layBoxHeightSpec c propMin xs)
              "BoxMeasurePolicy.lambda$4"), endSt) :=
        Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl hfull_fast
      exact ⟨endSt, hfull, hlog, hWmin, hWmax, hHmin, hHmax, hChFit,
        fun _ => ⟨finalPlaceables, hget1, hfsz, hfprev⟩⟩

/-- Concrete local-variable frame for the placement loop of `BoxMeasurePolicy.measure$lambda$4` at PC 11. -/
private def boxLambda4Locals (isLtr : Bool) (children : List LayChildSpec)
    (i : Nat) (v12 v13 v14 v15 v16 : LayVal) : Nat → LayVal
  | 0 => .heapRef 1
  | 1 => .ext (.measurableList children)
  | 2 => .ext (.measureScope isLtr)
  | 3 => .heapRef 2
  | 4 => .heapRef 3
  | 5 => .heapRef 0
  | 6 => .ext .placementScope
  | 7 => .heapRef 1
  | 9 => .i32 (UInt32.ofNat i)
  | 10 => .i32 (UInt32.ofNat i)
  | 11 => .i32 (UInt32.ofNat children.length)
  | 12 => v12
  | 13 => v13
  | 14 => v14
  | 15 => v15
  | 16 => v16
  | _ => .i32 0

/-- Inductive placement loop invariant for `BoxMeasurePolicy.measure$lambda$4` over arbitrary `N`
placeables starting at PC 11. -/
private theorem boxMeasurePolicy_measure_lambda4_loop
    (align : LayVal) (propMin isLtr : Bool) (boxW boxH : UInt32)
    (children : List LayChildSpec) (placeables : Array LayVal)
    (hsz : children.length < 2 ^ 31)
    (hpsz : placeables.size = children.length)
    (hmatch : ∀ (k : Nat) (hk : k < children.length),
      ∃ pw ph pd?, placeables[k]? = some (.ext (.placeable (children.get ⟨k, hk⟩).id pw ph pd?))) :
    ∀ (rem i extraFuel : Nat) (logAcc : List LayPlacementEntry) (v12 v13 v14 v15 v16 : LayVal),
      i + rem = children.length →
      let jh : Jvm.JvmHeap LayExt := {
        objects := #[
          layBoxPolicyObj align propMin,
          .objArray "androidx/compose/ui/layout/Placeable" placeables,
          layIntRefObj boxW,
          layIntRefObj boxH
        ]
      }
      ∃ endSt,
        Jvm.runJvmResFast layHooks (extraFuel + (45 * rem + 15)) BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog 11
          (BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog.drop 11)
          ⟨11, [], boxLambda4Locals isLtr children i v12 v13 v14 v15 v16, jh, { placedLog := logAcc }⟩ =
          some (.unit, endSt) ∧
        endSt.heap.placedLog = logAcc ++ (children.drop i).map (fun ch =>
          { kind := .placeInBox, placeableId := ch.id, x := boxW, y := boxH }) := by
  intro rem
  let prog := BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog
  let jh : Jvm.JvmHeap LayExt := {
    objects := #[
      layBoxPolicyObj align propMin,
      .objArray "androidx/compose/ui/layout/Placeable" placeables,
      layIntRefObj boxW,
      layIntRefObj boxH
    ]
  }
  induction rem with
  | zero =>
    intro i extraFuel logAcc v12 v13 v14 v15 v16 hlen
    have hieq : i = children.length := by omega
    subst hieq
    have hdrop : children.drop children.length = [] := List.drop_length
    simp only [hdrop, List.map_nil, List.append_nil]
    let locs := boxLambda4Locals isLtr children children.length v12 v13 v14 v15 v16
    let hp : LayHeap := { placedLog := logAcc }
    have h11_13 : Jvm.stepFastUntil layHooks 13 (extraFuel + 15) prog 11 (prog.drop 11)
        ⟨11, [], locs, jh, hp⟩ =
        some (extraFuel + 13, prog.drop 13,
          ⟨13, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩) := by
      jvm_rfl
    have h49_end : Jvm.runJvmResFast layHooks (extraFuel + 12) prog 49 (prog.drop 49)
        ⟨49, [], locs, jh, hp⟩ = some (.unit, ⟨51, [.unit], locs, jh, hp⟩) := by
      have h49 : Jvm.stepFastUntil layHooks 51 (extraFuel + 12) prog 49 (prog.drop 49)
          ⟨49, [], locs, jh, hp⟩ =
          some (extraFuel + 10, prog.drop 51, ⟨51, [.unit], locs, jh, hp⟩) := by jvm_rfl
      rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h49]
      rfl
    refine ⟨⟨51, [.unit], locs, jh, hp⟩, ?_, rfl⟩
    have hf0 : extraFuel + (45 * 0 + 15) = extraFuel + 15 := by omega
    rw [hf0, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h11_13]
    have hbr : Jvm.runJvmResFast layHooks (extraFuel + 13) prog 13 (prog.drop 13)
        ⟨13, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (extraFuel + 12) prog 49 (prog.drop 49) ⟨49, [], locs, jh, hp⟩ :=
      univ_if_icmpge_branch (lay_sle_refl _)
    rw [hbr]
    exact h49_end
  | succ rem ih =>
    intro i extraFuel logAcc v12 v13 v14 v15 v16 hlen
    have hilt : i < children.length := by omega
    have hi31 : i < 2 ^ 31 := by omega
    have hidx_nat : (UInt32.ofNat i).toNat = i := Jvm.ui32_ofNat_toNat_of_lt i hi31
    have hslt0 : (UInt32.ofNat i).toBitVec.slt 0#32 = false := Jvm.ui32_slt_zero_of_lt i hi31
    have hge : (UInt32.ofNat children.length).toBitVec.sle (UInt32.ofNat i).toBitVec = false :=
      univ_sle_false_of_lt hilt hsz
    have hdrop : children.drop i = children[i] :: children.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [hdrop]; simp only [List.map_cons]
    let ch := children[i]
    obtain ⟨pw, ph, pd?, hpl_eq⟩ := hmatch i hilt
    have hlt_arr : (UInt32.ofNat i).toNat < placeables.size := by omega
    have hpl_get : placeables[(UInt32.ofNat i).toNat]'hlt_arr = .ext (.placeable ch.id pw ph pd?) := by
      have h1 : placeables[(UInt32.ofNat i).toNat]? = some (placeables[(UInt32.ofNat i).toNat]'hlt_arr) :=
        Array.getElem?_eq_getElem hlt_arr
      have h2 : placeables[(UInt32.ofNat i).toNat]? = placeables[i]? :=
        congrArg (fun n => placeables[n]?) hidx_nat
      exact Option.some.inj ((h1.symm.trans h2).trans hpl_eq)
    have hlist_get : children[(UInt32.ofNat i).toNat]? = some ch := by
      rw [hidx_nat]; exact List.getElem?_eq_getElem hilt
    let pVal : LayVal := .ext (.placeable ch.id pw ph pd?)
    let locs := boxLambda4Locals isLtr children i v12 v13 v14 v15 v16
    let hp : LayHeap := { placedLog := logAcc }
    let entry : LayPlacementEntry := { kind := .placeInBox, placeableId := ch.id, x := boxW, y := boxH }
    let hp' : LayHeap := { placedLog := logAcc ++ [entry] }
    let F := extraFuel + (45 * rem + 15)
    have hfuel : extraFuel + (45 * (rem + 1) + 15) = F + 45 := by omega
    -- Segment 1: PC 11 -> 13
    have h11_13 : Jvm.stepFastUntil layHooks 13 (F + 45) prog 11 (prog.drop 11)
        ⟨11, [], locs, jh, hp⟩ =
        some (F + 43, prog.drop 13,
          ⟨13, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩) := by
      jvm_rfl
    -- Segment 2: PC 14 -> 16 (until aaload)
    have h14_16 : Jvm.stepFastUntil layHooks 16 (F + 42) prog 14 (prog.drop 14)
        ⟨14, [], locs, jh, hp⟩ =
        some (F + 40, prog.drop 16,
          ⟨16, [.i32 (UInt32.ofNat i), .heapRef 1], locs, jh, hp⟩) := by
      jvm_rfl
    -- Segment 3: PC 17 -> 30 (until List.get)
    let locs1 := layStores locs [(12, pVal), (9, .i32 (UInt32.ofNat i + (1 : Int32).toUInt32)),
      (13, pVal), (14, .i32 (UInt32.ofNat i)), (15, .i32 0)]
    have h17_30 : Jvm.stepFastUntil layHooks 30 (F + 39) prog 17 (prog.drop 17)
        ⟨17, [pVal], locs, jh, hp⟩ =
        some (F + 26, prog.drop 30,
          ⟨30, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs1, jh, hp⟩) := by
      jvm_rfl
    -- Segment 4: PC 31 -> 11 (placeInBox, iinc 10 1, goto 11!)
    let locs_raw := layStores locs1 [(16, .ext (.measurable ch)),
      (10, .i32 (UInt32.ofNat i + (1 : Int32).toUInt32))]
    have h31_11 : Jvm.stepFastUntil layHooks 11 (F + 25) prog 31 (prog.drop 31)
        ⟨31, [.ext (.measurable ch)], locs1, jh, hp⟩ =
        some (F + 7, prog.drop 11, ⟨11, [], locs_raw, jh, hp'⟩) := by
      jvm_rfl
    let locs_next := boxLambda4Locals isLtr children (i + 1)
      pVal pVal (.i32 (UInt32.ofNat i)) (.i32 0) (.ext (.measurable ch))
    have hlocs_next_eq : locs_raw = locs_next := by
      change layStores (layStores locs [(12, pVal), (9, .i32 (UInt32.ofNat i + (1 : Int32).toUInt32)),
        (13, pVal), (14, .i32 (UInt32.ofNat i)), (15, .i32 0)])
        [(16, .ext (.measurable ch)), (10, .i32 (UInt32.ofNat i + (1 : Int32).toUInt32))] = locs_next
      rw [univ_u32_ofNat_add_one]
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16 => rfl
      | _ + 17 => rfl
    obtain ⟨endSt, hih, hlog⟩ :=
      ih (i + 1) (extraFuel + 7) (logAcc ++ [entry])
        pVal pVal (.i32 (UInt32.ofNat i)) (.i32 0) (.ext (.measurable ch)) (by omega)
    have hF7 : F + 7 = (extraFuel + 7) + (45 * rem + 15) := by omega
    refine ⟨endSt, ?_, ?_⟩
    · rw [hfuel, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h11_13]
      have hbr : Jvm.runJvmResFast layHooks (F + 43) prog 13 (prog.drop 13)
          ⟨13, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 42) prog 14 (prog.drop 14) ⟨14, [], locs, jh, hp⟩ :=
        univ_if_icmpge_fall hge
      rw [hbr, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h14_16]
      have haa : Jvm.runJvmResFast layHooks (F + 40) prog 16 (prog.drop 16)
          ⟨16, [.i32 (UInt32.ofNat i), .heapRef 1], locs, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 39) prog 17 (prog.drop 17)
            ⟨17, [placeables[(UInt32.ofNat i).toNat]'hlt_arr], locs, jh, hp⟩ :=
        Jvm.runJvmResFast_aaload layHooks (addr := 1) (elems := placeables) rfl hslt0 hlt_arr
      rw [haa, hpl_get, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h17_30]
      have hget : Jvm.runJvmResFast layHooks (F + 26) prog 30 (prog.drop 30)
          ⟨30, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs1, jh, hp⟩ =
          Jvm.runJvmResFast layHooks (F + 25) prog 31 (prog.drop 31)
            ⟨31, [.ext (.measurable ch)], locs1, jh, hp⟩ :=
        univ_step_list_get hlist_get
      rw [hget, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h31_11]
      rw [hlocs_next_eq, hF7]
      exact hih
    · rw [hlog, List.append_assoc]; rfl

/-- **Universal $N$-Child Placement Theorem for `BoxMeasurePolicy.measure$lambda$4`**:
Places all `N` measured children in order inside `(boxW, boxH)` via `placeInBox`. -/
theorem boxMeasurePolicy_measure_lambda4_universal_n_children_equiv
    (align : LayVal) (propMin isLtr : Bool) (boxW boxH : UInt32)
    (children : List LayChildSpec) (placeables : Array LayVal)
    (hsz : children.length < 2 ^ 31)
    (hpsz : placeables.size = children.length)
    (hmatch : ∀ (k : Nat) (hk : k < children.length),
      ∃ pw ph pd?, placeables[k]? = some (.ext (.placeable (children.get ⟨k, hk⟩).id pw ph pd?))) :
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layBoxPolicyObj align propMin,
        .objArray "androidx/compose/ui/layout/Placeable" placeables,
        layIntRefObj boxW,
        layIntRefObj boxH
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes layHooks (45 * children.length + 30) BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog
        (layInitState [
          (0, .heapRef 1),
          (1, .ext (.measurableList children)),
          (2, .ext (.measureScope isLtr)),
          (3, .heapRef 2),
          (4, .heapRef 3),
          (5, .heapRef 0),
          (6, .ext .placementScope)] jh) = some (.unit, endSt) ∧
      endSt.heap.placedLog = children.map (fun ch =>
        { kind := .placeInBox, placeableId := ch.id, x := boxW, y := boxH }) := by
  intro jh
  let prog := BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog
  let st0 := layInitState [
    (0, .heapRef 1), (1, .ext (.measurableList children)), (2, .ext (.measureScope isLtr)),
    (3, .heapRef 2), (4, .heapRef 3), (5, .heapRef 0), (6, .ext .placementScope)] jh
  let F := 45 * children.length + 15
  have hfuel : 45 * children.length + 30 = F + 15 := by omega
  let locs9 := layStores st0.locals [(7, .heapRef 1), (8, .i32 0), (9, .i32 0), (10, .i32 0)]
  have h0_9 : Jvm.stepFastUntil layHooks 9 (F + 15) prog 0 prog st0 =
      some (F + 6, prog.drop 9, ⟨9, [.heapRef 1], locs9, jh, {}⟩) := by jvm_rfl
  have h10_11 : Jvm.stepFastUntil layHooks 11 (F + 5) prog 10 (prog.drop 10)
      ⟨10, [.i32 (UInt32.ofNat children.length)], locs9, jh, {}⟩ =
      some (F + 4, prog.drop 11,
        ⟨11, [], Jvm.setLocal locs9 11 (.i32 (UInt32.ofNat children.length)), jh, {}⟩) := by jvm_rfl
  have hleq : Jvm.setLocal locs9 11 (.i32 (UInt32.ofNat children.length)) =
      boxLambda4Locals isLtr children 0 (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) := by
    funext k
    match k with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16 => rfl
    | _ + 17 => rfl
  obtain ⟨endSt, hloop, hlog⟩ :=
    boxMeasurePolicy_measure_lambda4_loop align propMin isLtr boxW boxH children placeables
      hsz hpsz hmatch children.length 0 4 [] (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (by omega)
  simp only [List.drop_zero, List.nil_append] at hloop hlog
  have hfull_fast :
      Jvm.runJvmResFast layHooks (45 * children.length + 30) prog 0 prog st0 = some (.unit, endSt) := by
    rw [hfuel, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h0_9]
    have hlen : Jvm.runJvmResFast layHooks (F + 6) prog 9 (prog.drop 9)
        ⟨9, [.heapRef 1], locs9, jh, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 5) prog 10 (prog.drop 10)
          ⟨10, [.i32 (UInt32.ofNat placeables.size)], locs9, jh, {}⟩ :=
      Jvm.runJvmResFast_arraylength_obj layHooks (addr := 1) (elems := placeables) rfl
    rw [hlen, hpsz, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h10_11, hleq,
      show F + 4 = 4 + (45 * children.length + 15) by omega]
    exact hloop
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl hfull_fast, hlog⟩

end BoxUniversalNChildren

/-! ## Section 3: Universal $N$-Child `RowColumnMeasurePolicyKt.measure` (579 instructions) -/

section RowColumnUniversalNChildren

/-- Main-axis dimension of a child (`width` for Row, `height` for Column). -/
def layChildMain (isRow : Bool) (ch : LayChildSpec) : UInt32 :=
  if isRow then ch.width else ch.height

/-- Cross-axis dimension of a child (`height` for Row, `width` for Column). -/
def layChildCross (isRow : Bool) (ch : LayChildSpec) : UInt32 :=
  if isRow then ch.height else ch.width

/-- Total main-axis space required by `sizes` plus inter-item spacing `sp` (in `Nat`). -/
def laySumWithSpacing (sp : Nat) : List UInt32 → Nat
  | [] => 0
  | [s] => s.toNat
  | s :: s2 :: rest => s.toNat + sp + laySumWithSpacing sp (s2 :: rest)

private theorem laySumWithSpacing_eq_sum (sp : Nat) (xs : List UInt32) :
    laySumWithSpacing sp xs = (xs.map UInt32.toNat).sum + (xs.length - 1) * sp := by
  match xs with
  | [] => simp [laySumWithSpacing]
  | [s] => simp [laySumWithSpacing]
  | s :: s2 :: rest =>
    have ih := laySumWithSpacing_eq_sum sp (s2 :: rest)
    simp only [laySumWithSpacing, List.map_cons, List.sum_cons, List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [ih]
    have hmul : (rest.length + 1) * sp = rest.length * sp + sp := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem univ_u32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  exact UInt32.toNat_sub_of_le a b h

private theorem layArrangeLinearAux_length (sp cur : UInt32) (xs : List UInt32) :
    (layArrangeLinearAux sp cur xs).length = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons s2 tail =>
      change (cur :: layArrangeLinearAux sp (cur + s + sp) (s2 :: tail)).length = (s :: s2 :: tail).length
      simp only [List.length_cons, ih]

private theorem layArrangeLinear_length (sp : UInt32) (xs : List UInt32) :
    (layArrangeLinear sp xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons s rest =>
    cases rest with
    | nil => rfl
    | cons s2 tail =>
      change (0 :: layArrangeLinearAux sp (s + sp) (s2 :: tail)).length = (s :: s2 :: tail).length
      simp only [List.length_cons, layArrangeLinearAux_length]

theorem layArrangePositions_size (sp totalSize : UInt32) (isLtr : Bool) (sizes : Array UInt32) :
    (layArrangePositions sp totalSize isLtr sizes).size = sizes.size := by
  unfold layArrangePositions
  cases isLtr with
  | true =>
    simp only [↓reduceIte, List.size_toArray, layArrangeLinear_length, Array.length_toList]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.size_toArray, List.length_map, List.length_zip,
      layArrangeLinear_length, Nat.min_self, Array.length_toList]

/-- Placement interval bounds for `layArrangeLinearAux`: every item `k` stays within
`[cur, cur + laySumWithSpacing sp xs]` and consecutive items are separated by `sp`. -/
private theorem layArrangeLinearAux_bounds (sp : UInt32) (cur totalSize : UInt32)
    (xs : List UInt32)
    (hTotalLt : totalSize.toNat < 2 ^ 31)
    (hFits : cur.toNat + laySumWithSpacing sp.toNat xs ≤ totalSize.toNat) :
    let pos := layArrangeLinearAux sp cur xs
    (∀ (k : Nat) (hk : k < xs.length),
      let p := pos[k]'(by rw [layArrangeLinearAux_length]; exact hk)
      let s := xs[k]'hk
      cur.toNat ≤ p.toNat ∧
      p.toNat + s.toNat ≤ cur.toNat + laySumWithSpacing sp.toNat xs) ∧
    (∀ (k : Nat) (hk : k + 1 < xs.length),
      let p := pos[k]'(by rw [layArrangeLinearAux_length]; omega)
      let pNext := pos[k + 1]'(by rw [layArrangeLinearAux_length]; exact hk)
      let s := xs[k]'(by omega)
      p.toNat + s.toNat + sp.toNat = pNext.toNat) := by
  induction xs generalizing cur with
  | nil =>
    exact ⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp only [layArrangeLinearAux, laySumWithSpacing, List.length_singleton] at hFits ⊢
      refine ⟨fun k hk => ?_, fun k hk => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons s2 tail =>
      simp only [laySumWithSpacing] at hFits
      have hcur_next_nat : (cur + s + sp).toNat = cur.toNat + s.toNat + sp.toNat := by
        have h1 : (cur + s).toNat = cur.toNat + s.toNat := by
          change (cur.toNat + s.toNat) % 2 ^ 32 = cur.toNat + s.toNat
          exact Nat.mod_eq_of_lt (by omega)
        change ((cur + s).toNat + sp.toNat) % 2 ^ 32 = cur.toNat + s.toNat + sp.toNat
        rw [h1]
        exact Nat.mod_eq_of_lt (by omega)
      have hFits' : (cur + s + sp).toNat + laySumWithSpacing sp.toNat (s2 :: tail) ≤ totalSize.toNat := by
        rw [hcur_next_nat]; omega
      obtain ⟨hbounds_ih, hsep_ih⟩ := ih (cur + s + sp) hFits'
      dsimp only at hbounds_ih hsep_ih ⊢
      have haux : layArrangeLinearAux sp cur (s :: s2 :: tail) =
          cur :: layArrangeLinearAux sp (cur + s + sp) (s2 :: tail) := rfl
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · cases k with
        | zero =>
          simp only [haux, List.getElem_cons_zero, laySumWithSpacing]
          exact ⟨Nat.le_refl _, by omega⟩
        | succ k' =>
          have hk' : k' < (s2 :: tail).length := by simp at hk ⊢; omega
          obtain ⟨hlo, hhi⟩ := hbounds_ih k' hk'
          simp only [haux, List.getElem_cons_succ, laySumWithSpacing]
          rw [hcur_next_nat] at hlo hhi
          exact ⟨by omega, by omega⟩
      · cases k with
        | zero =>
          simp only [haux, List.getElem_cons_zero, List.getElem_cons_succ]
          have hhd : (layArrangeLinearAux sp (cur + s + sp) (s2 :: tail))[0]'(by rw [layArrangeLinearAux_length]; simp) =
              cur + s + sp := by
            cases tail <;> rfl
          rw [hhd]
          exact hcur_next_nat.symm
        | succ k' =>
          have hk' : k' + 1 < (s2 :: tail).length := by simp at hk ⊢; omega
          simp only [haux, List.getElem_cons_succ]
          exact hsep_ih k' hk'

private theorem layArrangeLinear_bounds (sp totalSize : UInt32) (xs : List UInt32)
    (hTotalLt : totalSize.toNat < 2 ^ 31)
    (hFits : laySumWithSpacing sp.toNat xs ≤ totalSize.toNat) :
    let ltr := layArrangeLinear sp xs
    (∀ (k : Nat) (hk : k < xs.length),
      (ltr[k]'(by rw [layArrangeLinear_length]; exact hk)).toNat + (xs[k]'hk).toNat ≤ totalSize.toNat) ∧
    (∀ (k : Nat) (hk : k + 1 < xs.length),
      (ltr[k]'(by rw [layArrangeLinear_length]; omega)).toNat + (xs[k]'(by omega)).toNat + sp.toNat =
        (ltr[k + 1]'(by rw [layArrangeLinear_length]; exact hk)).toNat) := by
  cases xs with
  | nil =>
    exact ⟨fun k hk => by simp at hk, fun k hk => by simp at hk⟩
  | cons s rest =>
    cases rest with
    | nil =>
      simp only [layArrangeLinear, laySumWithSpacing, List.length_singleton] at hFits ⊢
      refine ⟨fun k hk => ?_, fun k hk => by omega⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.getElem_cons_zero]
      change 0 + s.toNat ≤ totalSize.toNat; omega
    | cons s2 tail =>
      simp only [laySumWithSpacing] at hFits
      have hsp_nat : (s + sp).toNat = s.toNat + sp.toNat := by
        change (s.toNat + sp.toNat) % 2 ^ 32 = s.toNat + sp.toNat
        exact Nat.mod_eq_of_lt (by omega)
      have hFits' : (s + sp).toNat + laySumWithSpacing sp.toNat (s2 :: tail) ≤ totalSize.toNat := by
        rw [hsp_nat]; omega
      obtain ⟨hb_a, hsep_a⟩ := layArrangeLinearAux_bounds sp (s + sp) totalSize (s2 :: tail) hTotalLt hFits'
      dsimp only at hb_a hsep_a ⊢
      have hlin : layArrangeLinear sp (s :: s2 :: tail) =
          0 :: layArrangeLinearAux sp (s + sp) (s2 :: tail) := rfl
      refine ⟨fun k hk => ?_, fun k hk => ?_⟩
      · cases k with
        | zero =>
          simp only [hlin, List.getElem_cons_zero]
          change 0 + s.toNat ≤ totalSize.toNat; omega
        | succ k' =>
          have hk' : k' < (s2 :: tail).length := by simp at hk ⊢; omega
          obtain ⟨_, hhi⟩ := hb_a k' hk'
          simp only [hlin, List.getElem_cons_succ]
          exact Nat.le_trans hhi hFits'
      · cases k with
        | zero =>
          simp only [hlin, List.getElem_cons_zero, List.getElem_cons_succ]
          have hhd : (layArrangeLinearAux sp (s + sp) (s2 :: tail))[0]'(by rw [layArrangeLinearAux_length]; simp) =
              s + sp := by
            cases tail <;> rfl
          rw [hhd]
          change 0 + s.toNat + sp.toNat = (s + sp).toNat; omega
        | succ k' =>
          have hk' : k' + 1 < (s2 :: tail).length := by simp at hk ⊢; omega
          simp only [hlin, List.getElem_cons_succ]
          exact hsep_a k' hk'

/-- Universal placement interval bounds for `layArrangePositions` in BOTH LTR and RTL:
for every child `k < sizes.size`, `pos[k] + sizes[k] ≤ totalSize` (every placed child interval
stays inside `[0, totalSize]`), and in LTR consecutive children are non-overlapping with spacing `sp`. -/
theorem layArrangePositions_bounds (sp totalSize : UInt32) (isLtr : Bool) (sizes : Array UInt32)
    (hTotalLt : totalSize.toNat < 2 ^ 31)
    (hFits : laySumWithSpacing sp.toNat sizes.toList ≤ totalSize.toNat) :
    let pos := layArrangePositions sp totalSize isLtr sizes
    (∀ (k : Nat) (hk : k < sizes.size),
      (pos[k]'(by rw [layArrangePositions_size]; exact hk)).toNat + (sizes[k]'hk).toNat ≤ totalSize.toNat) ∧
    (isLtr = true →
      ∀ (k : Nat) (hk : k + 1 < sizes.size),
        (pos[k]'(by rw [layArrangePositions_size]; omega)).toNat + (sizes[k]'(by omega)).toNat + sp.toNat =
          (pos[k + 1]'(by rw [layArrangePositions_size]; exact hk)).toNat) := by
  obtain ⟨hltr_b, hltr_sep⟩ := layArrangeLinear_bounds sp totalSize sizes.toList hTotalLt hFits
  unfold layArrangePositions
  dsimp only
  cases isLtr with
  | true =>
    simp only [↓reduceIte]
    refine ⟨fun k hk => ?_, fun _ k hk => ?_⟩
    · exact hltr_b k hk
    · exact hltr_sep k hk
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun k hk => ?_, fun h => by cases h⟩
    have hkl : k < sizes.toList.length := by simpa using hk
    have hkl_ltr : k < (layArrangeLinear sp sizes.toList).length := by rw [layArrangeLinear_length]; exact hkl
    have hget_map : ((((layArrangeLinear sp sizes.toList).zip sizes.toList).map
        (fun x => totalSize - (x.1 + x.2))).toArray[k]'(by
          simp only [List.size_toArray, List.length_map, List.length_zip, layArrangeLinear_length, Nat.min_self]
          exact hkl)) =
        totalSize - ((layArrangeLinear sp sizes.toList)[k]'hkl_ltr + sizes.toList[k]'hkl) := by
      simp [List.getElem_zip]
    rw [hget_map]
    let p := (layArrangeLinear sp sizes.toList)[k]'hkl_ltr
    let s := sizes.toList[k]'hkl
    have hps_le : p.toNat + s.toNat ≤ totalSize.toNat := hltr_b k hkl
    have hps_nat : (p + s).toNat = p.toNat + s.toNat := by
      have hmod : (p + s).toNat = (p.toNat + s.toNat) % 2 ^ 32 := rfl
      rw [hmod]
      exact Nat.mod_eq_of_lt (by omega)
    have hsub_nat : (totalSize - (p + s)).toNat = totalSize.toNat - (p.toNat + s.toNat) := by
      have hle : (p + s).toNat ≤ totalSize.toNat := by rw [hps_nat]; exact hps_le
      rw [univ_u32_sub_toNat hle, hps_nat]
    change (totalSize - (p + s)).toNat + (sizes[k]'hk).toNat ≤ totalSize.toNat
    rw [hsub_nat]
    have hsz_eq : sizes[k]'hk = s := rfl
    rw [hsz_eq]
    omega

/-- Accumulator state for the exact Pass-1 unweighted measurement loop of `RowColumnMeasurePolicyKt.measure`. -/
structure LayRowColAcc where
  fixedSpace : UInt32
  crossAxisSpace : UInt32
  spaceAfterLast : UInt32
  mainSizes : Array UInt32
  placeables : Array LayVal
  measuredLog : List (Nat × UInt64)

/-- One iteration of `RowColumnMeasurePolicyKt.measure` Pass 1 for an unweighted child (`parentData? = none`). -/
def layRowColStep (isRow : Bool) (mainMax crossMax sp : UInt32)
    (acc : LayRowColAcc) (idx : Nat) (ch : LayChildSpec) : LayRowColAcc :=
  let rem := mainMax - acc.fixedSpace
  let childC := if isRow then layConstraints 0 rem 0 crossMax
                else layConstraints 0 crossMax 0 rem
  let mw := layConstrainWidth childC ch.width
  let mh := layConstrainHeight childC ch.height
  let pMain := if isRow then mw else mh
  let pCross := if isRow then mh else mw
  let remAfter := rem - pMain
  let spAfter := layMinI32 sp remAfter
  { fixedSpace := acc.fixedSpace + pMain + spAfter
    crossAxisSpace := layMaxI32 acc.crossAxisSpace pCross
    spaceAfterLast := spAfter
    mainSizes := acc.mainSizes.setIfInBounds idx pMain
    placeables := acc.placeables.setIfInBounds idx (.ext (.placeable ch.id mw mh none))
    measuredLog := acc.measuredLog ++ [(ch.id, childC)] }

/-- Recursive Pass-1 fold over a slice of children starting at index `i`. -/
def layRowColPass1 (isRow : Bool) (mainMax crossMax sp : UInt32)
    (acc : LayRowColAcc) (i : Nat) : List LayChildSpec → LayRowColAcc
  | [] => acc
  | ch :: rest =>
    layRowColPass1 isRow mainMax crossMax sp (layRowColStep isRow mainMax crossMax sp acc i ch) (i + 1) rest

/-- Loop invariant preserved by every step of `layRowColStep`:
- `0 ≤ fixedSpace ≤ mainMax` (no overflow, even when children exceed `mainMax`!)
- `0 ≤ spaceAfterLast ≤ fixedSpace` (post-loop subtraction never underflows!)
- `0 ≤ crossAxisSpace ≤ crossMax` (cross-axis max always respects `crossMax`!). -/
private theorem layRowColStep_invariants (isRow : Bool) (mainMax crossMax sp : UInt32)
    (acc : LayRowColAcc) (idx : Nat) (ch : LayChildSpec)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31)
    (hFixedLe : acc.fixedSpace.toNat ≤ mainMax.toNat)
    (hCrossLe : acc.crossAxisSpace.toNat ≤ crossMax.toNat) :
    let acc' := layRowColStep isRow mainMax crossMax sp acc idx ch
    let rem := mainMax - acc.fixedSpace
    let childC := if isRow then layConstraints 0 rem 0 crossMax
                  else layConstraints 0 crossMax 0 rem
    let mw := layConstrainWidth childC ch.width
    let mh := layConstrainHeight childC ch.height
    let pMain := if isRow then mw else mh
    let pCross := if isRow then mh else mw
    rem.toNat = mainMax.toNat - acc.fixedSpace.toNat ∧
    pMain.toNat ≤ rem.toNat ∧
    pCross.toNat ≤ crossMax.toNat ∧
    acc'.fixedSpace.toNat ≤ mainMax.toNat ∧
    acc'.spaceAfterLast.toNat ≤ acc'.fixedSpace.toNat ∧
    acc'.crossAxisSpace.toNat ≤ crossMax.toNat ∧
    (rem - pMain).toNat = rem.toNat - pMain.toNat := by
  intro acc' rem childC mw mh pMain pCross
  have hrem_nat : rem.toNat = mainMax.toNat - acc.fixedSpace.toNat :=
    univ_u32_sub_toNat hFixedLe
  have hrem_lt : rem.toNat < 2 ^ 31 := by omega
  have hc_some : (if isRow then layConstraints? 0 rem 0 crossMax else layConstraints? 0 crossMax 0 rem) = some childC := by
    cases isRow with
    | true => exact layConstraints?_of_subrange_row mainMax crossMax rem hValid hBudget hFinMain hMainLt hCrossLt (by omega)
    | false => exact layConstraints?_of_subrange_col mainMax crossMax rem hValid hBudget hFinMain hMainLt hCrossLt (by omega)
  have hchild_valid : layValidBounds (if isRow then 0 else 0) (if isRow then rem else crossMax)
      (if isRow then 0 else 0) (if isRow then crossMax else rem) = true ∧
      layConstraintsFitsBudget (if isRow then 0 else 0) (if isRow then rem else crossMax)
      (if isRow then 0 else 0) (if isRow then crossMax else rem) = true := by
    cases isRow with
    | true =>
      simp only [↓reduceIte] at hc_some ⊢
      unfold layConstraints? at hc_some
      split at hc_some
      · rename_i h; exact Bool.and_eq_true _ _ |>.mp h
      · cases hc_some
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hc_some ⊢
      unfold layConstraints? at hc_some
      split at hc_some
      · rename_i h; exact Bool.and_eq_true _ _ |>.mp h
      · cases hc_some
  have hrt : layGetMinWidth childC = 0 ∧ layGetMinHeight childC = 0 ∧
      layGetMaxWidth childC = (if isRow then rem else crossMax) ∧
      layGetMaxHeight childC = (if isRow then crossMax else rem) := by
    cases isRow with
    | true =>
      obtain ⟨h1, h2, h3, h4⟩ := layConstraints_roundtrip 0 rem 0 crossMax hchild_valid.1 hchild_valid.2
      exact ⟨h1, h3, h2, h4⟩
    | false =>
      obtain ⟨h1, h2, h3, h4⟩ := layConstraints_roundtrip 0 crossMax 0 rem hchild_valid.1 hchild_valid.2
      exact ⟨h1, h3, h2, h4⟩
  have hmw_ge0 : (0#32).sle mw.toBitVec = true := by
    have hle : (layGetMinWidth childC).toBitVec.sle (layGetMaxWidth childC).toBitVec = true := by
      rw [hrt.1, hrt.2.2.1]
      cases isRow with
      | true => exact (lay_sle_zero_iff_toNat_lt rem).mpr hrem_lt
      | false => exact (lay_sle_zero_iff_toNat_lt crossMax).mpr hCrossLt
    have hg := layConstrainWidth_ge_min childC ch.width hle
    rw [hrt.1] at hg; exact hg
  have hmh_ge0 : (0#32).sle mh.toBitVec = true := by
    have hle : (layGetMinHeight childC).toBitVec.sle (layGetMaxHeight childC).toBitVec = true := by
      rw [hrt.2.1, hrt.2.2.2]
      cases isRow with
      | true => exact (lay_sle_zero_iff_toNat_lt crossMax).mpr hCrossLt
      | false => exact (lay_sle_zero_iff_toNat_lt rem).mpr hrem_lt
    have hg := layConstrainHeight_ge_min childC ch.height hle
    rw [hrt.2.1] at hg; exact hg
  have hmw_lt31 : mw.toNat < 2 ^ 31 := (lay_sle_zero_iff_toNat_lt mw).mp hmw_ge0
  have hmh_lt31 : mh.toNat < 2 ^ 31 := (lay_sle_zero_iff_toNat_lt mh).mp hmh_ge0
  have hpMain_le : pMain.toNat ≤ rem.toNat := by
    dsimp only [pMain]
    cases isRow with
    | true =>
      have hle := layConstrainWidth_le_max childC ch.width
      rw [hrt.2.2.1] at hle; simp only [↓reduceIte] at hle ⊢
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hmw_lt31, Jvm.u32_toInt_eq_toNat hrem_lt] at hle; omega
    | false =>
      have hle := layConstrainHeight_le_max childC ch.height
      rw [hrt.2.2.2] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hmh_lt31, Jvm.u32_toInt_eq_toNat hrem_lt] at hle; omega
  have hpCross_le : pCross.toNat ≤ crossMax.toNat := by
    dsimp only [pCross]
    cases isRow with
    | true =>
      have hle := layConstrainHeight_le_max childC ch.height
      rw [hrt.2.2.2] at hle; simp only [↓reduceIte] at hle ⊢
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hmh_lt31, Jvm.u32_toInt_eq_toNat hCrossLt] at hle; omega
    | false =>
      have hle := layConstrainWidth_le_max childC ch.width
      rw [hrt.2.2.1] at hle; simp only [Bool.false_eq_true, ↓reduceIte] at hle ⊢
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hmw_lt31, Jvm.u32_toInt_eq_toNat hCrossLt] at hle; omega
  have hremAfter_nat : (rem - pMain).toNat = rem.toNat - pMain.toNat :=
    univ_u32_sub_toNat hpMain_le
  have hremAfter_lt31 : (rem - pMain).toNat < 2 ^ 31 := by omega
  have hspAfter_ge0 : (0#32).sle (layMinI32 sp (rem - pMain)).toBitVec = true :=
    layMinI32_ge_of_ge ((lay_sle_zero_iff_toNat_lt sp).mpr hSpLt) ((lay_sle_zero_iff_toNat_lt _).mpr hremAfter_lt31)
  have hspAfter_lt31 : (layMinI32 sp (rem - pMain)).toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt _).mp hspAfter_ge0
  have hspAfter_le : (layMinI32 sp (rem - pMain)).toNat ≤ (rem - pMain).toNat := by
    have hle := layMinI32_le_right sp (rem - pMain)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hspAfter_lt31, Jvm.u32_toInt_eq_toNat hremAfter_lt31] at hle
    omega
  have hfixed_nat : (acc.fixedSpace + pMain + layMinI32 sp (rem - pMain)).toNat =
      acc.fixedSpace.toNat + pMain.toNat + (layMinI32 sp (rem - pMain)).toNat := by
    have h1 : (acc.fixedSpace + pMain).toNat = acc.fixedSpace.toNat + pMain.toNat := by
      change (acc.fixedSpace.toNat + pMain.toNat) % 2 ^ 32 = acc.fixedSpace.toNat + pMain.toNat
      exact Nat.mod_eq_of_lt (by omega)
    change ((acc.fixedSpace + pMain).toNat + (layMinI32 sp (rem - pMain)).toNat) % 2 ^ 32 = _
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)
  have hcross_ge0 : (0#32).sle (layMaxI32 acc.crossAxisSpace pCross).toBitVec = true :=
    lay_sle_trans ((lay_sle_zero_iff_toNat_lt acc.crossAxisSpace).mpr (by omega)) (layMaxI32_ge_left _ _)
  have hcross_lt31 : (layMaxI32 acc.crossAxisSpace pCross).toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt _).mp hcross_ge0
  have hcross_le' : (layMaxI32 acc.crossAxisSpace pCross).toNat ≤ crossMax.toNat := by
    have hle : (layMaxI32 acc.crossAxisSpace pCross).toBitVec.sle crossMax.toBitVec = true :=
      layMaxI32_le_of_le
        (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hCrossLt]; omega)
        (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hCrossLt]; omega)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hcross_lt31, Jvm.u32_toInt_eq_toNat hCrossLt] at hle
    omega
  refine ⟨hrem_nat, hpMain_le, hpCross_le, ?_, ?_, hcross_le', hremAfter_nat⟩
  · change (acc.fixedSpace + pMain + layMinI32 sp (rem - pMain)).toNat ≤ mainMax.toNat
    rw [hfixed_nat]; omega
  · change (layMinI32 sp (rem - pMain)).toNat ≤ (acc.fixedSpace + pMain + layMinI32 sp (rem - pMain)).toNat
    rw [hfixed_nat]; omega

/-- Inductive invariants for the entire `layRowColPass1` loop over arbitrary remaining children. -/
private theorem layRowColPass1_invariants (isRow : Bool) (mainMax crossMax sp : UInt32)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31) :
    ∀ (xs : List LayChildSpec) (acc : LayRowColAcc) (i : Nat),
      acc.fixedSpace.toNat ≤ mainMax.toNat →
      acc.spaceAfterLast.toNat ≤ acc.fixedSpace.toNat →
      acc.crossAxisSpace.toNat ≤ crossMax.toNat →
      let fin := layRowColPass1 isRow mainMax crossMax sp acc i xs
      fin.fixedSpace.toNat ≤ mainMax.toNat ∧
      fin.spaceAfterLast.toNat ≤ fin.fixedSpace.toNat ∧
      fin.crossAxisSpace.toNat ≤ crossMax.toNat := by
  intro xs
  induction xs with
  | nil =>
    intro acc i h1 h2 h3
    exact ⟨h1, h2, h3⟩
  | cons ch rest ih =>
    intro acc i h1 _ h3
    have ⟨_, _, _, h1', h2', h3', _⟩ :=
      layRowColStep_invariants isRow mainMax crossMax sp acc i ch hValid hBudget hFinMain hMainLt hCrossLt hSpLt h1 h3
    exact ih (layRowColStep isRow mainMax crossMax sp acc i ch) (i + 1) h1' h2' h3'

/-! ### Non-Overflow Exact Characterization of `layRowColPass1` -/

/-- Exact sum, max, and unclamped sizes of `layRowColPass1` when all children fit without overflow:
`fixedSpace_final = (∑ c.main) + (N - 1) * sp` and `crossAxisSpace = max_{c} c.cross`. -/
private theorem layRowColPass1_exact_noOverflow (isRow : Bool) (mainMax crossMax sp : UInt32)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31) :
    ∀ (xs : List LayChildSpec) (acc : LayRowColAcc) (i : Nat),
      (∀ ch ∈ xs, (layChildMain isRow ch).toNat < 2 ^ 31 ∧
                  (layChildCross isRow ch).toNat ≤ crossMax.toNat) →
      acc.fixedSpace.toNat + laySumWithSpacing sp.toNat (xs.map (layChildMain isRow)) ≤ mainMax.toNat →
      acc.spaceAfterLast.toNat ≤ acc.fixedSpace.toNat →
      acc.crossAxisSpace.toNat ≤ crossMax.toNat →
      i + xs.length = acc.mainSizes.size →
      let fin := layRowColPass1 isRow mainMax crossMax sp acc i xs
      fin.mainSizes.size = acc.mainSizes.size ∧
      (xs ≠ [] →
        (fin.fixedSpace - fin.spaceAfterLast).toNat =
          acc.fixedSpace.toNat + laySumWithSpacing sp.toNat (xs.map (layChildMain isRow))) ∧
      fin.crossAxisSpace = layFoldMax (layChildCross isRow) acc.crossAxisSpace xs ∧
      (∀ (k : Nat), k < i → fin.mainSizes[k]? = acc.mainSizes[k]?) ∧
      (∀ (j : Nat) (hj : j < xs.length),
        fin.mainSizes[i + j]? = some (layChildMain isRow (xs[j]'hj))) := by
  intro xs
  induction xs with
  | nil =>
    intro acc i _ _ _ _ _
    exact ⟨rfl, fun h => absurd rfl h, rfl, fun _ _ => rfl, fun j hj => by simp at hj⟩
  | cons ch rest ih =>
    intro acc i hCh hFit hSpLe hCrLe hSz
    have hCh0 := hCh ch List.mem_cons_self
    have hFixedLe : acc.fixedSpace.toNat ≤ mainMax.toNat := by omega
    let rem := mainMax - acc.fixedSpace
    have hrem_nat : rem.toNat = mainMax.toNat - acc.fixedSpace.toNat :=
      univ_u32_sub_toNat hFixedLe
    have hrem_lt : rem.toNat < 2 ^ 31 := by omega
    -- Compute unclamped child size
    let childC := if isRow then layConstraints 0 rem 0 crossMax else layConstraints 0 crossMax 0 rem
    have hMainLeRem : (layChildMain isRow ch).toNat ≤ rem.toNat := by
      cases rest with
      | nil => simp only [List.map_cons, List.map_nil, laySumWithSpacing] at hFit; omega
      | cons ch2 tl => simp only [List.map_cons, laySumWithSpacing] at hFit; omega
    have hc_some : (if isRow then layConstraints? 0 rem 0 crossMax else layConstraints? 0 crossMax 0 rem) = some childC := by
      cases isRow with
      | true => exact layConstraints?_of_subrange_row mainMax crossMax rem hValid hBudget hFinMain hMainLt hCrossLt (by omega)
      | false => exact layConstraints?_of_subrange_col mainMax crossMax rem hValid hBudget hFinMain hMainLt hCrossLt (by omega)
    have hrt : layGetMinWidth childC = 0 ∧ layGetMinHeight childC = 0 ∧
        layGetMaxWidth childC = (if isRow then rem else crossMax) ∧
        layGetMaxHeight childC = (if isRow then crossMax else rem) := by
      cases isRow with
      | true =>
        simp only [↓reduceIte] at hc_some
        unfold layConstraints? at hc_some
        split at hc_some
        · rename_i hv; obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hv
          obtain ⟨a, b, c, d⟩ := layConstraints_roundtrip 0 rem 0 crossMax h1 h2
          exact ⟨a, c, b, d⟩
        · cases hc_some
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hc_some
        unfold layConstraints? at hc_some
        split at hc_some
        · rename_i hv; obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hv
          obtain ⟨a, b, c, d⟩ := layConstraints_roundtrip 0 crossMax 0 rem h1 h2
          exact ⟨a, c, b, d⟩
        · cases hc_some
    have hmw_eq : layConstrainWidth childC ch.width = ch.width := by
      unfold layConstrainWidth
      rw [hrt.1, hrt.2.2.1]
      cases isRow with
      | true =>
        simp only [↓reduceIte]
        have hw_lt : ch.width.toNat < 2 ^ 31 := hCh0.1
        exact layFastCoerceIn_eq_of_bounds ((lay_sle_zero_iff_toNat_lt _).mpr hw_lt)
          (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hw_lt, Jvm.u32_toInt_eq_toNat hrem_lt]; exact Int.ofNat_le.mpr hMainLeRem)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hw_le : ch.width.toNat ≤ crossMax.toNat := hCh0.2
        have hw_lt : ch.width.toNat < 2 ^ 31 := by omega
        exact layFastCoerceIn_eq_of_bounds ((lay_sle_zero_iff_toNat_lt _).mpr hw_lt)
          (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hw_lt, Jvm.u32_toInt_eq_toNat hCrossLt]; exact Int.ofNat_le.mpr hw_le)
    have hmh_eq : layConstrainHeight childC ch.height = ch.height := by
      unfold layConstrainHeight
      rw [hrt.2.1, hrt.2.2.2]
      cases isRow with
      | true =>
        simp only [↓reduceIte]
        have hh_le : ch.height.toNat ≤ crossMax.toNat := hCh0.2
        have hh_lt : ch.height.toNat < 2 ^ 31 := by omega
        exact layFastCoerceIn_eq_of_bounds ((lay_sle_zero_iff_toNat_lt _).mpr hh_lt)
          (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hh_lt, Jvm.u32_toInt_eq_toNat hCrossLt]; exact Int.ofNat_le.mpr hh_le)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hh_lt : ch.height.toNat < 2 ^ 31 := hCh0.1
        exact layFastCoerceIn_eq_of_bounds ((lay_sle_zero_iff_toNat_lt _).mpr hh_lt)
          (by rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hh_lt, Jvm.u32_toInt_eq_toNat hrem_lt]; exact Int.ofNat_le.mpr hMainLeRem)
    let acc1 := layRowColStep isRow mainMax crossMax sp acc i ch
    have hpMain_eq : (if isRow then layConstrainWidth childC ch.width else layConstrainHeight childC ch.height) =
        layChildMain isRow ch := by
      rw [hmw_eq, hmh_eq]; rfl
    have hpCross_eq : (if isRow then layConstrainHeight childC ch.height else layConstrainWidth childC ch.width) =
        layChildCross isRow ch := by
      rw [hmw_eq, hmh_eq]; rfl
    have hinv := layRowColStep_invariants isRow mainMax crossMax sp acc i ch hValid hBudget hFinMain hMainLt hCrossLt hSpLt hFixedLe hCrLe
    have hacc1_cross : acc1.crossAxisSpace = layMaxI32 acc.crossAxisSpace (layChildCross isRow ch) := by
      unfold acc1 layRowColStep; dsimp only; rw [hpCross_eq]
    have hi_lt : i < acc.mainSizes.size := by simp at hSz; omega
    have hacc1_sizes : acc1.mainSizes = acc.mainSizes.set i (layChildMain isRow ch) hi_lt := by
      unfold acc1 layRowColStep; dsimp only; rw [hpMain_eq]
      simp [Array.setIfInBounds, hi_lt]
    have hacc1_sz : acc1.mainSizes.size = acc.mainSizes.size := by
      rw [hacc1_sizes]; simp
    cases rest with
    | nil =>
      simp only [layRowColPass1, List.map_cons, List.map_nil, laySumWithSpacing, layFoldMax_cons, layFoldMax_nil]
      refine ⟨hacc1_sz, fun _ => ?_, hacc1_cross, fun k hk => ?_, fun j hj => ?_⟩
      · have hfix_sub : acc1.fixedSpace - acc1.spaceAfterLast = acc.fixedSpace + layChildMain isRow ch := by
          unfold acc1 layRowColStep; dsimp only; rw [hpMain_eq]
          apply UInt32.toBitVec_inj.mp; simp
        rw [hfix_sub]
        change (acc.fixedSpace.toNat + (layChildMain isRow ch).toNat) % 2 ^ 32 = _
        exact Nat.mod_eq_of_lt (by omega)
      · rw [hacc1_sizes, Array.getElem?_set_ne hi_lt (by omega)]
      · have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        rw [Nat.add_zero, hacc1_sizes, Array.getElem?_set_self]
        rfl
    | cons ch2 tl =>
      simp only [List.map_cons, laySumWithSpacing] at hFit
      have hremAfter_ge_sp : sp.toNat ≤ (rem - layChildMain isRow ch).toNat := by
        rw [univ_u32_sub_toNat hMainLeRem]; omega
      have hspAfter_eq : layMinI32 sp (rem - layChildMain isRow ch) = sp := by
        unfold layMinI32
        have hremA_lt : (rem - layChildMain isRow ch).toNat < 2 ^ 31 := by
          rw [univ_u32_sub_toNat hMainLeRem]; omega
        by_cases hlt : sp.toBitVec.slt (rem - layChildMain isRow ch).toBitVec = true
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
          have hge : (rem - layChildMain isRow ch).toNat ≤ sp.toNat := by
            rw [BitVec.slt_eq_decide, decide_eq_true_eq,
              Jvm.u32_toInt_eq_toNat hSpLt, Jvm.u32_toInt_eq_toNat hremA_lt] at hlt; omega
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change (rem - layChildMain isRow ch).toNat = sp.toNat; omega
      have hacc1_fixed_nat : acc1.fixedSpace.toNat =
          acc.fixedSpace.toNat + (layChildMain isRow ch).toNat + sp.toNat := by
        have hfix : acc1.fixedSpace = acc.fixedSpace + layChildMain isRow ch + sp := by
          unfold acc1 layRowColStep; dsimp only; rw [hpMain_eq, hspAfter_eq]
        rw [hfix]
        have h1 : (acc.fixedSpace + layChildMain isRow ch).toNat =
            acc.fixedSpace.toNat + (layChildMain isRow ch).toNat := by
          change (acc.fixedSpace.toNat + (layChildMain isRow ch).toNat) % 2 ^ 32 = _
          exact Nat.mod_eq_of_lt (by omega)
        change ((acc.fixedSpace + layChildMain isRow ch).toNat + sp.toNat) % 2 ^ 32 = _
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      have hFit' : acc1.fixedSpace.toNat + laySumWithSpacing sp.toNat ((ch2 :: tl).map (layChildMain isRow)) ≤ mainMax.toNat := by
        rw [hacc1_fixed_nat]; simp only [List.map_cons]; omega
      obtain ⟨hsz_ih, hfix_ih, hcr_ih, hprev_ih, hcur_ih⟩ :=
        ih acc1 (i + 1) (fun c hc => hCh c (List.mem_cons_of_mem ch hc))
          hFit' hinv.2.2.2.2.1 hinv.2.2.2.2.2.1 (by simp at hSz ⊢; omega)
      have hpass_step : layRowColPass1 isRow mainMax crossMax sp acc i (ch :: ch2 :: tl) =
          layRowColPass1 isRow mainMax crossMax sp acc1 (i + 1) (ch2 :: tl) := rfl
      have hfold_step : layFoldMax (layChildCross isRow) acc.crossAxisSpace (ch :: ch2 :: tl) =
          layFoldMax (layChildCross isRow) acc1.crossAxisSpace (ch2 :: tl) := by
        rw [layFoldMax_cons, hacc1_cross]
      dsimp only
      rw [hpass_step, hfold_step]
      refine ⟨by rw [hsz_ih, hacc1_sz], fun _ => ?_, hcr_ih, fun k hk => ?_, fun j hj => ?_⟩
      · have hne : ch2 :: tl ≠ [] := by intro h; cases h
        rw [hfix_ih hne, hacc1_fixed_nat]
        simp only [List.map_cons, laySumWithSpacing]
        omega
      · rw [hprev_ih k (by omega), hacc1_sizes, Array.getElem?_set_ne hi_lt (by omega)]
      · cases j with
        | zero =>
          simp only [Nat.add_zero]
          rw [hprev_ih i (by omega), hacc1_sizes, Array.getElem?_set_self]
          rfl
        | succ j' =>
          have hj' : j' < (ch2 :: tl).length := by simp at hj ⊢; omega
          have hidx : i + (j' + 1) = (i + 1) + j' := by omega
          rw [hidx]
          exact hcur_ih j' hj'

/-! ### Bytecode Stepping Helpers & Inductive Loop for `RowColumnMeasurePolicyKt.measure` -/

private theorem univ_ifge_branch {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem univ_fcmpl_ifle_branch {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : Float32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : ¬ (b < a)) :
    Jvm.runJvmResFast layHooks (f1 + 2) prog pc (.fcmpl :: .ifle target :: rest)
        ⟨pc, .f32 b :: .f32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl]
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  have hle : (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 = true := by
    by_cases h2 : (a == b) = true <;> simp [h, h2]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, hle]

private theorem univ_step_createConstraints_default {f pc : Nat} {prog rest : List JvmInstr}
    {isRow : Bool} {sp mn cn mx cx : UInt32} {c : UInt64}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (hc : (if isRow then layConstraints? mn mx cn cx else layConstraints? cn cx mn mx) = some c) :
    Jvm.runJvmResFast layHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/foundation/layout/RowColumnMeasurePolicy"
          "createConstraints-xF2OJ5Q$default"
          "(Landroidx/compose/foundation/layout/RowColumnMeasurePolicy;IIIIZILjava/lang/Object;)J" :: rest)
        ⟨pc, .null :: .i32 16 :: .i32 0 :: .i32 cx :: .i32 mx :: .i32 cn :: .i32 mn ::
          .ext (.rowColumnPolicy isRow sp) :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f prog (pc + 1) rest ⟨pc + 1, .i64 c :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) ?_ rfl
  change (match (if isRow then layConstraints? mn mx cn cx else layConstraints? cn cx mn mx) with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 v :: srest) locs jh hp))
    | none => Sum.inr none) = _
  rw [hc]

private theorem univ_u32_sub_zero (x : UInt32) : x - 0 = x := by
  apply UInt32.toBitVec_inj.mp; simp

private theorem univ_u32_add_zero (x : UInt32) : x + 0 = x := by
  apply UInt32.toBitVec_inj.mp; simp

/-- Concrete local-variable frame for Pass 1 of `RowColumnMeasurePolicyKt.measure` at PC 28. -/
private def rowColPass1Locals (isRow isLtr : Bool) (mainMin crossMin mainMax crossMax sp : UInt32)
    (children : List LayChildSpec) (fixedSpace crossSpace spAfter : UInt32) (i : Nat)
    (v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 : LayVal) : Nat → LayVal
  | 0 => .ext (.rowColumnPolicy isRow sp)
  | 1 => .i32 mainMin
  | 2 => .i32 crossMin
  | 3 => .i32 mainMax
  | 4 => .i32 crossMax
  | 5 => .i32 sp
  | 6 => .ext (.measureScope isLtr)
  | 7 => .ext (.measurableList children)
  | 8 => .heapRef 0
  | 9 => .i32 0
  | 10 => .i32 (UInt32.ofNat children.length)
  | 11 => .null
  | 12 => .i32 0
  | 13 => .i64 (layI2L sp)
  | 15 => .f32 (Float32.ofBits 0)
  | 16 => .i32 fixedSpace
  | 17 => .i32 crossSpace
  | 18 => .i32 0
  | 19 => .i32 0
  | 20 => .i32 (UInt32.ofNat children.length)
  | 21 => .heapRef 1
  | 22 => .i32 0
  | 23 => .i32 0
  | 24 => .i32 spAfter
  | 25 => .i32 (UInt32.ofNat i)
  | 26 => v26
  | 27 => v27
  | 28 => v28
  | 29 => v29
  | 30 => v30
  | 31 => v31
  | 32 => v32
  | 33 => v33
  | 34 => v34
  | 35 => v35
  | 36 => v36
  | _ => .i32 0

private theorem univ_if_icmpne_fall {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = true) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons layHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

/-- Handles PC 66 -> PC 93 (`crossAxisDesiredSize = null` when `parentData = null`) uniformly for
both finite and `Infinity` `crossMax`. -/
private theorem rowCol_crossDesired_to_93 {F : Nat} {crossMax : UInt32}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h27 : locs 27 = .null) :
    ∃ d, d ≤ 6 ∧
      Jvm.runJvmResFast layHooks (F + 7) RowColumnMeasurePolicyKt_measure_prog 66
        (RowColumnMeasurePolicyKt_measure_prog.drop 66)
        ⟨66, [.i32 layInfinity, .i32 crossMax], locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks (F + (7 - d)) RowColumnMeasurePolicyKt_measure_prog 93
        (RowColumnMeasurePolicyKt_measure_prog.drop 93)
        ⟨93, [.null], locs, jh, hp⟩ := by
  let prog := RowColumnMeasurePolicyKt_measure_prog
  cases hinf : (crossMax == layInfinity) with
  | true =>
    refine ⟨3, by omega, ?_⟩
    have hbr : Jvm.runJvmResFast layHooks (F + 7) prog 66 (prog.drop 66)
        ⟨66, [.i32 layInfinity, .i32 crossMax], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 6) prog 67 (prog.drop 67) ⟨67, [], locs, jh, hp⟩ :=
      univ_if_icmpne_fall hinf
    have h67 : Jvm.stepFastUntil layHooks 93 (F + 6) prog 67 (prog.drop 67) ⟨67, [], locs, jh, hp⟩ =
        some (F + 4, prog.drop 93, ⟨93, [.null], locs, jh, hp⟩) := by jvm_rfl
    rw [hbr, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h67]
  | false =>
    refine ⟨6, by omega, ?_⟩
    have hbr : Jvm.runJvmResFast layHooks (F + 7) prog 66 (prog.drop 66)
        ⟨66, [.i32 layInfinity, .i32 crossMax], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 6) prog 69 (prog.drop 69) ⟨69, [], locs, jh, hp⟩ :=
      univ_if_icmpne_branch hinf
    have s69 : Jvm.runJvmResFast layHooks (F + 6) prog 69 (prog.drop 69) ⟨69, [], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 5) prog 70 (prog.drop 70) ⟨70, [.null], locs, jh, hp⟩ :=
      Jvm.runJvmResFast_step_of_stepInstr layHooks (f := F + 5) (pc := 69) (prog := prog)
        (instr := .aload 27) (rest := prog.drop 70)
        (st := ⟨69, [], locs, jh, hp⟩) (st' := ⟨70, [.null], locs, jh, hp⟩)
        rfl (fun h => by cases h.1) (by dsimp only [Jvm.stepInstr]; rw [h27]) rfl
    have h70 : Jvm.stepFastUntil layHooks 93 (F + 5) prog 70 (prog.drop 70) ⟨70, [.null], locs, jh, hp⟩ =
        some (F + 1, prog.drop 93, ⟨93, [.null], locs, jh, hp⟩) := by jvm_rfl
    rw [hbr, s69, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h70]

/-- Inductive Pass-1 loop theorem for `RowColumnMeasurePolicyKt_measure_prog` (579 instructions)
starting at PC 28 over arbitrary remaining unweighted children `rem = children.length - i`. -/
private theorem rowColumnMeasurePolicyKt_measure_pass1_loop
    (isRow isLtr : Bool) (mainMin crossMin mainMax crossMax sp : UInt32)
    (children : List LayChildSpec) (hsz : children.length < 2 ^ 31)
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0))
    (hNoPd : ∀ ch ∈ children, ch.parentData? = none)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31) :
    ∀ (rem i extraFuel : Nat) (acc : LayRowColAcc)
      (v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 : LayVal),
      i + rem = children.length →
      acc.placeables.size = children.length →
      acc.mainSizes.size = children.length →
      (∀ (k : Nat), i ≤ k → k < children.length → acc.placeables[k]? = some .null) →
      acc.fixedSpace.toNat ≤ mainMax.toNat →
      acc.spaceAfterLast.toNat ≤ acc.fixedSpace.toNat →
      acc.crossAxisSpace.toNat ≤ crossMax.toNat →
      let jh : Jvm.JvmHeap LayExt := {
        objects := #[
          .objArray "androidx/compose/ui/layout/Placeable" acc.placeables,
          .intArray acc.mainSizes
        ]
      }
      let fin := layRowColPass1 isRow mainMax crossMax sp acc i (children.drop i)
      let finalFixed := fin.fixedSpace - fin.spaceAfterLast
      let mainSz := layMaxI32 finalFixed mainMin
      let crossSz := layMaxI32 fin.crossAxisSpace (layMaxI32 crossMin 0)
      let w := if isRow then mainSz else crossSz
      let h := if isRow then crossSz else mainSz
      let tag := if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"
      let pos := layArrangePositions sp mainSz (if isRow then isLtr else true) fin.mainSizes
      ∃ endSt,
        Jvm.runJvmResFast layHooks (extraFuel + (135 * rem + 75)) RowColumnMeasurePolicyKt_measure_prog 28
          (RowColumnMeasurePolicyKt_measure_prog.drop 28)
          ⟨28, [], rowColPass1Locals isRow isLtr mainMin crossMin mainMax crossMax sp children
            acc.fixedSpace acc.crossAxisSpace acc.spaceAfterLast i
            v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36,
            jh, { measuredLog := acc.measuredLog }⟩ =
          some (.ext (.measureResult w h tag), endSt) ∧
        endSt.heap.arrangedPositions = [pos] ∧
        endSt.heap.measuredLog = fin.measuredLog ∧
        endSt.jvmHeap.get? 0 = some (.objArray "androidx/compose/ui/layout/Placeable" fin.placeables) := by
  intro rem
  let prog := RowColumnMeasurePolicyKt_measure_prog
  induction rem with
  | zero =>
    intro i extraFuel acc v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 hlen hpsz hmsz _ hFixedLe hSpLe _
    have hieq : i = children.length := by omega
    subst hieq
    have hdrop : children.drop children.length = [] := List.drop_length
    simp only [hdrop, layRowColPass1]
    let locs := rowColPass1Locals isRow isLtr mainMin crossMin mainMax crossMax sp children
      acc.fixedSpace acc.crossAxisSpace acc.spaceAfterLast children.length
      v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc.placeables, .intArray acc.mainSizes]
    }
    let hp : LayHeap := { measuredLog := acc.measuredLog }
    let finalFixed := acc.fixedSpace - acc.spaceAfterLast
    have hff_nat : finalFixed.toNat = acc.fixedSpace.toNat - acc.spaceAfterLast.toNat :=
      univ_u32_sub_toNat hSpLe
    have hff_ge0 : (0#32).sle (finalFixed + 0).toBitVec = true := by
      rw [univ_u32_add_zero]
      exact (lay_sle_zero_iff_toNat_lt _).mpr (by omega)
    have hslt_n : (UInt32.ofNat children.length).toBitVec.slt 0#32 = false :=
      Jvm.ui32_slt_zero_of_lt _ hsz
    have hlen_nat : (UInt32.ofNat children.length).toNat = children.length :=
      Jvm.ui32_ofNat_toNat_of_lt _ hsz
    let mainSz := layMaxI32 finalFixed mainMin
    let crossSz := layMaxI32 acc.crossAxisSpace (layMaxI32 crossMin 0)
    let pos := layArrangePositions sp mainSz (if isRow then isLtr else true) acc.mainSizes
    -- PC 28 -> 30 (2 steps)
    have h28_30 : Jvm.stepFastUntil layHooks 30 (extraFuel + 75) prog 28 (prog.drop 28)
        ⟨28, [], locs, jh, hp⟩ =
        some (extraFuel + 73, prog.drop 30,
          ⟨30, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩) := by
      jvm_rfl
    -- PC 191 -> 542 (20 steps)
    let locs542 := layStores locs [(25, .i32 0), (16, .i32 finalFixed), (27, .i32 (finalFixed + 0)),
      (28, .i32 0), (29, .i32 0)]
    have h191_542 : Jvm.stepFastUntil layHooks 542 (extraFuel + 72) prog 191 (prog.drop 191)
        ⟨191, [], locs, jh, hp⟩ =
        some (extraFuel + 52, prog.drop 542, ⟨542, [.i32 (finalFixed + 0)], locs542, jh, hp⟩) := by
      jvm_rfl
    -- PC 545 -> 558 (13 steps)
    let locs558 := layStores locs542 [(26, .i32 (layMaxI32 (finalFixed + 0) mainMin)),
      (27, .i32 (layMaxI32 acc.crossAxisSpace (layMaxI32 crossMin (0 + 0))))]
    have h545_558 : Jvm.stepFastUntil layHooks 558 (extraFuel + 51) prog 545 (prog.drop 545)
        ⟨545, [], locs542, jh, hp⟩ =
        some (extraFuel + 38, prog.drop 558, ⟨558, [.i32 (UInt32.ofNat children.length)], locs558, jh, hp⟩) := by
      jvm_rfl
    let jh2 : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc.placeables,
        .intArray acc.mainSizes, .intArray (Array.replicate children.length 0)]
    }
    have hjh2 : (jh.alloc (.intArray (Array.replicate (UInt32.ofNat children.length).toNat 0))).2 = jh2 := by
      rw [hlen_nat]; rfl
    let jh_end : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc.placeables,
        .intArray acc.mainSizes, .intArray pos]
    }
    let hp_end : LayHeap := { measuredLog := acc.measuredLog, arrangedPositions := [pos] }
    let st_end : LayState := ⟨578, [.ext (.measureResult (if isRow then mainSz else crossSz)
      (if isRow then crossSz else mainSz)
      (if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"))],
      Jvm.setLocal locs558 28 (.heapRef 2), jh_end, hp_end⟩
    have h559_end :
        Jvm.runJvmResFast layHooks (extraFuel + 37) prog 559 (prog.drop 559)
          ⟨559, [.heapRef 2], locs558, jh2, hp⟩ =
        some (.ext (.measureResult (if isRow then mainSz else crossSz) (if isRow then crossSz else mainSz)
          (if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper")),
          st_end) := by
      have hlocs558_eq : locs558 = layStores locs542 [(26, .i32 mainSz), (27, .i32 crossSz)] := by
        dsimp only [locs558, mainSz, crossSz]; rw [univ_u32_add_zero]; rfl
      dsimp only [st_end]
      rw [hlocs558_eq]
      cases isRow with
      | true =>
        have hstep : Jvm.stepFastUntil layHooks 578 (extraFuel + 37) prog 559 (prog.drop 559)
            ⟨559, [.heapRef 2], layStores locs542 [(26, .i32 mainSz), (27, .i32 crossSz)], jh2, hp⟩ =
            some (extraFuel + 18, prog.drop 578,
              ⟨578, [.ext (.measureResult mainSz crossSz "RowMeasurePolicy.placeHelper")],
                Jvm.setLocal (layStores locs542 [(26, .i32 mainSz), (27, .i32 crossSz)]) 28 (.heapRef 2),
                jh_end, hp_end⟩) := by jvm_rfl
        rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ hstep]
        jvm_rfl
      | false =>
        have hstep : Jvm.stepFastUntil layHooks 578 (extraFuel + 37) prog 559 (prog.drop 559)
            ⟨559, [.heapRef 2], layStores locs542 [(26, .i32 mainSz), (27, .i32 crossSz)], jh2, hp⟩ =
            some (extraFuel + 18, prog.drop 578,
              ⟨578, [.ext (.measureResult crossSz mainSz "ColumnMeasurePolicy.placeHelper")],
                Jvm.setLocal (layStores locs542 [(26, .i32 mainSz), (27, .i32 crossSz)]) 28 (.heapRef 2),
                jh_end, hp_end⟩) := by jvm_rfl
        rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ hstep]
        jvm_rfl
    refine ⟨st_end, ?_, rfl, rfl, rfl⟩
    have hf0 : extraFuel + (135 * 0 + 75) = extraFuel + 75 := by omega
    rw [hf0, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h28_30]
    have hbr1 : Jvm.runJvmResFast layHooks (extraFuel + 73) prog 30 (prog.drop 30)
        ⟨30, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat children.length)], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (extraFuel + 72) prog 191 (prog.drop 191) ⟨191, [], locs, jh, hp⟩ :=
      univ_if_icmpge_branch (lay_sle_refl _)
    rw [hbr1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h191_542]
    have hdrop542 : prog.drop 542 = .ifge 545 :: prog.drop 543 := by jvm_rfl
    have hbr2 : Jvm.runJvmResFast layHooks (extraFuel + 52) prog 542 (prog.drop 542)
        ⟨542, [.i32 (finalFixed + 0)], locs542, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (extraFuel + 51) prog 545 (prog.drop 545) ⟨545, [], locs542, jh, hp⟩ := by
      rw [hdrop542]
      exact univ_ifge_branch hff_ge0
    rw [hbr2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h545_558]
    have hdrop558 : prog.drop 558 = .newarray "int" :: prog.drop 559 := by jvm_rfl
    have hnew : Jvm.runJvmResFast layHooks (extraFuel + 38) prog 558 (prog.drop 558)
        ⟨558, [.i32 (UInt32.ofNat children.length)], locs558, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (extraFuel + 37) prog 559 (prog.drop 559)
          ⟨559, [.heapRef 2], locs558,
            (jh.alloc (.intArray (Array.replicate (UInt32.ofNat children.length).toNat 0))).2, hp⟩ := by
      rw [hdrop558]
      exact Jvm.runJvmResFast_newarray_int layHooks hslt_n
    rw [hnew, hjh2]
    exact h559_end
  | succ rem ih =>
    intro i extraFuel acc v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 hlen hpsz hmsz hnulls hFixedLe hSpLe hCrLe
    have hilt : i < children.length := by omega
    have hi31 : i < 2 ^ 31 := by omega
    have hidx_nat : (UInt32.ofNat i).toNat = i := Jvm.ui32_ofNat_toNat_of_lt i hi31
    have hslt0 : (UInt32.ofNat i).toBitVec.slt 0#32 = false := Jvm.ui32_slt_zero_of_lt i hi31
    have hge : (UInt32.ofNat children.length).toBitVec.sle (UInt32.ofNat i).toBitVec = false :=
      univ_sle_false_of_lt hilt hsz
    have hdrop : children.drop i = children[i] :: children.drop (i + 1) := List.drop_eq_getElem_cons hilt
    rw [hdrop]; simp only [layRowColPass1]
    let ch := children[i]
    have hch_mem : ch ∈ children := List.getElem_mem hilt
    have hch_nopd : ch.parentData? = none := hNoPd ch hch_mem
    have hlist_get : children[(UInt32.ofNat i).toNat]? = some ch := by
      rw [hidx_nat]; exact List.getElem?_eq_getElem hilt
    have hlt_pl : (UInt32.ofNat i).toNat < acc.placeables.size := by omega
    have hlt_ms : (UInt32.ofNat i).toNat < acc.mainSizes.size := by omega
    have hpl_null : acc.placeables[(UInt32.ofNat i).toNat]'hlt_pl = .null := by
      have h1 : acc.placeables[(UInt32.ofNat i).toNat]? = some (acc.placeables[(UInt32.ofNat i).toNat]'hlt_pl) :=
        Array.getElem?_eq_getElem hlt_pl
      have h2 : acc.placeables[(UInt32.ofNat i).toNat]? = acc.placeables[i]? :=
        congrArg (fun n => acc.placeables[n]?) hidx_nat
      exact Option.some.inj ((h1.symm.trans h2).trans (hnulls i (Nat.le_refl _) hilt))
    -- Compute step quantities & invariants
    let remVal := mainMax - acc.fixedSpace
    let childC := if isRow then layConstraints 0 remVal 0 crossMax else layConstraints 0 crossMax 0 remVal
    let mw := layConstrainWidth childC ch.width
    let mh := layConstrainHeight childC ch.height
    let pMain := if isRow then mw else mh
    let pCross := if isRow then mh else mw
    let remAfter := remVal - pMain
    let spAfter' := layMinI32 sp remAfter
    let pVal : LayVal := .ext (.placeable ch.id mw mh none)
    have ⟨hrem_nat, hpMain_le, _, hFixedLe', hSpLe', hCrLe', hremAfter_nat⟩ :=
      layRowColStep_invariants isRow mainMax crossMax sp acc i ch hValid hBudget hFinMain hMainLt hCrossLt hSpLt hFixedLe hCrLe
    have hrem_nat' : remVal.toNat = mainMax.toNat - acc.fixedSpace.toNat := hrem_nat
    have hremAfter_nat' : remAfter.toNat = remVal.toNat - pMain.toNat := hremAfter_nat
    have hrem_ge0 : (0#32).sle remVal.toBitVec = true :=
      (lay_sle_zero_iff_toNat_lt remVal).mpr (by omega)
    have hremAfter_ge0 : (0#32).sle remAfter.toBitVec = true :=
      (lay_sle_zero_iff_toNat_lt remAfter).mpr (by omega)
    have hc_some : (if isRow then layConstraints? 0 remVal 0 crossMax else layConstraints? 0 crossMax 0 remVal) = some childC := by
      cases isRow with
      | true => exact layConstraints?_of_subrange_row mainMax crossMax remVal hValid hBudget hFinMain hMainLt hCrossLt (by omega)
      | false => exact layConstraints?_of_subrange_col mainMax crossMax remVal hValid hBudget hFinMain hMainLt hCrossLt (by omega)
    let acc' := layRowColStep isRow mainMax crossMax sp acc i ch
    have hacc'_ms : acc'.mainSizes = acc.mainSizes.set (UInt32.ofNat i).toNat pMain hlt_ms := by
      unfold acc' layRowColStep; dsimp only
      have hi_lt : i < acc.mainSizes.size := by omega
      simp only [Array.setIfInBounds, hi_lt, ↓reduceDIte, hidx_nat]; rfl
    have hacc'_pl : acc'.placeables = acc.placeables.set (UInt32.ofNat i).toNat pVal hlt_pl := by
      unfold acc' layRowColStep; dsimp only
      have hi_lt : i < acc.placeables.size := by omega
      simp only [Array.setIfInBounds, hi_lt, ↓reduceDIte, hidx_nat]; rfl
    let locs := rowColPass1Locals isRow isLtr mainMin crossMin mainMax crossMax sp children
      acc.fixedSpace acc.crossAxisSpace acc.spaceAfterLast i
      v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc.placeables, .intArray acc.mainSizes]
    }
    let hp : LayHeap := { measuredLog := acc.measuredLog }
    let hp' : LayHeap := { measuredLog := acc.measuredLog ++ [(ch.id, childC)] }
    let jh1 : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc.placeables, .intArray acc'.mainSizes]
    }
    let jh' : Jvm.JvmHeap LayExt := {
      objects := #[.objArray "androidx/compose/ui/layout/Placeable" acc'.placeables, .intArray acc'.mainSizes]
    }
    let F := extraFuel + (135 * rem + 75)
    have hfuel : extraFuel + (135 * (rem + 1) + 75) = F + 135 := by omega
    -- Segment 1: PC 28 -> 30 (2 steps)
    have h28_30 : Jvm.stepFastUntil layHooks 30 (F + 135) prog 28 (prog.drop 28) ⟨28, [], locs, jh, hp⟩ =
        some (F + 133, prog.drop 30,
          ⟨30, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩) := by jvm_rfl
    -- Segment 2: PC 31 -> 33 (2 steps)
    have h31_33 : Jvm.stepFastUntil layHooks 33 (F + 132) prog 31 (prog.drop 31) ⟨31, [], locs, jh, hp⟩ =
        some (F + 130, prog.drop 33,
          ⟨33, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs, jh, hp⟩) := by jvm_rfl
    have hch_mk : ch = ⟨ch.id, ch.width, ch.height, ch.matchesParentSize, none⟩ := by
      cases hceq : ch with
      | mk cid cw chH cm cpd =>
        rw [hceq] at hch_nopd; cases hch_nopd; rfl
    -- Segment 3: PC 34 -> 54 (18 steps)
    let locs54 := layStores locs [(26, .ext (.measurable ch)), (27, .null), (28, .f32 (Float32.ofBits 0)), (19, .i32 0)]
    have h34_54 : Jvm.stepFastUntil layHooks 54 (F + 129) prog 34 (prog.drop 34)
        ⟨34, [.ext (.measurable ch)], locs, jh, hp⟩ =
        some (F + 111, prog.drop 54, ⟨54, [.f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0)], locs54, jh, hp⟩) := by
      dsimp only [locs54]
      rw [hch_mk]; jvm_rfl
    -- Segment 4: PC 64 -> 66 (2 steps)
    have h64_66 : Jvm.stepFastUntil layHooks 66 (F + 109) prog 64 (prog.drop 64) ⟨64, [], locs54, jh, hp⟩ =
        some (F + 107, prog.drop 66, ⟨66, [.i32 layInfinity, .i32 crossMax], locs54, jh, hp⟩) := by jvm_rfl
    -- Segment 5: PC 66 -> 93 (d ≤ 6 steps)
    obtain ⟨d, hd_le, h66_93⟩ := rowCol_crossDesired_to_93 (F := F + 100) (crossMax := crossMax)
      (locs := locs54) (jh := jh) (hp := hp) (by simp [locs54, layStores, Jvm.setLocal])
    let G := F + 100 + (7 - d)
    have hG_ge : F + 101 ≤ G := by omega
    have hG_sub : G = (G - 93) + 93 := by omega
    let H := G - 93
    -- Segment 6: PC 93 -> 100 (7 steps)
    let locs100 := layStores locs54 [(29, .null), (30, .i32 remVal)]
    have h93_100 : Jvm.stepFastUntil layHooks 100 (H + 93) prog 93 (prog.drop 93) ⟨93, [.null], locs54, jh, hp⟩ =
        some (H + 86, prog.drop 100, ⟨100, [.i32 (UInt32.ofNat i), .heapRef 0], locs100, jh, hp⟩) := by jvm_rfl
    -- Segment 7: PC 101 -> 116 (13 steps)
    have h101_116 : Jvm.stepFastUntil layHooks 116 (H + 85) prog 101 (prog.drop 101) ⟨101, [.null], locs100, jh, hp⟩ =
        some (H + 72, prog.drop 116,
          ⟨116, [.i32 layInfinity, .i32 mainMax, .i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)],
            locs100, jh, hp⟩) := by jvm_rfl
    -- Segment 8: PC 119 -> 126 (7 steps)
    let locs126 := layStores locs100 [(33, .i32 remVal), (34, .i32 0), (35, .i32 0)]
    have h119_126 : Jvm.stepFastUntil layHooks 126 (H + 71) prog 119 (prog.drop 119)
        ⟨119, [.i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs100, jh, hp⟩ =
        some (H + 64, prog.drop 126,
          ⟨126, [.i32 remVal, .i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)],
            locs126, jh, hp⟩) := by jvm_rfl
    -- Segment 9: PC 129 -> 140 (9 steps)
    have h129_140 : Jvm.stepFastUntil layHooks 140 (H + 63) prog 129 (prog.drop 129)
        ⟨129, [.i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs126, jh, hp⟩ =
        some (H + 54, prog.drop 140,
          ⟨140, [.null, .i32 16, .i32 0, .i32 crossMax, .i32 remVal, .i32 0, .i32 0,
            .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs126, jh, hp⟩) := by jvm_rfl
    -- Segment 10: PC 141 -> 156 (15 steps)
    let locs156 := layStores locs126 [(31, pVal), (32, .i32 pMain), (33, .i32 pCross)]
    have h141_156 : Jvm.stepFastUntil layHooks 156 (H + 53) prog 141 (prog.drop 141)
        ⟨141, [.i64 childC, .ext (.measurable ch)], locs126, jh, hp⟩ =
        some (H + 38, prog.drop 156,
          ⟨156, [.i32 pMain, .i32 (UInt32.ofNat i - 0), .heapRef 1], locs156, jh, hp'⟩) := by
      dsimp only [locs156, pVal, pMain, pCross, mw, mh, hp']
      conv => lhs; rw [hch_mk]
      cases isRow <;> jvm_rfl
    -- Segment 11: PC 157 -> 166 (9 steps)
    let locs166 := layStores locs156 [(34, .i32 remAfter), (35, .i32 0), (36, .i32 0)]
    have h157_166 : Jvm.stepFastUntil layHooks 166 (H + 37) prog 157 (prog.drop 157)
        ⟨157, [], locs156, jh1, hp'⟩ =
        some (H + 28, prog.drop 166, ⟨166, [.i32 remAfter], locs166, jh1, hp'⟩) := by jvm_rfl
    -- Segment 12: PC 169 -> 188 (19 steps)
    let locs188 := layStores locs166 [(34, .i32 remAfter), (24, .i32 spAfter'),
      (16, .i32 (acc.fixedSpace + (pMain + spAfter'))), (17, .i32 (layMaxI32 acc.crossAxisSpace pCross))]
    have h169_188 : Jvm.stepFastUntil layHooks 188 (H + 27) prog 169 (prog.drop 169)
        ⟨169, [], locs166, jh1, hp'⟩ =
        some (H + 8, prog.drop 188, ⟨188, [pVal, .i32 (UInt32.ofNat i), .heapRef 0], locs188, jh1, hp'⟩) := by jvm_rfl
    -- Segment 13: PC 189 -> 28 (2 steps)
    let locs_raw := Jvm.setLocal locs188 25 (.i32 (UInt32.ofNat i + (1 : Int32).toUInt32))
    have h189_28 : Jvm.stepFastUntil layHooks 28 (H + 7) prog 189 (prog.drop 189)
        ⟨189, [], locs188, jh', hp'⟩ =
        some (H + 5, prog.drop 28, ⟨28, [], locs_raw, jh', hp'⟩) := by jvm_rfl
    let locs_next := rowColPass1Locals isRow isLtr mainMin crossMin mainMax crossMax sp children
      acc'.fixedSpace acc'.crossAxisSpace acc'.spaceAfterLast (i + 1)
      (.ext (.measurable ch)) .null (.f32 (Float32.ofBits 0)) .null (.i32 remVal)
      pVal (.i32 pMain) (.i32 pCross) (.i32 remAfter) (.i32 0) (.i32 0)
    have hadd_assoc : acc.fixedSpace + (pMain + spAfter') = acc.fixedSpace + pMain + spAfter' := by
      apply UInt32.toBitVec_inj.mp; simp [BitVec.add_assoc]
    have hlocs_next_eq : locs_raw = locs_next := by
      dsimp only [locs_raw, locs188, locs166, locs156, locs126, locs100, locs54, acc', layRowColStep]
      rw [univ_u32_ofNat_add_one, hadd_assoc]
      funext k
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33|34|35|36 => rfl
      | _ + 37 => rfl
    -- Apply IH to remaining `rem` children
    have hpsz' : acc'.placeables.size = children.length := by rw [hacc'_pl]; simp [hpsz]
    have hmsz' : acc'.mainSizes.size = children.length := by rw [hacc'_ms]; simp [hmsz]
    have hnulls' : ∀ (k : Nat) (hk1 : i + 1 ≤ k) (hk2 : k < children.length), acc'.placeables[k]? = some .null := by
      intro k hk1 hk2
      rw [hacc'_pl, Array.getElem?_set_ne hlt_pl (by rw [hidx_nat]; omega)]
      exact hnulls k (by omega) hk2
    have hH5 : H + 5 = (extraFuel + (19 - d)) + (135 * rem + 75) := by dsimp only [H, G, F]; omega
    obtain ⟨endSt, hih, harr, hmlog, hget0⟩ :=
      ih (i + 1) (extraFuel + (19 - d)) acc'
        (.ext (.measurable ch)) .null (.f32 (Float32.ofBits 0)) .null (.i32 remVal)
        pVal (.i32 pMain) (.i32 pCross) (.i32 remAfter) (.i32 0) (.i32 0)
        (by omega) hpsz' hmsz' hnulls' hFixedLe' hSpLe' hCrLe'
    refine ⟨endSt, ?_, harr, hmlog, hget0⟩
    rw [hfuel, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h28_30]
    have hbr1 : Jvm.runJvmResFast layHooks (F + 133) prog 30 (prog.drop 30)
        ⟨30, [.i32 (UInt32.ofNat children.length), .i32 (UInt32.ofNat i)], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 132) prog 31 (prog.drop 31) ⟨31, [], locs, jh, hp⟩ :=
      univ_if_icmpge_fall hge
    rw [hbr1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h31_33]
    have hget : Jvm.runJvmResFast layHooks (F + 130) prog 33 (prog.drop 33)
        ⟨33, [.i32 (UInt32.ofNat i), .ext (.measurableList children)], locs, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 129) prog 34 (prog.drop 34) ⟨34, [.ext (.measurable ch)], locs, jh, hp⟩ :=
      univ_step_list_get hlist_get
    rw [hget, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h34_54]
    have hfcmpl : Jvm.runJvmResFast layHooks (F + 111) prog 54 (prog.drop 54)
        ⟨54, [.f32 (Float32.ofBits 0), .f32 (Float32.ofBits 0)], locs54, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (F + 109) prog 64 (prog.drop 64) ⟨64, [], locs54, jh, hp⟩ :=
      univ_fcmpl_ifle_branch hZeroNotPos
    rw [hfcmpl, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h64_66]
    rw [show F + 107 = (F + 100) + 7 by omega, h66_93]
    rw [show F + 100 + (7 - d) = H + 93 by dsimp only [H, G]; omega,
      Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h93_100]
    have haa : Jvm.runJvmResFast layHooks (H + 86) prog 100 (prog.drop 100)
        ⟨100, [.i32 (UInt32.ofNat i), .heapRef 0], locs100, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (H + 85) prog 101 (prog.drop 101)
          ⟨101, [acc.placeables[(UInt32.ofNat i).toNat]'hlt_pl], locs100, jh, hp⟩ :=
      Jvm.runJvmResFast_aaload layHooks (addr := 0) (elems := acc.placeables) rfl hslt0 hlt_pl
    rw [haa, hpl_null, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h101_116]
    have hbr2 : Jvm.runJvmResFast layHooks (H + 72) prog 116 (prog.drop 116)
        ⟨116, [.i32 layInfinity, .i32 mainMax, .i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)],
          locs100, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (H + 71) prog 119 (prog.drop 119)
          ⟨119, [.i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs100, jh, hp⟩ :=
      univ_if_icmpne_branch hFinMain
    rw [hbr2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h119_126]
    have hbr3 : Jvm.runJvmResFast layHooks (H + 64) prog 126 (prog.drop 126)
        ⟨126, [.i32 remVal, .i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs126, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (H + 63) prog 129 (prog.drop 129)
          ⟨129, [.i32 0, .i32 0, .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs126, jh, hp⟩ :=
      univ_ifge_branch hrem_ge0
    rw [hbr3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h129_140]
    have hcc : Jvm.runJvmResFast layHooks (H + 54) prog 140 (prog.drop 140)
        ⟨140, [.null, .i32 16, .i32 0, .i32 crossMax, .i32 remVal, .i32 0, .i32 0,
          .ext (.rowColumnPolicy isRow sp), .ext (.measurable ch)], locs126, jh, hp⟩ =
        Jvm.runJvmResFast layHooks (H + 53) prog 141 (prog.drop 141)
          ⟨141, [.i64 childC, .ext (.measurable ch)], locs126, jh, hp⟩ :=
      univ_step_createConstraints_default hc_some
    rw [hcc, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h141_156]
    rw [univ_u32_sub_zero]
    have hiast : Jvm.runJvmResFast layHooks (H + 38) prog 156 (prog.drop 156)
        ⟨156, [.i32 pMain, .i32 (UInt32.ofNat i), .heapRef 1], locs156, jh, hp'⟩ =
        Jvm.runJvmResFast layHooks (H + 37) prog 157 (prog.drop 157) ⟨157, [], locs156, jh1, hp'⟩ := by
      have h := Jvm.runJvmResFast_iastore layHooks (f := H + 37) (pc := 156) (pc0 := 156) (prog := prog)
        (rest := prog.drop 157) (stkRest := []) (locs := locs156) (addr := 1) (jh := jh) (hp := hp')
        (elems := acc.mainSizes) (v := pMain) (idx := UInt32.ofNat i) rfl hslt0 hlt_ms
      rw [← hacc'_ms] at h; exact h
    rw [hiast, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h157_166]
    have hbr4 : Jvm.runJvmResFast layHooks (H + 28) prog 166 (prog.drop 166)
        ⟨166, [.i32 remAfter], locs166, jh1, hp'⟩ =
        Jvm.runJvmResFast layHooks (H + 27) prog 169 (prog.drop 169) ⟨169, [], locs166, jh1, hp'⟩ :=
      univ_ifge_branch hremAfter_ge0
    rw [hbr4, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h169_188]
    have haast : Jvm.runJvmResFast layHooks (H + 8) prog 188 (prog.drop 188)
        ⟨188, [pVal, .i32 (UInt32.ofNat i), .heapRef 0], locs188, jh1, hp'⟩ =
        Jvm.runJvmResFast layHooks (H + 7) prog 189 (prog.drop 189) ⟨189, [], locs188, jh', hp'⟩ := by
      have h := univ_step_aastore_placeable (f := H + 7) (pc := 188) (prog := prog)
        (rest := prog.drop 189) (srest := []) (locs := locs188) (addr := 0) (jh := jh1) (hp := hp')
        (elems := acc.placeables) (pid := ch.id) (w := mw) (h := mh) (pd? := none) rfl hslt0 hlt_pl
      rw [← hacc'_pl] at h; exact h
    rw [haast, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h189_28]
    rw [hlocs_next_eq, hH5]
    exact hih

/-- **Universal $N$-Child Clamped Container Bounds Theorem for `RowColumnMeasurePolicyKt.measure`**:
For ANY `isRow isLtr : Bool`, ANY list of unweighted children `children : List LayChildSpec`
(`N = children.length < 2^31`), ANY valid non-negative constraints `(mainMin, crossMin, mainMax, crossMax)`
with finite `mainMax` fitting Compose's 31-bit budget, and ANY non-negative spacing `sp`:
1. Executes Compose's real 579-instruction `RowColumnMeasurePolicyKt_measure_prog` from PC 0.
2. Stores every child's measured `Placeable` into `placeables[0..N-1]`.
3. Proves **unconditional container clamping** (even when children exceed `mainMax` or `crossMax`!):
   - `mainMin ≤ₛ mainAxisLayoutSize ≤ₛ mainMax`
   - `crossMin ≤ₛ crossAxisLayoutSize ≤ₛ crossMax`
   - `fixedSpace_final ≤ₛ mainAxisLayoutSize` and `crossAxisSpace ≤ₛ crossAxisLayoutSize`. -/
theorem rowColumnMeasurePolicyKt_measure_universal_n_unweighted_bounds
    (isRow isLtr : Bool) (mainMin crossMin mainMax crossMax sp : UInt32)
    (children : List LayChildSpec) (hsz : children.length < 2 ^ 31)
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0))
    (hNoPd : ∀ ch ∈ children, ch.parentData? = none)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainMinLe : mainMin.toNat ≤ mainMax.toNat)
    (hCrossMinLe : crossMin.toNat ≤ crossMax.toNat)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31) :
    let acc0 : LayRowColAcc := {
      fixedSpace := 0, crossAxisSpace := 0, spaceAfterLast := 0,
      mainSizes := Array.replicate children.length 0,
      placeables := Array.replicate children.length .null,
      measuredLog := []
    }
    let fin := layRowColPass1 isRow mainMax crossMax sp acc0 0 children
    let finalFixed := fin.fixedSpace - fin.spaceAfterLast
    let mainSz := layMaxI32 finalFixed mainMin
    let crossSz := layMaxI32 fin.crossAxisSpace (layMaxI32 crossMin 0)
    let w := if isRow then mainSz else crossSz
    let h := if isRow then crossSz else mainSz
    let tag := if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"
    let pos := layArrangePositions sp mainSz (if isRow then isLtr else true) fin.mainSizes
    ∃ endSt,
      Jvm.runJvmRes layHooks (135 * children.length + 115) RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy isRow sp)),
          (1, .i32 mainMin), (2, .i32 crossMin), (3, .i32 mainMax), (4, .i32 crossMax),
          (5, .i32 sp), (6, .ext (.measureScope isLtr)), (7, .ext (.measurableList children)),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 (UInt32.ofNat children.length)),
          (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" (Array.replicate children.length .null)] }) =
        some (.ext (.measureResult w h tag), endSt) ∧
      endSt.heap.arrangedPositions = [pos] ∧
      endSt.heap.measuredLog = fin.measuredLog ∧
      endSt.jvmHeap.get? 0 = some (.objArray "androidx/compose/ui/layout/Placeable" fin.placeables) ∧
      mainMin.toBitVec.sle mainSz.toBitVec = true ∧
      mainSz.toBitVec.sle mainMax.toBitVec = true ∧
      crossMin.toBitVec.sle crossSz.toBitVec = true ∧
      crossSz.toBitVec.sle crossMax.toBitVec = true ∧
      finalFixed.toBitVec.sle mainSz.toBitVec = true ∧
      fin.crossAxisSpace.toBitVec.sle crossSz.toBitVec = true := by
  intro acc0 fin finalFixed mainSz crossSz w h tag pos
  let prog := RowColumnMeasurePolicyKt_measure_prog
  let jh0 : Jvm.JvmHeap LayExt := {
    objects := #[.objArray "androidx/compose/ui/layout/Placeable" (Array.replicate children.length .null)]
  }
  let st0 := layInitState [
    (0, .ext (.rowColumnPolicy isRow sp)),
    (1, .i32 mainMin), (2, .i32 crossMin), (3, .i32 mainMax), (4, .i32 crossMax),
    (5, .i32 sp), (6, .ext (.measureScope isLtr)), (7, .ext (.measurableList children)),
    (8, .heapRef 0), (9, .i32 0), (10, .i32 (UInt32.ofNat children.length)),
    (11, .null), (12, .i32 0)] jh0
  let F := 135 * children.length + 75
  have hfuel : 135 * children.length + 115 = F + 40 := by omega
  have hslt_n : (UInt32.ofNat children.length).toBitVec.slt 0#32 = false :=
    Jvm.ui32_slt_zero_of_lt _ hsz
  have hlen_nat : (UInt32.ofNat children.length).toNat = children.length :=
    Jvm.ui32_ofNat_toNat_of_lt _ hsz
  -- Prologue PC 0 -> 18 (18 steps)
  let locs18 := layStores st0.locals [
    (13, .i64 (layI2L sp)), (15, .f32 (Float32.ofBits 0)),
    (16, .i32 0), (17, .i32 0), (18, .i32 0), (19, .i32 0),
    (20, .i32 (UInt32.ofNat children.length - 0))]
  have h0_18 : Jvm.stepFastUntil layHooks 18 (F + 40) prog 0 prog st0 =
      some (F + 22, prog.drop 18, ⟨18, [.i32 (UInt32.ofNat children.length - 0)], locs18, jh0, {}⟩) := by
    jvm_rfl
  let jh1 : Jvm.JvmHeap LayExt := {
    objects := #[.objArray "androidx/compose/ui/layout/Placeable" (Array.replicate children.length .null),
      .intArray (Array.replicate children.length 0)]
  }
  have hjh1 : (jh0.alloc (.intArray (Array.replicate (UInt32.ofNat children.length).toNat 0))).2 = jh1 := by
    rw [hlen_nat]; rfl
  -- Prologue PC 19 -> 28 (9 steps)
  let locs28_raw := layStores locs18 [(21, .heapRef 1), (22, .i32 0), (23, .i32 0), (24, .i32 0), (25, .i32 0)]
  have h19_28 : Jvm.stepFastUntil layHooks 28 (F + 21) prog 19 (prog.drop 19) ⟨19, [.heapRef 1], locs18, jh1, {}⟩ =
      some (F + 12, prog.drop 28, ⟨28, [], locs28_raw, jh1, {}⟩) := by jvm_rfl
  let locs28 := rowColPass1Locals isRow isLtr mainMin crossMin mainMax crossMax sp children
    0 0 0 0 (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0)
  have hlocs28_eq : locs28_raw = locs28 := by
    dsimp only [locs28_raw, locs18]
    rw [univ_u32_sub_zero]
    funext k
    match k with
    | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23|24|25|26|27|28|29|30|31|32|33|34|35|36 => rfl
    | _ + 37 => rfl
  -- Invoke Pass-1 inductive loop theorem
  obtain ⟨endSt, hloop, harr, hmlog, hget0⟩ :=
    rowColumnMeasurePolicyKt_measure_pass1_loop isRow isLtr mainMin crossMin mainMax crossMax sp
      children hsz hZeroNotPos hNoPd hValid hBudget hFinMain hMainLt hCrossLt hSpLt
      children.length 0 12 acc0
      (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0) (.i32 0)
      (by omega) (by simp [acc0]) (by simp [acc0])
      (fun k _ hk2 => by simp [acc0, hk2]) (by simp [acc0]) (by simp [acc0]) (by simp [acc0])
  simp only [List.drop_zero] at hloop harr hmlog hget0
  have hfull_fast :
      Jvm.runJvmResFast layHooks (135 * children.length + 115) prog 0 prog st0 =
        some (.ext (.measureResult (if isRow then mainSz else crossSz) (if isRow then crossSz else mainSz) tag), endSt) := by
    rw [hfuel, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h0_18, univ_u32_sub_zero]
    have hnew : Jvm.runJvmResFast layHooks (F + 22) prog 18 (prog.drop 18)
        ⟨18, [.i32 (UInt32.ofNat children.length)], locs18, jh0, {}⟩ =
        Jvm.runJvmResFast layHooks (F + 21) prog 19 (prog.drop 19)
          ⟨19, [.heapRef 1], locs18,
            (jh0.alloc (.intArray (Array.replicate (UInt32.ofNat children.length).toNat 0))).2, {}⟩ :=
      Jvm.runJvmResFast_newarray_int layHooks hslt_n
    rw [hnew, hjh1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h19_28, hlocs28_eq]
    rw [show F + 12 = 12 + (135 * children.length + 75) by omega]
    exact hloop
  have hfull := Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl hfull_fast
  -- Derive clamped container bounds from `layRowColPass1_invariants`
  have ⟨hfin_fix, hfin_sp, hfin_cr⟩ :=
    layRowColPass1_invariants isRow mainMax crossMax sp hValid hBudget hFinMain hMainLt hCrossLt hSpLt
      children acc0 0 (by simp [acc0]) (by simp [acc0]) (by simp [acc0])
  have hfin_fix' : fin.fixedSpace.toNat ≤ mainMax.toNat := hfin_fix
  have hfin_cr' : fin.crossAxisSpace.toNat ≤ crossMax.toNat := hfin_cr
  have hff_nat : finalFixed.toNat = fin.fixedSpace.toNat - fin.spaceAfterLast.toNat :=
    univ_u32_sub_toNat hfin_sp
  have hff_le : finalFixed.toBitVec.sle mainMax.toBitVec = true := by
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hMainLt]; omega
  have hmainMin_le : mainMin.toBitVec.sle mainMax.toBitVec = true := by
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hMainLt]; omega
  have hcr_le : fin.crossAxisSpace.toBitVec.sle crossMax.toBitVec = true := by
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hCrossLt]; omega
  have hcrossMin_le : crossMin.toBitVec.sle crossMax.toBitVec = true := by
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hCrossLt]; omega
  have h0_le_cross : (0 : UInt32).toBitVec.sle crossMax.toBitVec = true :=
    (lay_sle_zero_iff_toNat_lt crossMax).mpr hCrossLt
  refine ⟨endSt, hfull, harr, hmlog, hget0,
    layMaxI32_ge_right _ _,
    layMaxI32_le_of_le hff_le hmainMin_le,
    lay_sle_trans (layMaxI32_ge_left _ _) (layMaxI32_ge_right _ _),
    layMaxI32_le_of_le hcr_le (layMaxI32_le_of_le hcrossMin_le h0_le_cross),
    layMaxI32_ge_left _ _,
    layMaxI32_ge_left _ _⟩

/-- **Universal $N$-Child Exact Sum, Cross-Axis Maximum & Placement Interval Bounds Theorem for
`RowColumnMeasurePolicyKt.measure`** (non-overflow regime):
When `N` unweighted children fit within `(mainMax, crossMax)` (`∑ c.main + (N - 1) * sp ≤ mainMax`
and `∀ c ∈ children, c.cross ≤ crossMax`), Compose's real 579-instruction bytecode computes:
1. `fixedSpace = if children.isEmpty then 0 else (∑ c.main) + (N - 1) * sp` (so `= ∑ c.main` when `sp = 0`)
2. `crossAxisSpace = max_{c ∈ children} c.cross`
3. Clamped container size `mainMin ≤ₛ mainSz ≤ₛ mainMax` and `crossMin ≤ₛ crossSz ≤ₛ crossMax`
4. Every child's cross-axis size `≤ₛ crossSz`
5. Every child's placed main-axis interval `[pos[k], pos[k] + c.main]` stays within `[0, mainSz]`
   in BOTH LTR and RTL (and consecutive children are strictly separated by `sp` in LTR)! -/
theorem rowColumnMeasurePolicyKt_measure_universal_n_unweighted_exact_bounds
    (isRow isLtr : Bool) (mainMin crossMin mainMax crossMax sp : UInt32)
    (children : List LayChildSpec) (hsz : children.length < 2 ^ 31)
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0))
    (hNoPd : ∀ ch ∈ children, ch.parentData? = none)
    (hValid : if isRow then layValidBounds 0 mainMax 0 crossMax = true
              else layValidBounds 0 crossMax 0 mainMax = true)
    (hBudget : if isRow then layConstraintsFitsBudget 0 mainMax 0 crossMax = true
               else layConstraintsFitsBudget 0 crossMax 0 mainMax = true)
    (hFinMain : (mainMax == layInfinity) = false)
    (hMainMinLe : mainMin.toNat ≤ mainMax.toNat)
    (hCrossMinLe : crossMin.toNat ≤ crossMax.toNat)
    (hMainLt : mainMax.toNat < 2 ^ 31)
    (hCrossLt : crossMax.toNat < 2 ^ 31)
    (hSpLt : sp.toNat < 2 ^ 31)
    (hChildrenFitCross : ∀ ch ∈ children,
      (layChildMain isRow ch).toNat < 2 ^ 31 ∧ (layChildCross isRow ch).toNat ≤ crossMax.toNat)
    (hNoOverflow : laySumWithSpacing sp.toNat (children.map (layChildMain isRow)) ≤ mainMax.toNat) :
    let fixedSum : UInt32 := UInt32.ofNat (laySumWithSpacing sp.toNat (children.map (layChildMain isRow)))
    let crossMaxCh : UInt32 := layFoldMax (layChildCross isRow) 0 children
    let mainSz : UInt32 := layMaxI32 fixedSum mainMin
    let crossSz : UInt32 := layMaxI32 crossMaxCh (layMaxI32 crossMin 0)
    let w : UInt32 := if isRow then mainSz else crossSz
    let h : UInt32 := if isRow then crossSz else mainSz
    let tag := if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"
    let sizes := (children.map (layChildMain isRow)).toArray
    let pos := layArrangePositions sp mainSz (if isRow then isLtr else true) sizes
    ∃ endSt,
      Jvm.runJvmRes layHooks (135 * children.length + 115) RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy isRow sp)),
          (1, .i32 mainMin), (2, .i32 crossMin), (3, .i32 mainMax), (4, .i32 crossMax),
          (5, .i32 sp), (6, .ext (.measureScope isLtr)), (7, .ext (.measurableList children)),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 (UInt32.ofNat children.length)),
          (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" (Array.replicate children.length .null)] }) =
        some (.ext (.measureResult w h tag), endSt) ∧
      endSt.heap.arrangedPositions = [pos] ∧
      mainMin.toBitVec.sle mainSz.toBitVec = true ∧
      mainSz.toBitVec.sle mainMax.toBitVec = true ∧
      crossMin.toBitVec.sle crossSz.toBitVec = true ∧
      crossSz.toBitVec.sle crossMax.toBitVec = true ∧
      (∀ ch ∈ children, (layChildCross isRow ch).toBitVec.sle crossSz.toBitVec = true) ∧
      pos.size = children.length ∧
      (∀ (k : Nat) (hk : k < children.length),
        (pos[k]'(by rw [layArrangePositions_size]; simp [sizes, hk])).toNat +
          (layChildMain isRow (children[k]'hk)).toNat ≤ mainSz.toNat) ∧
      ((if isRow then isLtr else true) = true →
        ∀ (k : Nat) (hk : k + 1 < children.length),
          (pos[k]'(by rw [layArrangePositions_size]; simp only [sizes, List.size_toArray, List.length_map]; omega)).toNat +
            (layChildMain isRow (children[k]'(by omega))).toNat + sp.toNat =
            (pos[k + 1]'(by rw [layArrangePositions_size]; simp [sizes, hk])).toNat) := by
  intro fixedSum crossMaxCh mainSz crossSz w h tag sizes pos
  let acc0 : LayRowColAcc := {
    fixedSpace := 0, crossAxisSpace := 0, spaceAfterLast := 0,
    mainSizes := Array.replicate children.length 0,
    placeables := Array.replicate children.length .null,
    measuredLog := []
  }
  obtain ⟨endSt, hrun, harr, _, _, hM1, hM2, hC1, hC2, _, _⟩ :=
    rowColumnMeasurePolicyKt_measure_universal_n_unweighted_bounds isRow isLtr mainMin crossMin mainMax crossMax sp
      children hsz hZeroNotPos hNoPd hValid hBudget hFinMain hMainMinLe hCrossMinLe hMainLt hCrossLt hSpLt
  obtain ⟨hsz_ms, hfix_eq, hcr_eq, _, hms_get⟩ :=
    layRowColPass1_exact_noOverflow isRow mainMax crossMax sp hValid hBudget hFinMain hMainLt hCrossLt hSpLt
      children acc0 0 hChildrenFitCross (by simpa [acc0] using hNoOverflow)
      (by simp [acc0]) (by simp [acc0]) (by simp [acc0])
  let fin := layRowColPass1 isRow mainMax crossMax sp acc0 0 children
  have hff_eq : fin.fixedSpace - fin.spaceAfterLast = fixedSum := by
    cases hch : children with
    | nil =>
      dsimp only [fin, fixedSum, acc0]
      rw [hch]
      simp only [layRowColPass1, List.map_nil, laySumWithSpacing]
      decide
    | cons ch rest =>
      have hne : children ≠ [] := by rw [hch]; intro h; cases h
      have hnat := hfix_eq hne
      simp only [acc0, UInt32.toNat_zero, Nat.zero_add] at hnat
      apply UInt32.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
      change (fin.fixedSpace - fin.spaceAfterLast).toNat = fixedSum.toNat
      rw [hnat]
      exact (Jvm.ui32_ofNat_toNat_of_lt _ (by omega)).symm
  have hms_eq : fin.mainSizes = sizes := by
    apply Array.ext
    · rw [hsz_ms]; simp [acc0, sizes]
    · intro k hk1 hk2
      have hk_len : k < children.length := by rw [hsz_ms] at hk1; simp [acc0] at hk1; exact hk1
      have h1 := Array.getElem?_eq_getElem hk1
      have h2 := hms_get k hk_len
      simp only [Nat.zero_add] at h2
      have hval := Option.some.inj (h1.symm.trans h2)
      rw [hval]
      simp [sizes]
  dsimp only [fin, acc0] at hff_eq hcr_eq hms_eq
  rw [hff_eq, hcr_eq] at hrun
  rw [hff_eq, hms_eq] at harr
  rw [hff_eq] at hM1 hM2
  rw [hcr_eq] at hC1 hC2
  have hmainSz_lt : mainSz.toNat < 2 ^ 31 := by
    have hge0 : (0#32).sle mainSz.toBitVec = true :=
      lay_sle_trans ((lay_sle_zero_iff_toNat_lt mainMin).mpr (by omega)) hM1
    exact (lay_sle_zero_iff_toNat_lt mainSz).mp hge0
  have hmainSz_ge_sum : laySumWithSpacing sp.toNat sizes.toList ≤ mainSz.toNat := by
    have hge : fixedSum.toBitVec.sle mainSz.toBitVec = true := layMaxI32_ge_left _ _
    have hsum_nat : fixedSum.toNat = laySumWithSpacing sp.toNat (children.map (layChildMain isRow)) :=
      Jvm.ui32_ofNat_toNat_of_lt _ (by omega)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hmainSz_lt, hsum_nat] at hge
    have hsizes_list : sizes.toList = children.map (layChildMain isRow) := rfl
    rw [hsizes_list]
    omega
  have ⟨hpos_b, hpos_sep⟩ :=
    layArrangePositions_bounds sp mainSz (if isRow then isLtr else true) sizes hmainSz_lt hmainSz_ge_sum
  have hpos_sz : pos.size = children.length := by
    rw [layArrangePositions_size]; simp [sizes]
  refine ⟨endSt, hrun, harr, hM1, hM2, hC1, hC2, ?_, hpos_sz, ?_, ?_⟩
  · intro ch hmem
    exact lay_sle_trans (layFoldMax_ge_mem (layChildCross isRow) children 0 hmem) (layMaxI32_ge_left _ _)
  · intro k hk
    have hb := hpos_b k (by simp [sizes, hk])
    have hs_eq : sizes[k]'(by simp [sizes, hk]) = layChildMain isRow (children[k]'hk) := by
      simp [sizes]
    rw [hs_eq] at hb
    exact hb
  · intro hdir k hk
    have hk_sz : k + 1 < sizes.size := by simp [sizes, hk]
    have hs := hpos_sep hdir k hk_sz
    have hs_eq : sizes[k]'(by omega) = layChildMain isRow (children[k]'(by omega)) := by
      simp [sizes]
    rw [hs_eq] at hs
    exact hs

end RowColumnUniversalNChildren

/-! ## Section 4: Universal Symbolic Constraint Preservation for `PaddingNode.measure` & `SizeNode.measure` -/

section PaddingAndSizeUniversalBounds

/-- Unpacks `layValidBounds` into `Nat` ordering and 31-bit signed non-negativity bounds. -/
private theorem layValidBounds_unpack {minW maxW minH maxH : UInt32}
    (h : layValidBounds minW maxW minH maxH = true) :
    minW.toNat ≤ maxW.toNat ∧ maxW.toNat < 2 ^ 31 ∧
    minH.toNat ≤ maxH.toNat ∧ maxH.toNat < 2 ^ 31 ∧
    minW.toBitVec.sle maxW.toBitVec = true ∧
    minH.toBitVec.sle maxH.toBitVec = true := by
  unfold layValidBounds at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hWle, hHle⟩, hW0⟩, hH0⟩ := h
  have hminW31 : minW.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at hW0; omega
  have hminH31 : minH.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_zero] at hH0; omega
  have hmaxW31 : maxW.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at hWle
    have := Jvm.u32_toInt_eq_toNat hminW31; omega
  have hmaxH31 : maxH.toNat < 2 ^ 31 := by
    rw [← lay_sle_zero_iff_toNat_lt, lay_sle_iff_toInt, BitVec.toInt_zero]
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not] at hHle
    have := Jvm.u32_toInt_eq_toNat hminH31; omega
  have hWnat : minW.toNat ≤ maxW.toNat := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
      Jvm.u32_toInt_eq_toNat hmaxW31, Jvm.u32_toInt_eq_toNat hminW31] at hWle; omega
  have hHnat : minH.toNat ≤ maxH.toNat := by
    rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
      Jvm.u32_toInt_eq_toNat hmaxH31, Jvm.u32_toInt_eq_toNat hminH31] at hHle; omega
  refine ⟨hWnat, hmaxW31, hHnat, hmaxH31, ?_, ?_⟩
  · rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hminW31, Jvm.u32_toInt_eq_toNat hmaxW31]; omega
  · rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hminH31, Jvm.u32_toInt_eq_toNat hmaxH31]; omega

private theorem layCoerceAtLeast0_ge0 (v : UInt32) :
    (0#32).sle (layCoerceAtLeast0 v).toBitVec = true := by
  unfold layCoerceAtLeast0
  by_cases h : (0#32).sle v.toBitVec = true
  · simp [h]
  · simp [h]

private theorem layCoerceAtLeast0_add_neg {a d : UInt32}
    (ha : a.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    (layCoerceAtLeast0 (a + -d)).toNat = a.toNat - d.toNat := by
  have heq : a + -d = a - d := by apply UInt32.toBitVec_inj.mp; simp [BitVec.sub_eq_add_neg]
  rw [heq]
  unfold layCoerceAtLeast0
  by_cases hle : d.toNat ≤ a.toNat
  · have hsub : (a - d).toNat = a.toNat - d.toNat := univ_u32_sub_toNat hle
    have hge0 : (0#32).sle (a - d).toBitVec = true :=
      (lay_sle_zero_iff_toNat_lt (a - d)).mpr (by omega)
    rw [ite_eq_left_iff.mpr (fun hn => absurd hge0 hn), hsub]
  · have hneg_toNat : (a - d).toNat = 2 ^ 32 + a.toNat - d.toNat := by
      have h1 : (a - d).toBitVec.toNat = (2 ^ 32 - d.toBitVec.toNat + a.toBitVec.toNat) % 2 ^ 32 := by
        rw [UInt32.toBitVec_sub, BitVec.toNat_sub]
      change (a - d).toBitVec.toNat = _
      rw [h1]
      change (2 ^ 32 - d.toNat + a.toNat) % 2 ^ 32 = _
      have hlt : 2 ^ 32 - d.toNat + a.toNat < 2 ^ 32 := by omega
      rw [Nat.mod_eq_of_lt hlt]; omega
    have hlt0 : (0#32).sle (a - d).toBitVec = false := by
      rw [Bool.eq_false_iff]
      intro ht
      have := (lay_sle_zero_iff_toNat_lt (a - d)).mp ht
      omega
    rw [ite_eq_right_iff.mpr (fun ht => by rw [hlt0] at ht; cases ht)]
    change 0 = a.toNat - d.toNat
    omega

private theorem layAddMaxWithMinimum_neg_cases {m d : UInt32}
    (hm : m.toNat < 2 ^ 31) (hd : d.toNat < 2 ^ 31) :
    ((m == layInfinity) = true ∧ layAddMaxWithMinimum m (-d) = layInfinity) ∨
    ((m == layInfinity) = false ∧
      (layAddMaxWithMinimum m (-d)).toNat = m.toNat - d.toNat ∧
      (layAddMaxWithMinimum m (-d) == layInfinity) = false) := by
  unfold layAddMaxWithMinimum
  cases hinf : (m == layInfinity) with
  | true =>
    left
    have hmeq : m = layInfinity := eq_of_beq hinf
    exact ⟨rfl, by simp [hmeq]⟩
  | false =>
    right
    have hval := layCoerceAtLeast0_add_neg hm hd
    refine ⟨rfl, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hval
    · simp only [Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne]
      intro heq
      have hm_ne : m ≠ layInfinity := by intro h; rw [h] at hinf; exact absurd hinf (by decide)
      have hm_lt_inf : m.toNat < 2147483647 := by
        have hne_nat : m.toNat ≠ layInfinity.toNat := fun hn => hm_ne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
        change m.toNat ≠ 2147483647 at hne_nat; omega
      have hinf_nat := congrArg UInt32.toNat heq
      rw [hval] at hinf_nat
      change m.toNat - d.toNat = 2147483647 at hinf_nat
      omega

/-- Negative padding offsets NEVER fail `layOffsetConstraints?` on valid Compose constraints:
shrinking `(minW, maxW, minH, maxH)` by non-negative `(horiz, vert)` preserves both bound validity
and Compose's 31-bit encoding budget! -/
theorem layOffsetConstraints?_of_valid (c : UInt64) (horiz vert : UInt32)
    (hc : layIsValidConstraints c)
    (hHoriz : horiz.toNat < 2 ^ 31) (hVert : vert.toNat < 2 ^ 31) :
    let minW' := layCoerceAtLeast0 (layGetMinWidth c + -horiz)
    let maxW' := layAddMaxWithMinimum (layGetMaxWidth c) (-horiz)
    let minH' := layCoerceAtLeast0 (layGetMinHeight c + -vert)
    let maxH' := layAddMaxWithMinimum (layGetMaxHeight c) (-vert)
    let childC := layConstraints minW' maxW' minH' maxH'
    layOffsetConstraints? c (-horiz) (-vert) = some childC ∧
    layIsValidConstraints childC ∧
    layGetMinWidth childC = minW' ∧
    layGetMaxWidth childC = maxW' ∧
    layGetMinHeight childC = minH' ∧
    layGetMaxHeight childC = maxH' := by
  intro minW' maxW' minH' maxH' childC
  obtain ⟨hWnat, hmaxW31, hHnat, hmaxH31, _, _⟩ := layValidBounds_unpack hc.1
  have hminW31 : (layGetMinWidth c).toNat < 2 ^ 31 := by omega
  have hminH31 : (layGetMinHeight c).toNat < 2 ^ 31 := by omega
  have hminW'_nat : minW'.toNat = (layGetMinWidth c).toNat - horiz.toNat :=
    layCoerceAtLeast0_add_neg hminW31 hHoriz
  have hminH'_nat : minH'.toNat = (layGetMinHeight c).toNat - vert.toNat :=
    layCoerceAtLeast0_add_neg hminH31 hVert
  have hWcase := layAddMaxWithMinimum_neg_cases hmaxW31 hHoriz
  have hHcase := layAddMaxWithMinimum_neg_cases hmaxH31 hVert
  have hWle' : minW'.toNat ≤ maxW'.toNat ∧ maxW'.toNat < 2 ^ 31 := by
    rcases hWcase with ⟨_, hmax⟩ | ⟨_, hmax, _⟩
    · dsimp only [maxW']; rw [hmax]; change minW'.toNat ≤ 2147483647 ∧ 2147483647 < 2 ^ 31; omega
    · have hmax' : maxW'.toNat = (layGetMaxWidth c).toNat - horiz.toNat := hmax
      exact ⟨by omega, by omega⟩
  have hHle' : minH'.toNat ≤ maxH'.toNat ∧ maxH'.toNat < 2 ^ 31 := by
    rcases hHcase with ⟨_, hmax⟩ | ⟨_, hmax, _⟩
    · dsimp only [maxH']; rw [hmax]; change minH'.toNat ≤ 2147483647 ∧ 2147483647 < 2 ^ 31; omega
    · have hmax' : maxH'.toNat = (layGetMaxHeight c).toNat - vert.toNat := hmax
      exact ⟨by omega, by omega⟩
  have hv' : layValidBounds minW' maxW' minH' maxH' = true := by
    unfold layValidBounds
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
        Jvm.u32_toInt_eq_toNat hWle'.2, Jvm.u32_toInt_eq_toNat (by omega)]; omega
    · rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
        Jvm.u32_toInt_eq_toNat hHle'.2, Jvm.u32_toInt_eq_toNat (by omega)]; omega
    · rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
        Jvm.u32_toInt_eq_toNat (by omega), BitVec.toInt_zero]; omega
    · rw [BitVec.slt_eq_decide, decide_eq_false_iff_not,
        Jvm.u32_toInt_eq_toNat (by omega), BitVec.toInt_zero]; omega
  have hb' : layConstraintsFitsBudget minW' maxW' minH' maxH' = true := by
    refine layConstraintsFitsBudget_mono hc.2 ?_ ?_ ?_ ?_
    · rcases hWcase with ⟨hinf, hmax⟩ | ⟨hinf, hmax, hinf'⟩
      · have hmax_eq : maxW' = layInfinity := hmax
        rw [hinf, hmax_eq]; simp; omega
      · have hmax' : maxW'.toNat = (layGetMaxWidth c).toNat - horiz.toNat := hmax
        have hinf'' : (maxW' == layInfinity) = false := hinf'
        rw [hinf, hinf'']; simp; omega
    · rcases hHcase with ⟨hinf, hmax⟩ | ⟨hinf, hmax, hinf'⟩
      · have hmax_eq : maxH' = layInfinity := hmax
        rw [hinf, hmax_eq]; simp; omega
      · have hmax' : maxH'.toNat = (layGetMaxHeight c).toNat - vert.toNat := hmax
        have hinf'' : (maxH' == layInfinity) = false := hinf'
        rw [hinf, hinf'']; simp; omega
    · split
      · exact hminW31
      · exact hmaxW31
    · split
      · exact hminH31
      · exact hmaxH31
  have hoff : layOffsetConstraints? c (-horiz) (-vert) = some childC := by
    unfold layOffsetConstraints? layConstraints?
    change (if layValidBounds minW' maxW' minH' maxH' && layConstraintsFitsBudget minW' maxW' minH' maxH' then some childC else none) = some childC
    rw [hv', hb']; rfl
  obtain ⟨r1, r2, r3, r4⟩ := layConstraints_roundtrip minW' maxW' minH' maxH' hv' hb'
  have hchild_valid : layIsValidConstraints childC := by
    unfold layIsValidConstraints; rw [r1, r2, r3, r4]; exact ⟨hv', hb'⟩
  exact ⟨hoff, hchild_valid, r1, r2, r3, r4⟩

/-- **Universal Symbolic Constraint-Preservation & Containment Theorem for `PaddingNode.measure`**:
For ANY density converter `roundToPx`, ANY symbolic padding `s t e b : Float32`, ANY `rtl : Bool`,
ANY valid incoming constraints `c : UInt64`, and ANY child `(cw, ch : UInt32)` (with non-negative
horizontal/vertical padding totals `< 2^31`):
1. Executes Compose's real 54-instruction `PaddingNode_measure_prog` from PC 0.
2. **Unconditional incoming constraint preservation**:
   `layGetMinWidth c ≤ₛ outW ≤ₛ layGetMaxWidth c` and `layGetMinHeight c ≤ₛ outH ≤ₛ layGetMaxHeight c`.
3. **Child constraint soundness**: the child is measured with valid shrunk constraints `childC`.
4. **Child-plus-padding containment**: whenever `mw + horiz ≤ maxW` and `mh + vert ≤ maxH` (automatically
   true whenever padding fits inside finite `maxW`/`maxH`, or without 31-bit overflow for infinite maxes),
   the measured child plus padding fits inside the returned container:
   `mw.toNat + horiz.toNat ≤ outW.toNat` and `mh.toNat + vert.toNat ≤ outH.toNat`! -/
theorem paddingNode_measure_universal_bounds_equiv
    (roundToPx : Float32 → UInt32) (s t e b : Float32) (rtl : Bool)
    (c : UInt64) (cw ch : UInt32)
    (hc : layIsValidConstraints c)
    (hHoriz : (roundToPx s + roundToPx e).toNat < 2 ^ 31)
    (hVert : (roundToPx t + roundToPx b).toNat < 2 ^ 31) :
    let horiz := roundToPx s + roundToPx e
    let vert := roundToPx t + roundToPx b
    let minW' := layCoerceAtLeast0 (layGetMinWidth c + -horiz)
    let maxW' := layAddMaxWithMinimum (layGetMaxWidth c) (-horiz)
    let minH' := layCoerceAtLeast0 (layGetMinHeight c + -vert)
    let maxH' := layAddMaxWithMinimum (layGetMaxHeight c) (-vert)
    let childC := layConstraints minW' maxW' minH' maxH'
    let mw := layConstrainWidth childC cw
    let mh := layConstrainHeight childC ch
    let outW := layConstrainWidth c (mw + horiz)
    let outH := layConstrainHeight c (mh + vert)
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 c)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.ext (.measureResult outW outH "PaddingNode.lambda$0"), endSt) ∧
      endSt.heap.measuredLog = [(0, childC)] ∧
      layIsValidConstraints childC ∧
      (layGetMinWidth c).toBitVec.sle outW.toBitVec = true ∧
      outW.toBitVec.sle (layGetMaxWidth c).toBitVec = true ∧
      (layGetMinHeight c).toBitVec.sle outH.toBitVec = true ∧
      outH.toBitVec.sle (layGetMaxHeight c).toBitVec = true ∧
      (mw.toNat + horiz.toNat ≤ (layGetMaxWidth c).toNat → mw.toNat + horiz.toNat ≤ outW.toNat) ∧
      (mh.toNat + vert.toNat ≤ (layGetMaxHeight c).toNat → mh.toNat + vert.toNat ≤ outH.toNat) := by
  intro horiz vert minW' maxW' minH' maxH' childC mw mh outW outH
  obtain ⟨hoff, hchild_valid, _, _, _, _⟩ := layOffsetConstraints?_of_valid c horiz vert hc hHoriz hVert
  obtain ⟨endSt, hrun, hlog⟩ := paddingNode_measure_equiv roundToPx s t e b rtl c childC cw ch hoff
  obtain ⟨_, hmaxW31, _, hmaxH31, hWsle, hHsle⟩ := layValidBounds_unpack hc.1
  have houtW_ge : (layGetMinWidth c).toBitVec.sle outW.toBitVec = true := layConstrainWidth_ge_min c _ hWsle
  have houtW_le : outW.toBitVec.sle (layGetMaxWidth c).toBitVec = true := layConstrainWidth_le_max c _
  have houtH_ge : (layGetMinHeight c).toBitVec.sle outH.toBitVec = true := layConstrainHeight_ge_min c _ hHsle
  have houtH_le : outH.toBitVec.sle (layGetMaxHeight c).toBitVec = true := layConstrainHeight_le_max c _
  refine ⟨endSt, hrun, hlog, hchild_valid, houtW_ge, houtW_le, houtH_ge, houtH_le, ?_, ?_⟩
  · intro hfit
    have hsum_nat : (mw + horiz).toNat = mw.toNat + horiz.toNat := by
      have hm : (mw + horiz).toNat = (mw.toNat + horiz.toNat) % 2 ^ 32 := rfl
      rw [hm]; exact Nat.mod_eq_of_lt (by omega)
    have hsum_le : (mw + horiz).toBitVec.sle (layGetMaxWidth c).toBitVec = true := by
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hmaxW31]; omega
    have houtW_lt31 : outW.toNat < 2 ^ 31 :=
      (lay_sle_zero_iff_toNat_lt outW).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) houtW_ge)
    have hge_sum : (mw + horiz).toBitVec.sle outW.toBitVec = true := by
      unfold outW layConstrainWidth layFastCoerceIn
      by_cases hlt : (mw + horiz).toBitVec.slt (layGetMinWidth c).toBitVec = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
        have hnotgt : (layGetMaxWidth c).toBitVec.slt (layGetMinWidth c).toBitVec = false := by
          rw [Bool.eq_false_iff]; intro hgt
          rw [lay_slt_iff_toInt] at hgt; rw [lay_sle_iff_toInt] at hWsle; omega
        rw [ite_eq_right_iff.mpr (fun ht => by rw [hnotgt] at ht; cases ht)]
        rw [lay_sle_iff_toInt]; rw [lay_slt_iff_toInt] at hlt; omega
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hlt)]
        have hnotgt : (layGetMaxWidth c).toBitVec.slt (mw + horiz).toBitVec = false := by
          rw [Bool.eq_false_iff]; intro hgt
          rw [lay_slt_iff_toInt] at hgt; rw [lay_sle_iff_toInt] at hsum_le; omega
        rw [ite_eq_right_iff.mpr (fun ht => by rw [hnotgt] at ht; cases ht)]
        exact lay_sle_refl _
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat houtW_lt31, hsum_nat] at hge_sum
    omega
  · intro hfit
    have hsum_nat : (mh + vert).toNat = mh.toNat + vert.toNat := by
      have hm : (mh + vert).toNat = (mh.toNat + vert.toNat) % 2 ^ 32 := rfl
      rw [hm]; exact Nat.mod_eq_of_lt (by omega)
    have hsum_le : (mh + vert).toBitVec.sle (layGetMaxHeight c).toBitVec = true := by
      rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hmaxH31]; omega
    have houtH_lt31 : outH.toNat < 2 ^ 31 :=
      (lay_sle_zero_iff_toNat_lt outH).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) houtH_ge)
    have hge_sum : (mh + vert).toBitVec.sle outH.toBitVec = true := by
      unfold outH layConstrainHeight layFastCoerceIn
      by_cases hlt : (mh + vert).toBitVec.slt (layGetMinHeight c).toBitVec = true
      · rw [ite_eq_left_iff.mpr (fun hn => absurd hlt hn)]
        have hnotgt : (layGetMaxHeight c).toBitVec.slt (layGetMinHeight c).toBitVec = false := by
          rw [Bool.eq_false_iff]; intro hgt
          rw [lay_slt_iff_toInt] at hgt; rw [lay_sle_iff_toInt] at hHsle; omega
        rw [ite_eq_right_iff.mpr (fun ht => by rw [hnotgt] at ht; cases ht)]
        rw [lay_sle_iff_toInt]; rw [lay_slt_iff_toInt] at hlt; omega
      · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hlt)]
        have hnotgt : (layGetMaxHeight c).toBitVec.slt (mh + vert).toBitVec = false := by
          rw [Bool.eq_false_iff]; intro hgt
          rw [lay_slt_iff_toInt] at hgt; rw [lay_sle_iff_toInt] at hsum_le; omega
        rw [ite_eq_right_iff.mpr (fun ht => by rw [hnotgt] at ht; cases ht)]
        exact lay_sle_refl _
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat houtH_lt31, hsum_nat] at hge_sum
    omega

/-! ### `SizeNode.measure` Universal Symbolic Constraint-Preservation Theorems (158 instructions) -/

private theorem layFastCoerceIn_mono {a b lo hi : UInt32}
    (hle : a.toBitVec.sle b.toBitVec = true) :
    (layFastCoerceIn a lo hi).toBitVec.sle (layFastCoerceIn b lo hi).toBitVec = true := by
  unfold layFastCoerceIn
  rw [lay_sle_iff_toInt] at hle ⊢
  by_cases ha1 : a.toBitVec.slt lo.toBitVec = true <;>
  by_cases hb1 : b.toBitVec.slt lo.toBitVec = true <;>
  simp only [ha1, hb1, ↓reduceIte, Bool.false_eq_true] <;>
  (try rw [lay_slt_iff_toInt] at ha1) <;>
  (try rw [lay_slt_iff_toInt] at hb1) <;>
  (try (by_cases ha2 : hi.toBitVec.slt lo.toBitVec = true <;>
        simp only [ha2, ↓reduceIte, Bool.false_eq_true] <;>
        (try rw [lay_slt_iff_toInt] at ha2))) <;>
  (try (by_cases hb2 : hi.toBitVec.slt b.toBitVec = true <;>
        simp only [hb2, ↓reduceIte, Bool.false_eq_true] <;>
        (try rw [lay_slt_iff_toInt] at hb2))) <;>
  (try (by_cases ha3 : hi.toBitVec.slt a.toBitVec = true <;>
        simp only [ha3, ↓reduceIte, Bool.false_eq_true] <;>
        (try rw [lay_slt_iff_toInt] at ha3))) <;>
  omega

/-- Constraining any valid target constraints `other` inside valid incoming constraints `c` produces
valid wrapped constraints whose bounds lie inside `[minW..maxW] × [minH..maxH]` of `c`. -/
theorem layConstrainConstraints?_of_valid (c other : UInt64)
    (hc : layIsValidConstraints c)
    (hOtherW : (layGetMinWidth other).toBitVec.sle (layGetMaxWidth other).toBitVec = true)
    (hOtherH : (layGetMinHeight other).toBitVec.sle (layGetMaxHeight other).toBitVec = true)
    (hBudget : layConstraintsFitsBudget
      (layFastCoerceIn (layGetMinWidth other) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMaxWidth other) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMinHeight other) (layGetMinHeight c) (layGetMaxHeight c))
      (layFastCoerceIn (layGetMaxHeight other) (layGetMinHeight c) (layGetMaxHeight c)) = true) :
    let wMin := layFastCoerceIn (layGetMinWidth other) (layGetMinWidth c) (layGetMaxWidth c)
    let wMax := layFastCoerceIn (layGetMaxWidth other) (layGetMinWidth c) (layGetMaxWidth c)
    let hMin := layFastCoerceIn (layGetMinHeight other) (layGetMinHeight c) (layGetMaxHeight c)
    let hMax := layFastCoerceIn (layGetMaxHeight other) (layGetMinHeight c) (layGetMaxHeight c)
    let wrapped := layConstraints wMin wMax hMin hMax
    layConstrainConstraints? c other = some wrapped ∧
    layIsValidConstraints wrapped ∧
    layGetMinWidth wrapped = wMin ∧
    layGetMaxWidth wrapped = wMax ∧
    layGetMinHeight wrapped = hMin ∧
    layGetMaxHeight wrapped = hMax ∧
    (layGetMinWidth c).toBitVec.sle wMin.toBitVec = true ∧
    wMin.toBitVec.sle wMax.toBitVec = true ∧
    wMax.toBitVec.sle (layGetMaxWidth c).toBitVec = true ∧
    (layGetMinHeight c).toBitVec.sle hMin.toBitVec = true ∧
    hMin.toBitVec.sle hMax.toBitVec = true ∧
    hMax.toBitVec.sle (layGetMaxHeight c).toBitVec = true := by
  intro wMin wMax hMin hMax wrapped
  obtain ⟨_, hmaxW31, _, hmaxH31, hWsle, hHsle⟩ := layValidBounds_unpack hc.1
  have hwMin_ge : (layGetMinWidth c).toBitVec.sle wMin.toBitVec = true := layFastCoerceIn_ge_lo _ _ _ hWsle
  have hwMax_le : wMax.toBitVec.sle (layGetMaxWidth c).toBitVec = true := layFastCoerceIn_le_hi _ _ _
  have hw_ord : wMin.toBitVec.sle wMax.toBitVec = true := layFastCoerceIn_mono hOtherW
  have hhMin_ge : (layGetMinHeight c).toBitVec.sle hMin.toBitVec = true := layFastCoerceIn_ge_lo _ _ _ hHsle
  have hhMax_le : hMax.toBitVec.sle (layGetMaxHeight c).toBitVec = true := layFastCoerceIn_le_hi _ _ _
  have hh_ord : hMin.toBitVec.sle hMax.toBitVec = true := layFastCoerceIn_mono hOtherH
  have hwMin_ge0 : (0#32).sle wMin.toBitVec = true :=
    lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) hwMin_ge
  have hhMin_ge0 : (0#32).sle hMin.toBitVec = true :=
    lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) hhMin_ge
  have hv : layValidBounds wMin wMax hMin hMax = true := by
    unfold layValidBounds
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; rw [lay_sle_iff_toInt] at hw_ord; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; rw [lay_sle_iff_toInt] at hh_ord; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; rw [lay_sle_iff_toInt] at hwMin_ge0; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; rw [lay_sle_iff_toInt] at hhMin_ge0; omega
  have hcon : layConstrainConstraints? c other = some wrapped := by
    unfold layConstrainConstraints? layConstraints?
    change (if layValidBounds wMin wMax hMin hMax && layConstraintsFitsBudget wMin wMax hMin hMax then some wrapped else none) = some wrapped
    rw [hv, hBudget]; rfl
  obtain ⟨r1, r2, r3, r4⟩ := layConstraints_roundtrip wMin wMax hMin hMax hv hBudget
  have hwrap_valid : layIsValidConstraints wrapped := by
    unfold layIsValidConstraints; rw [r1, r2, r3, r4]; exact ⟨hv, hBudget⟩
  exact ⟨hcon, hwrap_valid, r1, r2, r3, r4, hwMin_ge, hw_ord, hwMax_le, hhMin_ge, hh_ord, hhMax_le⟩

/-- When incoming constraints `c` have finite `maxWidth` and `maxHeight`, constraining ANY target
`other` automatically preserves Compose's 31-bit budget (no separate budget hypothesis needed)! -/
theorem layConstrainConstraints?_of_finite (c other : UInt64)
    (hc : layIsValidConstraints c)
    (hFinW : (layGetMaxWidth c == layInfinity) = false)
    (hFinH : (layGetMaxHeight c == layInfinity) = false) :
    layConstraintsFitsBudget
      (layFastCoerceIn (layGetMinWidth other) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMaxWidth other) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMinHeight other) (layGetMinHeight c) (layGetMaxHeight c))
      (layFastCoerceIn (layGetMaxHeight other) (layGetMinHeight c) (layGetMaxHeight c)) = true := by
  obtain ⟨_, hmaxW31, _, hmaxH31, hWsle, hHsle⟩ := layValidBounds_unpack hc.1
  let wMax := layFastCoerceIn (layGetMaxWidth other) (layGetMinWidth c) (layGetMaxWidth c)
  let hMax := layFastCoerceIn (layGetMaxHeight other) (layGetMinHeight c) (layGetMaxHeight c)
  have hwMax_ge0 : (0#32).sle wMax.toBitVec = true :=
    lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hWsle)
  have hhMax_ge0 : (0#32).sle hMax.toBitVec = true :=
    lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hHsle)
  have hwMax_lt31 : wMax.toNat < 2 ^ 31 := (lay_sle_zero_iff_toNat_lt wMax).mp hwMax_ge0
  have hhMax_lt31 : hMax.toNat < 2 ^ 31 := (lay_sle_zero_iff_toNat_lt hMax).mp hhMax_ge0
  have hwMax_le : wMax.toNat ≤ (layGetMaxWidth c).toNat := by
    have hle := layFastCoerceIn_le_hi (layGetMaxWidth other) (layGetMinWidth c) (layGetMaxWidth c)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hwMax_lt31, Jvm.u32_toInt_eq_toNat hmaxW31] at hle; omega
  have hhMax_le : hMax.toNat ≤ (layGetMaxHeight c).toNat := by
    have hle := layFastCoerceIn_le_hi (layGetMaxHeight other) (layGetMinHeight c) (layGetMaxHeight c)
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat hhMax_lt31, Jvm.u32_toInt_eq_toNat hmaxH31] at hle; omega
  have hwMax_fin : (wMax == layInfinity) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have hne : layGetMaxWidth c ≠ layInfinity := by intro h; rw [h] at hFinW; exact absurd hFinW (by decide)
    have hne_nat : (layGetMaxWidth c).toNat ≠ layInfinity.toNat :=
      fun hn => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
    have h1 := congrArg UInt32.toNat heq
    change wMax.toNat = 2147483647 at h1; change (layGetMaxWidth c).toNat ≠ 2147483647 at hne_nat; omega
  have hhMax_fin : (hMax == layInfinity) = false := by
    simp only [beq_eq_false_iff_ne]; intro heq
    have hne : layGetMaxHeight c ≠ layInfinity := by intro h; rw [h] at hFinH; exact absurd hFinH (by decide)
    have hne_nat : (layGetMaxHeight c).toNat ≠ layInfinity.toNat :=
      fun hn => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
    have h1 := congrArg UInt32.toNat heq
    change hMax.toNat = 2147483647 at h1; change (layGetMaxHeight c).toNat ≠ 2147483647 at hne_nat; omega
  refine layConstraintsFitsBudget_mono hc.2 ?_ ?_ ?_ ?_
  · rw [hFinW, hwMax_fin]; simp; exact hwMax_le
  · rw [hFinH, hhMax_fin]; simp; exact hhMax_le
  · rw [hFinW]; simp; exact hmaxW31
  · rw [hFinH]; simp; exact hmaxH31

private theorem univ_step_constrain {r1 r2 : Float32 → UInt32} {f pc : Nat}
    {prog rest : List JvmInstr} {c other res : UInt64}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : layConstrainConstraints? c other = some res) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "constrain-N9IONVI" "(JJ)J" :: rest)
        ⟨pc, .i64 other :: .i64 c :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f prog (pc + 1) rest ⟨pc + 1, .i64 res :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  change (match layConstrainConstraints? c other with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 v :: srest) locs jh hp))
    | none => Sum.inr none) = _
  rw [h]

private theorem univ_step_constraints {r1 r2 : Float32 → UInt32} {f pc : Nat}
    {prog rest : List JvmInstr} {mnW mxW mnH mxH : UInt32} {res : UInt64}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : layConstraints? mnW mxW mnH mxH = some res) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "Constraints" "(IIII)J" :: rest)
        ⟨pc, .i32 mxH :: .i32 mnH :: .i32 mxW :: .i32 mnW :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f prog (pc + 1) rest ⟨pc + 1, .i64 res :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  change (match layConstraints? mnW mxW mnH mxH with
    | some v => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 v :: srest) locs jh hp))
    | none => Sum.inr none) = _
  rw [h]

private theorem univ_step_isNaN {r1 r2 : Float32 → UInt32} {f pc : Nat}
    {prog rest : List JvmInstr} {x : Float32} {b : Bool}
    {srest : List LayVal} {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : x.isNaN = b) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f + 1) prog pc
        (.invokestatic "java/lang/Float" "isNaN" "(F)Z" :: rest)
        ⟨pc, .f32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f prog (pc + 1) rest
        ⟨pc + 1, .i32 (if b then 1 else 0) :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  change Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i32 (layBoolI32 x.isNaN) :: srest) locs jh hp)) = _
  rw [h]; cases b <;> rfl

/-- Total bit-width required by Compose's packed 64-bit `Constraints` representation. -/
def layBudgetBits (minW maxW minH maxH : UInt32) : Nat :=
  (layBitsNeedForSize (if maxW == layInfinity then minW else maxW)).toNat +
  (layBitsNeedForSize (if maxH == layInfinity then minH else maxH)).toNat

private theorem layConstraintsFitsBudget_of_budgetBits {minW maxW minH maxH : UInt32}
    (hW : (if maxW == layInfinity then minW else maxW).toNat < 2 ^ 31)
    (hH : (if maxH == layInfinity then minH else maxH).toNat < 2 ^ 31)
    (hBud : layBudgetBits minW maxW minH maxH ≤ 31) :
    layConstraintsFitsBudget minW maxW minH maxH = true := by
  unfold layBudgetBits at hBud
  unfold layConstraintsFitsBudget
  dsimp only
  have hbits_le255 : ∀ z : UInt32, z.toNat < 2 ^ 31 → (layBitsNeedForSize z).toNat ≤ 255 := by
    intro z hz
    rcases layBitsNeedForSize_spec z hz with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  let bw := layBitsNeedForSize (if maxW == layInfinity then minW else maxW)
  let bh := layBitsNeedForSize (if maxH == layInfinity then minH else maxH)
  have hbw : bw.toNat ≤ 255 := hbits_le255 _ hW
  have hbh : bh.toNat ≤ 255 := hbits_le255 _ hH
  have hsum_nat : (bw + bh).toNat = bw.toNat + bh.toNat := by
    have hmod : (bw + bh).toNat = (bw.toNat + bh.toNat) % 2 ^ 32 := rfl
    rw [hmod]
    exact Nat.mod_eq_of_lt (by omega)
  change (bw + bh).toBitVec.sle (31 : UInt32).toBitVec = true
  rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), hsum_nat]
  have h31 : (31 : UInt32).toBitVec.toInt = 31 := by decide
  rw [h31]; exact Int.ofNat_le.mpr hBud

/-- **Universal Symbolic Constraint-Preservation Theorem for `SizeNode.measure` (`enforceIncoming = true`)**:
For ANY density converter `roundToPx`, ANY symbolic `minW minH maxW maxH : Float32`, ANY `isLtr : Bool`,
ANY valid incoming constraints `c : UInt64`, and ANY child `(cw, ch : UInt32)` (whose target constraints
`tgt := layTargetConstraints roundToPx minW minH maxW maxH` satisfy `min ≤ max < 2^31` and the
constrained result fits Compose's 31-bit budget `layBudgetBits wMin wMax hMin hMax ≤ 31` — which holds
automatically whenever `c` has finite maxes via `layConstrainConstraints?_of_finite`):
1. Executes Compose's real 158-instruction `SizeNode_measure_prog` from PC 0.
2. Measures the child with exact constrained `wrapped = layConstraints wMin wMax hMin hMax`.
3. **Universal incoming constraint preservation**:
   `layGetMinWidth c ≤ₛ outW ≤ₛ layGetMaxWidth c` AND `layGetMinHeight c ≤ₛ outH ≤ₛ layGetMaxHeight c`.
4. **Universal target-in-incoming clamping**:
   `wMin ≤ₛ outW ≤ₛ wMax` AND `hMin ≤ₛ outH ≤ₛ hMax`! -/
theorem sizeNode_measure_enforceIncoming_universal_equiv
    (roundToPx : Float32 → UInt32) (minW minH maxW maxH : Float32) (isLtr : Bool)
    (c : UInt64) (cw ch : UInt32)
    (hc : layIsValidConstraints c)
    (hTgtW : (layGetMinWidth (layTargetConstraints roundToPx minW minH maxW maxH)).toNat ≤
             (layGetMaxWidth (layTargetConstraints roundToPx minW minH maxW maxH)).toNat)
    (hTgtW31 : (layGetMaxWidth (layTargetConstraints roundToPx minW minH maxW maxH)).toNat < 2 ^ 31)
    (hTgtH : (layGetMinHeight (layTargetConstraints roundToPx minW minH maxW maxH)).toNat ≤
             (layGetMaxHeight (layTargetConstraints roundToPx minW minH maxW maxH)).toNat)
    (hTgtH31 : (layGetMaxHeight (layTargetConstraints roundToPx minW minH maxW maxH)).toNat < 2 ^ 31)
    (hBudget : layBudgetBits
      (layFastCoerceIn (layGetMinWidth (layTargetConstraints roundToPx minW minH maxW maxH)) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMaxWidth (layTargetConstraints roundToPx minW minH maxW maxH)) (layGetMinWidth c) (layGetMaxWidth c))
      (layFastCoerceIn (layGetMinHeight (layTargetConstraints roundToPx minW minH maxW maxH)) (layGetMinHeight c) (layGetMaxHeight c))
      (layFastCoerceIn (layGetMaxHeight (layTargetConstraints roundToPx minW minH maxW maxH)) (layGetMinHeight c) (layGetMaxHeight c)) ≤ 31) :
    let tgt := layTargetConstraints roundToPx minW minH maxW maxH
    let wMin := layFastCoerceIn (layGetMinWidth tgt) (layGetMinWidth c) (layGetMaxWidth c)
    let wMax := layFastCoerceIn (layGetMaxWidth tgt) (layGetMinWidth c) (layGetMaxWidth c)
    let hMin := layFastCoerceIn (layGetMinHeight tgt) (layGetMinHeight c) (layGetMaxHeight c)
    let hMax := layFastCoerceIn (layGetMaxHeight tgt) (layGetMinHeight c) (layGetMaxHeight c)
    let wrapped := layConstraints wMin wMax hMin hMax
    let outW := layConstrainWidth wrapped cw
    let outH := layConstrainHeight wrapped ch
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 SizeNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 c)]
          { objects := #[laySizeNodeObj minW minH maxW maxH true] }) =
        some (.ext (.measureResult outW outH "SizeNode.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, wrapped)] ∧
      layIsValidConstraints wrapped ∧
      (layGetMinWidth c).toBitVec.sle outW.toBitVec = true ∧
      outW.toBitVec.sle (layGetMaxWidth c).toBitVec = true ∧
      (layGetMinHeight c).toBitVec.sle outH.toBitVec = true ∧
      outH.toBitVec.sle (layGetMaxHeight c).toBitVec = true ∧
      wMin.toBitVec.sle outW.toBitVec = true ∧
      outW.toBitVec.sle wMax.toBitVec = true ∧
      hMin.toBitVec.sle outH.toBitVec = true ∧
      outH.toBitVec.sle hMax.toBitVec = true := by
  intro tgt wMin wMax hMin hMax wrapped outW outH
  obtain ⟨_, hmaxW31, _, hmaxH31, hWsle, hHsle⟩ := layValidBounds_unpack hc.1
  have hTgtW_sle : (layGetMinWidth tgt).toBitVec.sle (layGetMaxWidth tgt).toBitVec = true := by
    dsimp only [tgt]
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hTgtW31]; omega
  have hTgtH_sle : (layGetMinHeight tgt).toBitVec.sle (layGetMaxHeight tgt).toBitVec = true := by
    dsimp only [tgt]
    rw [lay_sle_iff_toInt, Jvm.u32_toInt_eq_toNat (by omega), Jvm.u32_toInt_eq_toNat hTgtH31]; omega
  have hwMin31 : wMin.toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt wMin).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hWsle))
  have hwMax31 : wMax.toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt wMax).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hWsle))
  have hhMin31 : hMin.toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt hMin).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hHsle))
  have hhMax31 : hMax.toNat < 2 ^ 31 :=
    (lay_sle_zero_iff_toNat_lt hMax).mp (lay_sle_trans ((lay_sle_zero_iff_toNat_lt _).mpr (by omega)) (layFastCoerceIn_ge_lo _ _ _ hHsle))
  have hBudgetBool : layConstraintsFitsBudget wMin wMax hMin hMax = true :=
    layConstraintsFitsBudget_of_budgetBits
      (by split; exact hwMin31; exact hwMax31)
      (by split; exact hhMin31; exact hhMax31)
      hBudget
  obtain ⟨hcon, hwrap_valid, rwMin, rwMax, rhMin, rhMax,
      hwMin_ge, hw_ord, hwMax_le, hhMin_ge, hh_ord, hhMax_le⟩ :=
    layConstrainConstraints?_of_valid c tgt hc hTgtW_sle hTgtH_sle hBudgetBool
  let prog := SizeNode_measure_prog
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH true] }
  let st0 := layInitState [
    (0, .heapRef 0), (1, .ext (.measureScope isLtr)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i64 c)] jh0
  let locs12 := layStores st0.locals [(8, .i64 tgt), (10, .i32 0)]
  have h0_12 : Jvm.stepFastUntil (mkLayHooks roundToPx) 12 80 prog 0 prog st0 =
      some (68, prog.drop 12, ⟨12, [.i64 tgt, .i64 c], locs12, jh0, {}⟩) := by jvm_rfl
  let st_end : LayState := ⟨157, [.ext (.measureResult outW outH "SizeNode.lambda$1")],
    layStores locs12 [(5, .i64 wrapped), (7, .ext (.placeable 0 outW outH none))],
    jh0, { measuredLog := [(0, wrapped)] }⟩
  have h13_157 : Jvm.stepFastUntil (mkLayHooks roundToPx) 157 67 prog 13 (prog.drop 13)
      ⟨13, [.i64 wrapped], locs12, jh0, {}⟩ =
      some (48, prog.drop 157, st_end) := by jvm_rfl
  have hfull_fast : Jvm.runJvmResFast (mkLayHooks roundToPx) 80 prog 0 prog st0 =
      some (.ext (.measureResult outW outH "SizeNode.lambda$1"), st_end) := by
    rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h0_12]
    have h12 : Jvm.runJvmResFast (mkLayHooks roundToPx) 68 prog 12 (prog.drop 12)
        ⟨12, [.i64 tgt, .i64 c], locs12, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 67 prog 13 (prog.drop 13)
          ⟨13, [.i64 wrapped], locs12, jh0, {}⟩ :=
      univ_step_constrain hcon
    rw [h12, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h13_157]
    jvm_rfl
  have hfull := Jvm.runJvmRes_of_runJvmResFast0 (mkLayHooks roundToPx) _ _ _ _ rfl hfull_fast
  have houtW_ge_wMin : wMin.toBitVec.sle outW.toBitVec = true := by
    have hg := layConstrainWidth_ge_min wrapped cw (by rw [rwMin, rwMax]; exact hw_ord)
    rw [rwMin] at hg; exact hg
  have houtW_le_wMax : outW.toBitVec.sle wMax.toBitVec = true := by
    have hl := layConstrainWidth_le_max wrapped cw
    rw [rwMax] at hl; exact hl
  have houtH_ge_hMin : hMin.toBitVec.sle outH.toBitVec = true := by
    have hg := layConstrainHeight_ge_min wrapped ch (by rw [rhMin, rhMax]; exact hh_ord)
    rw [rhMin] at hg; exact hg
  have houtH_le_hMax : outH.toBitVec.sle hMax.toBitVec = true := by
    have hl := layConstrainHeight_le_max wrapped ch
    rw [rhMax] at hl; exact hl
  exact ⟨st_end, hfull, rfl, hwrap_valid,
    lay_sle_trans hwMin_ge houtW_ge_wMin,
    lay_sle_trans houtW_le_wMax hwMax_le,
    lay_sle_trans hhMin_ge houtH_ge_hMin,
    lay_sle_trans houtH_le_hMax hhMax_le,
    houtW_ge_wMin, houtW_le_wMax, houtH_ge_hMin, houtH_le_hMax⟩

/-- **Universal Symbolic Required-Size Enforcement Theorem for `SizeNode.measure` (`enforceIncoming = false`)**:
For ANY density converter `roundToPx`, ANY specified symbolic `minW minH maxW maxH : Float32`
(`isNaN = false`), ANY `isLtr : Bool`, ANY incoming `c : UInt64` (even narrower than the node's own
bounds!), and ANY child `(cw, ch : UInt32)` (whose resolved target bounds fit Compose's 31-bit budget):
1. Executes Compose's real 158-instruction `SizeNode_measure_prog` (`enforceIncoming = false`) from PC 0.
2. Overrides incoming constraints `c` and measures the child with exact target constraints `tgt`.
3. **Universal required-size bounds**:
   `tMinW ≤ₛ outW ≤ₛ tMaxW` AND `tMinH ≤ₛ outH ≤ₛ tMaxH`, independent of `c`! -/
theorem sizeNode_measure_requiredSize_universal_equiv
    (roundToPx : Float32 → UInt32) (minW minH maxW maxH : Float32) (isLtr : Bool)
    (c : UInt64) (cw ch : UInt32)
    (hMinW : minW.isNaN = false) (hMaxW : maxW.isNaN = false)
    (hMinH : minH.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hBudget : layBudgetBits
      (let v := layFastCoerceIn (roundToPx minW) 0 (layCoerceAtLeast0 (roundToPx maxW))
       if v == layInfinity then 0 else v)
      (layCoerceAtLeast0 (roundToPx maxW))
      (let v := layFastCoerceIn (roundToPx minH) 0 (layCoerceAtLeast0 (roundToPx maxH))
       if v == layInfinity then 0 else v)
      (layCoerceAtLeast0 (roundToPx maxH)) ≤ 31) :
    let tMaxW := layCoerceAtLeast0 (roundToPx maxW)
    let tMaxH := layCoerceAtLeast0 (roundToPx maxH)
    let tMinW := let v := layFastCoerceIn (roundToPx minW) 0 tMaxW; if v == layInfinity then 0 else v
    let tMinH := let v := layFastCoerceIn (roundToPx minH) 0 tMaxH; if v == layInfinity then 0 else v
    let tgt := layConstraints tMinW tMaxW tMinH tMaxH
    let outW := layConstrainWidth tgt cw
    let outH := layConstrainHeight tgt ch
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 200 SizeNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 c)]
          { objects := #[laySizeNodeObj minW minH maxW maxH false] }) =
        some (.ext (.measureResult outW outH "SizeNode.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, tgt)] ∧
      layIsValidConstraints tgt ∧
      tMinW.toBitVec.sle outW.toBitVec = true ∧
      outW.toBitVec.sle tMaxW.toBitVec = true ∧
      tMinH.toBitVec.sle outH.toBitVec = true ∧
      outH.toBitVec.sle tMaxH.toBitVec = true := by
  intro tMaxW tMaxH tMinW tMinH tgt outW outH
  have hTgt_eq : layTargetConstraints roundToPx minW minH maxW maxH = tgt := by
    unfold layTargetConstraints
    simp [hMinW, hMaxW, hMinH, hMaxH, tMaxW, tMaxH, tMinW, tMinH, tgt]
  have htMaxW_ge0 : (0#32).sle tMaxW.toBitVec = true := layCoerceAtLeast0_ge0 _
  have htMaxH_ge0 : (0#32).sle tMaxH.toBitVec = true := layCoerceAtLeast0_ge0 _
  have htMinW_bounds : (0#32).sle tMinW.toBitVec = true ∧ tMinW.toBitVec.sle tMaxW.toBitVec = true := by
    dsimp only [tMinW]
    by_cases hinf : (layFastCoerceIn (roundToPx minW) 0 tMaxW == layInfinity) = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hinf hn)]
      exact ⟨lay_sle_refl _, htMaxW_ge0⟩
    · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hinf)]
      exact ⟨layFastCoerceIn_ge_lo _ _ _ htMaxW_ge0, layFastCoerceIn_le_hi _ _ _⟩
  have htMinH_bounds : (0#32).sle tMinH.toBitVec = true ∧ tMinH.toBitVec.sle tMaxH.toBitVec = true := by
    dsimp only [tMinH]
    by_cases hinf : (layFastCoerceIn (roundToPx minH) 0 tMaxH == layInfinity) = true
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hinf hn)]
      exact ⟨lay_sle_refl _, htMaxH_ge0⟩
    · rw [ite_eq_right_iff.mpr (fun ht => absurd ht hinf)]
      exact ⟨layFastCoerceIn_ge_lo _ _ _ htMaxH_ge0, layFastCoerceIn_le_hi _ _ _⟩
  have hv : layValidBounds tMinW tMaxW tMinH tMaxH = true := by
    unfold layValidBounds
    simp only [Bool.and_eq_true, Bool.not_eq_true']
    have hW1 := htMinW_bounds.1; have hW2 := htMinW_bounds.2
    have hH1 := htMinH_bounds.1; have hH2 := htMinH_bounds.2
    rw [lay_sle_iff_toInt] at hW1 hW2 hH1 hH2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; omega
    · rw [Bool.eq_false_iff]; intro h; rw [lay_slt_iff_toInt] at h; omega
  have hBudgetBool : layConstraintsFitsBudget tMinW tMaxW tMinH tMaxH = true :=
    layConstraintsFitsBudget_of_budgetBits
      (by split; exact (lay_sle_zero_iff_toNat_lt _).mp htMinW_bounds.1; exact (lay_sle_zero_iff_toNat_lt _).mp htMaxW_ge0)
      (by split; exact (lay_sle_zero_iff_toNat_lt _).mp htMinH_bounds.1; exact (lay_sle_zero_iff_toNat_lt _).mp htMaxH_ge0)
      hBudget
  have hcons_some : layConstraints? tMinW tMaxW tMinH tMaxH = some tgt := by
    unfold layConstraints?; rw [hv, hBudgetBool]; rfl
  obtain ⟨rt1, rt2, rt3, rt4⟩ := layConstraints_roundtrip tMinW tMaxW tMinH tMaxH hv hBudgetBool
  have htgt_valid : layIsValidConstraints tgt := by
    unfold layIsValidConstraints; rw [rt1, rt2, rt3, rt4]; exact ⟨hv, hBudgetBool⟩
  let prog := SizeNode_measure_prog
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH false] }
  let st0 := layInitState [
    (0, .heapRef 0), (1, .ext (.measureScope isLtr)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i64 c)] jh0
  let locs20 := layStores st0.locals [(8, .i64 tgt), (10, .i32 0), (11, .f32 minW), (12, .i32 0)]
  have h0_4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 200 prog 0 prog st0 =
      some (196, prog.drop 4, ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩) := by
    jvm_rfl
  have h4_20 : Jvm.stepFastUntil (mkLayHooks roundToPx) 20 196 prog 4 (prog.drop 4)
      ⟨4, [.i64 tgt], st0.locals, jh0, {}⟩ =
      some (184, prog.drop 20, ⟨20, [.f32 minW], locs20, jh0, {}⟩) := by jvm_rfl
  let locs50 := layStores locs20 [(14, .i32 (layGetMinWidth tgt)), (12, .f32 maxW), (13, .i32 0)]
  have h21_50 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 183 prog 21 (prog.drop 21)
      ⟨21, [.i32 0], locs20, jh0, {}⟩ =
      some (169, prog.drop 50, ⟨50, [.f32 maxW], locs50, jh0, {}⟩) := by jvm_rfl
  let locs80 := layStores locs50 [(11, .i32 (layGetMaxWidth tgt)), (13, .f32 minH), (15, .i32 0)]
  have h51_80 : Jvm.stepFastUntil (mkLayHooks roundToPx) 80 168 prog 51 (prog.drop 51)
      ⟨51, [.i32 0], locs50, jh0, {}⟩ =
      some (154, prog.drop 80, ⟨80, [.f32 minH], locs80, jh0, {}⟩) := by jvm_rfl
  let locs110 := layStores locs80 [(12, .i32 (layGetMinHeight tgt)), (15, .f32 maxH), (16, .i32 0)]
  have h81_110 : Jvm.stepFastUntil (mkLayHooks roundToPx) 110 153 prog 81 (prog.drop 81)
      ⟨81, [.i32 0], locs80, jh0, {}⟩ =
      some (139, prog.drop 110, ⟨110, [.f32 maxH], locs110, jh0, {}⟩) := by jvm_rfl
  let locs138 := layStores locs110 [(13, .i32 (layGetMaxHeight tgt))]
  have h111_138 : Jvm.stepFastUntil (mkLayHooks roundToPx) 138 138 prog 111 (prog.drop 111)
      ⟨111, [.i32 0], locs110, jh0, {}⟩ =
      some (126, prog.drop 138,
        ⟨138, [.i32 (layGetMaxHeight tgt), .i32 (layGetMinHeight tgt),
               .i32 (layGetMaxWidth tgt), .i32 (layGetMinWidth tgt)], locs138, jh0, {}⟩) := by jvm_rfl
  let st_end : LayState := ⟨157, [.ext (.measureResult outW outH "SizeNode.lambda$1")],
    layStores locs138 [(5, .i64 tgt), (7, .ext (.placeable 0 outW outH none))],
    jh0, { measuredLog := [(0, tgt)] }⟩
  have h139_157 : Jvm.stepFastUntil (mkLayHooks roundToPx) 157 125 prog 139 (prog.drop 139)
      ⟨139, [.i64 tgt], locs138, jh0, {}⟩ =
      some (107, prog.drop 157, st_end) := by jvm_rfl
  have hfull_fast : Jvm.runJvmResFast (mkLayHooks roundToPx) 200 prog 0 prog st0 =
      some (.ext (.measureResult outW outH "SizeNode.lambda$1"), st_end) := by
    rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h0_4, hTgt_eq]
    rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4_20]
    have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 184 prog 20 (prog.drop 20)
        ⟨20, [.f32 minW], locs20, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 183 prog 21 (prog.drop 21)
          ⟨21, [.i32 0], locs20, jh0, {}⟩ := univ_step_isNaN hMinW
    rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h21_50]
    have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 169 prog 50 (prog.drop 50)
        ⟨50, [.f32 maxW], locs50, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 168 prog 51 (prog.drop 51)
          ⟨51, [.i32 0], locs50, jh0, {}⟩ := univ_step_isNaN hMaxW
    rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h51_80]
    have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 154 prog 80 (prog.drop 80)
        ⟨80, [.f32 minH], locs80, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 153 prog 81 (prog.drop 81)
          ⟨81, [.i32 0], locs80, jh0, {}⟩ := univ_step_isNaN hMinH
    rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h81_110]
    have hs4 : Jvm.runJvmResFast (mkLayHooks roundToPx) 139 prog 110 (prog.drop 110)
        ⟨110, [.f32 maxH], locs110, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 138 prog 111 (prog.drop 111)
          ⟨111, [.i32 0], locs110, jh0, {}⟩ := univ_step_isNaN hMaxH
    rw [hs4, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h111_138]
    have h138 : Jvm.runJvmResFast (mkLayHooks roundToPx) 126 prog 138 (prog.drop 138)
        ⟨138, [.i32 (layGetMaxHeight tgt), .i32 (layGetMinHeight tgt),
               .i32 (layGetMaxWidth tgt), .i32 (layGetMinWidth tgt)], locs138, jh0, {}⟩ =
        Jvm.runJvmResFast (mkLayHooks roundToPx) 125 prog 139 (prog.drop 139)
          ⟨139, [.i64 tgt], locs138, jh0, {}⟩ := by
      rw [rt1, rt2, rt3, rt4]
      exact univ_step_constraints hcons_some
    rw [h138, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h139_157]
    jvm_rfl
  have hfull := Jvm.runJvmRes_of_runJvmResFast0 (mkLayHooks roundToPx) _ _ _ _ rfl hfull_fast
  have houtW_ge : tMinW.toBitVec.sle outW.toBitVec = true := by
    have hg := layConstrainWidth_ge_min tgt cw (by rw [rt1, rt2]; exact htMinW_bounds.2)
    rw [rt1] at hg; exact hg
  have houtW_le : outW.toBitVec.sle tMaxW.toBitVec = true := by
    have hl := layConstrainWidth_le_max tgt cw
    rw [rt2] at hl; exact hl
  have houtH_ge : tMinH.toBitVec.sle outH.toBitVec = true := by
    have hg := layConstrainHeight_ge_min tgt ch (by rw [rt3, rt4]; exact htMinH_bounds.2)
    rw [rt3] at hg; exact hg
  have houtH_le : outH.toBitVec.sle tMaxH.toBitVec = true := by
    have hl := layConstrainHeight_le_max tgt ch
    rw [rt4] at hl; exact hl
  exact ⟨st_end, hfull, rfl, htgt_valid, houtW_ge, houtW_le, houtH_ge, houtH_le⟩

end PaddingAndSizeUniversalBounds

end ExternalDeps.KotlinJvmVerification

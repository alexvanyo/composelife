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

import models.GeometryExtensionsModel

namespace Geometry.KotlinModel

/-- Injectivity of `Int32.toUInt32`. -/
theorem int32_toUInt32_inj {a b : Int32} (h : a.toUInt32 = b.toUInt32) : a = b := by
  cases a; cases b; cases h; rfl

/-- Injectivity of `UInt32.toInt32`. -/
theorem uint32_toInt32_inj {a b : UInt32} (h : a.toInt32 = b.toInt32) : a = b := by
  cases a; cases b
  injection h with h'

/-- Unpacking `x` from `packOffset x y` recovers `x`. -/
theorem offsetX_pack (x y : Int32) : offsetX (packOffset x y) = x := by
  rcases x with ⟨⟨bx⟩⟩
  rcases y with ⟨⟨by_⟩⟩
  apply int32_toUInt32_inj
  apply congrArg UInt32.ofBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((((BitVec.setWidth 64 bx) <<< 32) ||| (BitVec.setWidth 64 by_)) >>> 32).setWidth 32).getLsbD i =
    bx.getLsbD i
  have hi64 : i < 64 := by omega
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : 32 + i - 32 = i := by omega
  simp [hi, hi64, h1, h2, h3]

/-- Unpacking `y` from `packOffset x y` recovers `y`. -/
theorem offsetY_pack (x y : Int32) : offsetY (packOffset x y) = y := by
  rcases x with ⟨⟨bx⟩⟩
  rcases y with ⟨⟨by_⟩⟩
  apply int32_toUInt32_inj
  apply congrArg UInt32.ofBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((((BitVec.setWidth 64 bx) <<< 32) ||| (BitVec.setWidth 64 by_)).setWidth 32)).getLsbD i =
    by_.getLsbD i
  simp [hi]

/-- Re-packing `(offsetX p, offsetY p)` recovers `p`. -/
theorem packOffset_unpack (p : UInt64) : packOffset (offsetX p) (offsetY p) = p := by
  rcases p with ⟨bp⟩
  apply congrArg UInt64.ofBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (((BitVec.setWidth 64 ((bp >>> 32).setWidth 32)) <<< 32) |||
    (BitVec.setWidth 64 (bp.setWidth 32))).getLsbD i = bp.getLsbD i
  by_cases hlt : i < 32
  · simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, hlt]
  · have hi_sub : i - 32 < 32 := by omega
    have hi_sub64 : i - 32 < 64 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [BitVec.getLsbD_setWidth, hi, hlt, hi_sub, hi_sub64, hadd]

/-- Helper connecting `v.toInt32.toInt` directly to `v.toNat`. -/
theorem uint32_toInt32_toInt (v : UInt32) :
    v.toInt32.toInt = if 2 * v.toNat < 2 ^ 32 then (v.toNat : Int) else (v.toNat : Int) - 2 ^ 32 := by
  change v.toBitVec.toInt = _
  rw [BitVec.toInt_eq_toNat_cond]
  rfl

/-- Signed `Int` value of `absI32UInt v` equals `Int.natAbs v.toInt32.toInt` when `v ≠ 0x80000000`. -/
theorem absI32UInt_toInt {v : UInt32} (hne : v ≠ 0x80000000) :
    (absI32UInt v).toInt32.toInt = (v.toInt32.toInt).natAbs := by
  dsimp [absI32UInt]
  have hv_lt : v.toNat < 2 ^ 32 := v.toNat_lt
  have hv_ne : v.toNat ≠ 2 ^ 31 := fun h => hne (UInt32.toNat.inj h)
  have hslt : v.toBitVec.slt 0#32 = decide (v.toInt32.toInt < 0) := rfl
  have hvi := uint32_toInt32_toInt v
  rw [hslt]
  by_cases hneg : v.toInt32.toInt < 0
  · have hv_gt : 2 ^ 31 < v.toNat := by split at hvi <;> omega
    have hnv_nat : (-v).toNat = 2 ^ 32 - v.toNat := by
      change (2 ^ 32 - v.toNat) % 2 ^ 32 = 2 ^ 32 - v.toNat
      exact Nat.mod_eq_of_lt (by omega)
    have hnvi := uint32_toInt32_toInt (-v)
    rw [hnv_nat] at hnvi
    simp only [decide_eq_true hneg, ↓reduceIte]
    split at hvi <;> split at hnvi <;> omega
  · simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
    split at hvi <;> omega

theorem absI32UInt_nonneg_toNat {v : UInt32} (hne : v ≠ 0x80000000) :
    (absI32UInt v).toBitVec.slt 0#32 = false ∧ (absI32UInt v).toNat = (v.toInt32.toInt).natAbs := by
  have hi := absI32UInt_toInt hne
  have hslt : (absI32UInt v).toBitVec.slt 0#32 = decide ((absI32UInt v).toInt32.toInt < 0) := rfl
  have hslt_f : (absI32UInt v).toBitVec.slt 0#32 = false := by
    rw [hslt, decide_eq_false (by omega)]
  have hai := uint32_toInt32_toInt (absI32UInt v)
  rw [hi] at hai
  have halt : (absI32UInt v).toNat < 2 ^ 32 := (absI32UInt v).toNat_lt
  refine ⟨hslt_f, ?_⟩
  split at hai <;> omega

private theorem uint32_neg_neg (u : UInt32) : -(-u) = u := by
  rcases u with ⟨b⟩
  apply congrArg UInt32.ofBitVec
  exact BitVec.neg_neg

theorem absI32UInt_neg (x : Int32) :
    absI32UInt (-x).toUInt32 = absI32UInt x.toUInt32 := by
  dsimp [absI32UInt]
  have hneg_u32 : (-x).toUInt32 = -x.toUInt32 := rfl
  rw [hneg_u32]
  have hx_lt : x.toUInt32.toNat < 2 ^ 32 := x.toUInt32.toNat_lt
  have hslt1 : x.toUInt32.toBitVec.slt 0#32 = decide (x.toUInt32.toInt32.toInt < 0) := rfl
  have hslt2 : (-x.toUInt32).toBitVec.slt 0#32 = decide ((-x.toUInt32).toInt32.toInt < 0) := rfl
  have hxi := uint32_toInt32_toInt x.toUInt32
  have hnvi := uint32_toInt32_toInt (-x.toUInt32)
  have hnv_nat : (-x.toUInt32).toNat = if x.toUInt32.toNat = 0 then 0 else 2 ^ 32 - x.toUInt32.toNat := by
    change (2 ^ 32 - x.toUInt32.toNat) % 2 ^ 32 = _
    split
    · next h0 => simp [h0]
    · next hne => exact Nat.mod_eq_of_lt (by omega)
  by_cases h0 : x.toUInt32.toNat = 0
  · have hx0 : x.toUInt32 = 0 := UInt32.toNat.inj h0
    simp [hx0]
  by_cases hmin : x.toUInt32.toNat = 2 ^ 31
  · have hxmin : x.toUInt32 = 0x80000000 := UInt32.toNat.inj hmin
    rw [hxmin]
    decide
  have hnn : -(-x.toUInt32) = x.toUInt32 := uint32_neg_neg x.toUInt32
  simp only [hnv_nat, h0, ↓reduceIte] at hnvi
  rw [hslt1, hslt2]
  split at hxi <;> split at hnvi
  · exfalso; omega
  · rw [decide_eq_true (by omega : (-x.toUInt32).toInt32.toInt < 0),
      decide_eq_false (by omega : ¬ x.toUInt32.toInt32.toInt < 0)]
    simp [hnn]
  · rw [decide_eq_false (by omega : ¬ (-x.toUInt32).toInt32.toInt < 0),
      decide_eq_true (by omega : x.toUInt32.toInt32.toInt < 0)]
    simp
  · exfalso; omega

/-- Cancellation `(a + b) - b = a` on `Int32` even with wrap-around. -/
theorem int32_add_sub_cancel_right (a b : Int32) : a + b - b = a := by
  rcases a with ⟨⟨ba⟩⟩; rcases b with ⟨⟨bb⟩⟩
  apply int32_toUInt32_inj
  apply congrArg UInt32.ofBitVec
  apply BitVec.eq_of_toNat_eq
  change (2 ^ 32 - bb.toNat + (ba.toNat + bb.toNat) % 2 ^ 32) % 2 ^ 32 = ba.toNat
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have ha : ba.toNat < 2 ^ 32 := ba.isLt
  have hb : bb.toNat < 2 ^ 32 := bb.isLt
  have hsum : 2 ^ 32 - bb.toNat + (ba.toNat + bb.toNat) = 2 ^ 32 + ba.toNat := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt ha]

/-- Right cancellation `a + c = b + c → a = b` on `Int32`. -/
theorem int32_add_right_cancel {a b c : Int32} (h : a + c = b + c) : a = b := by
  have h1 := congrArg (· - c) h
  simpa only [int32_add_sub_cancel_right] using h1

/-- Non-overflowing signed `Int32` addition preserves exact integer sum. -/
theorem int32_toInt_add_of_bounds {a b : Int32}
    (hlo : -(2 ^ 31 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem chebyshevDistanceModel_eq_natMax_Impl (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue) :
    (chebyshevDistanceModel p).toInt32.toInt =
      max (offsetX p).toInt.natAbs (offsetY p).toInt.natAbs ∧
    (chebyshevDistanceModel p).toBitVec.slt 0#32 = false := by
  have hx32 : (offsetX p).toUInt32 ≠ 0x80000000 := fun h => hx (int32_toUInt32_inj h)
  have hy32 : (offsetY p).toUInt32 ≠ 0x80000000 := fun h => hy (int32_toUInt32_inj h)
  rcases absI32UInt_nonneg_toNat hx32 with ⟨hsx, hnx⟩
  rcases absI32UInt_nonneg_toNat hy32 with ⟨hsy, hny⟩
  dsimp [chebyshevDistanceModel, maxI32UInt]
  have hslt : (absI32UInt (offsetX p).toUInt32).toBitVec.slt (absI32UInt (offsetY p).toUInt32).toBitVec =
      decide (((offsetX p).toInt.natAbs : Int) < ((offsetY p).toInt.natAbs : Int)) := by
    change decide ((absI32UInt (offsetX p).toUInt32).toInt32.toInt <
        (absI32UInt (offsetY p).toUInt32).toInt32.toInt) = _
    rw [absI32UInt_toInt hx32, absI32UInt_toInt hy32]
    rfl
  rw [hslt]
  split
  · next hlt =>
    rw [decide_eq_true_iff] at hlt
    refine ⟨?_, hsy⟩
    rw [absI32UInt_toInt hy32]
    change ((offsetY p).toInt.natAbs : Int) = _
    omega
  · next hge =>
    rw [decide_eq_true_eq] at hge
    refine ⟨?_, hsx⟩
    rw [absI32UInt_toInt hx32]
    change ((offsetX p).toInt.natAbs : Int) = _
    omega

theorem manhattanDistanceModel_eq_natAdd_Impl (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue)
    (hsum : (offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs < 2 ^ 31) :
    (manhattanDistanceModel p).toInt32.toInt =
      ((offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs : Nat) ∧
    (manhattanDistanceModel p).toBitVec.slt 0#32 = false := by
  have hx32 : (offsetX p).toUInt32 ≠ 0x80000000 := fun h => hx (int32_toUInt32_inj h)
  have hy32 : (offsetY p).toUInt32 ≠ 0x80000000 := fun h => hy (int32_toUInt32_inj h)
  rcases absI32UInt_nonneg_toNat hx32 with ⟨_, hnx⟩
  rcases absI32UInt_nonneg_toNat hy32 with ⟨_, hny⟩
  have hnx' : (absI32UInt (offsetX p).toUInt32).toNat = (offsetX p).toInt.natAbs := hnx
  have hny' : (absI32UInt (offsetY p).toUInt32).toNat = (offsetY p).toInt.natAbs := hny
  dsimp [manhattanDistanceModel]
  have hadd : (absI32UInt (offsetX p).toUInt32 + absI32UInt (offsetY p).toUInt32).toNat =
      (offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs := by
    change ((absI32UInt (offsetX p).toUInt32).toNat + (absI32UInt (offsetY p).toUInt32).toNat) % 2 ^ 32 = _
    rw [hnx', hny']
    exact Nat.mod_eq_of_lt (by omega)
  have hti : (absI32UInt (offsetX p).toUInt32 + absI32UInt (offsetY p).toUInt32).toInt32.toInt =
      ((offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs : Nat) := by
    have hcond := uint32_toInt32_toInt (absI32UInt (offsetX p).toUInt32 + absI32UInt (offsetY p).toUInt32)
    rw [hadd] at hcond
    split at hcond <;> omega
  have hslt : (absI32UInt (offsetX p).toUInt32 + absI32UInt (offsetY p).toUInt32).toBitVec.slt 0#32 = false := by
    change decide ((absI32UInt (offsetX p).toUInt32 + absI32UInt (offsetY p).toUInt32).toInt32.toInt < 0) = false
    rw [hti, decide_eq_false_iff_not]
    omega
  exact ⟨hti, hslt⟩

theorem chebyshevDistanceModel_neg_Impl (x y : Int32) :
    chebyshevDistanceModel (packOffset (-x) (-y)) = chebyshevDistanceModel (packOffset x y) := by
  simp only [chebyshevDistanceModel, offsetX_pack, offsetY_pack, absI32UInt_neg]

theorem manhattanDistanceModel_neg_Impl (x y : Int32) :
    manhattanDistanceModel (packOffset (-x) (-y)) = manhattanDistanceModel (packOffset x y) := by
  simp only [manhattanDistanceModel, offsetX_pack, offsetY_pack, absI32UInt_neg]

theorem chebyshevDistanceModel_swap_Impl (x y : Int32) :
    chebyshevDistanceModel (packOffset x y) = chebyshevDistanceModel (packOffset y x) := by
  dsimp [chebyshevDistanceModel, maxI32UInt]
  simp only [offsetX_pack, offsetY_pack]
  by_cases heq : absI32UInt x.toUInt32 = absI32UInt y.toUInt32
  · simp [heq]
  have hlt1 : ∀ a b : UInt32, a ≠ b →
      (if a.toBitVec.slt b.toBitVec then b else a) = if b.toBitVec.slt a.toBitVec then a else b := by
    intro a b hne
    change (if decide (a.toInt32.toInt < b.toInt32.toInt) then b else a) =
      if decide (b.toInt32.toInt < a.toInt32.toInt) then a else b
    have hne_int : a.toInt32.toInt ≠ b.toInt32.toInt := fun h => hne (uint32_toInt32_inj (Int32.toInt.inj h))
    by_cases h1 : a.toInt32.toInt < b.toInt32.toInt
    · simp [h1, show ¬ b.toInt32.toInt < a.toInt32.toInt by omega]
    · simp [h1, show b.toInt32.toInt < a.toInt32.toInt by omega]
  exact hlt1 _ _ heq

theorem manhattanDistanceModel_swap_Impl (x y : Int32) :
    manhattanDistanceModel (packOffset x y) = manhattanDistanceModel (packOffset y x) := by
  simp only [manhattanDistanceModel, offsetX_pack, offsetY_pack, UInt32.add_comm]

theorem chebyshevDistanceModel_eq_zero_iff_Impl (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue) :
    chebyshevDistanceModel p = 0 ↔ p = 0 := by
  rcases chebyshevDistanceModel_eq_natMax_Impl p hx hy with ⟨hm, _⟩
  constructor
  · intro h0
    have hzi : (chebyshevDistanceModel p).toInt32.toInt = 0 := by rw [h0]; rfl
    rw [hm] at hzi
    have hx0 : offsetX p = 0 := by
      apply Int32.toInt.inj; change (offsetX p).toInt = 0; omega
    have hy0 : offsetY p = 0 := by
      apply Int32.toInt.inj; change (offsetY p).toInt = 0; omega
    have h := packOffset_unpack p
    rw [hx0, hy0] at h
    exact h.symm
  · intro hp0
    subst hp0
    decide

theorem norm_equivalence_Impl (p : UInt64)
    (hx : offsetX p ≠ Int32.minValue) (hy : offsetY p ≠ Int32.minValue)
    (hsum : (offsetX p).toInt.natAbs + (offsetY p).toInt.natAbs < 2 ^ 31) :
    (chebyshevDistanceModel p).toInt32.toInt ≤ (manhattanDistanceModel p).toInt32.toInt ∧
    (manhattanDistanceModel p).toInt32.toInt ≤ 2 * (chebyshevDistanceModel p).toInt32.toInt := by
  rcases chebyshevDistanceModel_eq_natMax_Impl p hx hy with ⟨hc, _⟩
  rcases manhattanDistanceModel_eq_natAdd_Impl p hx hy hsum with ⟨hm, _⟩
  omega

theorem manhattanDistanceModel_triangle_Impl (a b : UInt64)
    (hax : -((2 ^ 28 : Int)) ≤ (offsetX a).toInt ∧ (offsetX a).toInt ≤ 2 ^ 28)
    (hay : -((2 ^ 28 : Int)) ≤ (offsetY a).toInt ∧ (offsetY a).toInt ≤ 2 ^ 28)
    (hbx : -((2 ^ 28 : Int)) ≤ (offsetX b).toInt ∧ (offsetX b).toInt ≤ 2 ^ 28)
    (hby : -((2 ^ 28 : Int)) ≤ (offsetY b).toInt ∧ (offsetY b).toInt ≤ 2 ^ 28) :
    (manhattanDistanceModel (addPackedOffset a b)).toInt32.toInt ≤
      (manhattanDistanceModel a).toInt32.toInt + (manhattanDistanceModel b).toInt32.toInt := by
  have hxa : offsetX a ≠ Int32.minValue := by intro h; rw [h] at hax; revert hax; decide
  have hya : offsetY a ≠ Int32.minValue := by intro h; rw [h] at hay; revert hay; decide
  have hxb : offsetX b ≠ Int32.minValue := by intro h; rw [h] at hbx; revert hbx; decide
  have hyb : offsetY b ≠ Int32.minValue := by intro h; rw [h] at hby; revert hby; decide
  have hma := manhattanDistanceModel_eq_natAdd_Impl a hxa hya (by omega)
  have hmb := manhattanDistanceModel_eq_natAdd_Impl b hxb hyb (by omega)
  have hx_add : (offsetX (addPackedOffset a b)).toInt = (offsetX a).toInt + (offsetX b).toInt := by
    dsimp [addPackedOffset]; rw [offsetX_pack]
    exact int32_toInt_add_of_bounds (by omega) (by omega)
  have hy_add : (offsetY (addPackedOffset a b)).toInt = (offsetY a).toInt + (offsetY b).toInt := by
    dsimp [addPackedOffset]; rw [offsetY_pack]
    exact int32_toInt_add_of_bounds (by omega) (by omega)
  have hxab_ne : offsetX (addPackedOffset a b) ≠ Int32.minValue := by
    intro h
    have hmin : (Int32.minValue : Int32).toInt = -(2 ^ 31) := by decide
    rw [h, hmin] at hx_add; omega
  have hyab_ne : offsetY (addPackedOffset a b) ≠ Int32.minValue := by
    intro h
    have hmin : (Int32.minValue : Int32).toInt = -(2 ^ 31) := by decide
    rw [h, hmin] at hy_add; omega
  have hmab := manhattanDistanceModel_eq_natAdd_Impl (addPackedOffset a b) hxab_ne hyab_ne
    (by rw [hx_add, hy_add]; omega)
  rw [hma.1, hmb.1, hmab.1, hx_add, hy_add]
  omega

theorem getMooreNeighborsModel_chebyshev_one_Impl (o : UInt64) :
    ∀ n ∈ getMooreNeighborsModel o, chebyshevDistanceModel (subPackedOffset n o) = 1 := by
  intro n hn
  dsimp [getMooreNeighborsModel, mooreNeighborOffsetsModel, addPackedOffset, subPackedOffset] at hn ⊢
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with ⟨⟨dx, dy⟩, hmem, rfl⟩
  simp only [offsetX_pack, offsetY_pack, int32_add_sub_cancel_right]
  rcases hmem with h | h | h | h | h | h | h | h <;> cases h <;> decide

theorem getVonNeumannNeighborsModel_manhattan_one_Impl (o : UInt64) :
    ∀ n ∈ getVonNeumannNeighborsModel o, manhattanDistanceModel (subPackedOffset n o) = 1 := by
  intro n hn
  dsimp [getVonNeumannNeighborsModel, vonNeumannNeighborOffsetsModel, addPackedOffset, subPackedOffset] at hn ⊢
  simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with ⟨⟨dx, dy⟩, hmem, rfl⟩
  simp only [offsetX_pack, offsetY_pack, int32_add_sub_cancel_right]
  rcases hmem with h | h | h | h <;> cases h <;> decide

private theorem nodup_map_of_injective {α β : Type} {f : α → β} {l : List α}
    (hinj : Function.Injective f) (hnd : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (hnd.imp fun hne heq => hne (hinj heq))

theorem getMooreNeighborsModel_length_and_nodup_Impl (o : UInt64) :
    (getMooreNeighborsModel o).length = 8 ∧ (getMooreNeighborsModel o).Nodup := by
  refine ⟨by rfl, ?_⟩
  dsimp [getMooreNeighborsModel, addPackedOffset]
  have hinj : Function.Injective (fun d : Int32 × Int32 =>
      packOffset (offsetX (packOffset d.1 d.2) + offsetX o)
        (offsetY (packOffset d.1 d.2) + offsetY o)) := by
    intro d1 d2 heq
    have hx := congrArg offsetX heq
    have hy := congrArg offsetY heq
    simp only [offsetX_pack, offsetY_pack] at hx hy
    exact Prod.ext (int32_add_right_cancel hx) (int32_add_right_cancel hy)
  apply nodup_map_of_injective hinj
  dsimp [mooreNeighborOffsetsModel]
  simp

theorem getVonNeumannNeighborsModel_length_and_nodup_Impl (o : UInt64) :
    (getVonNeumannNeighborsModel o).length = 4 ∧ (getVonNeumannNeighborsModel o).Nodup := by
  refine ⟨by rfl, ?_⟩
  dsimp [getVonNeumannNeighborsModel, addPackedOffset]
  have hinj : Function.Injective (fun d : Int32 × Int32 =>
      packOffset (offsetX (packOffset d.1 d.2) + offsetX o)
        (offsetY (packOffset d.1 d.2) + offsetY o)) := by
    intro d1 d2 heq
    have hx := congrArg offsetX heq
    have hy := congrArg offsetY heq
    simp only [offsetX_pack, offsetY_pack] at hx hy
    exact Prod.ext (int32_add_right_cancel hx) (int32_add_right_cancel hy)
  apply nodup_map_of_injective hinj
  dsimp [vonNeumannNeighborOffsetsModel]
  simp

theorem getVonNeumannNeighborsModel_subset_moore_Impl (o : UInt64) :
    ∀ n ∈ getVonNeumannNeighborsModel o, n ∈ getMooreNeighborsModel o := by
  intro n hn
  dsimp [getVonNeumannNeighborsModel, getMooreNeighborsModel,
    vonNeumannNeighborOffsetsModel, mooreNeighborOffsetsModel] at hn ⊢
  simp only [List.mem_map] at hn ⊢
  rcases hn with ⟨d, hd, rfl⟩
  refine ⟨d, ?_, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl <;> decide

theorem offsetX_floorModel_Impl (packed : UInt64) :
    offsetX (floorModel packed) =
      float32ToInt32Model (offsetFloatX packed).toFloat.floor.toFloat32 := by
  dsimp [floorModel]
  exact offsetX_pack _ _

theorem offsetY_floorModel_Impl (packed : UInt64) :
    offsetY (floorModel packed) =
      float32ToInt32Model (offsetFloatY packed).toFloat.floor.toFloat32 := by
  dsimp [floorModel]
  exact offsetY_pack _ _

theorem signumFloat32_range_Impl (x : Float32) :
    (signumFloat32 x).isNaN = true ∨
    (signumFloat32 x == 0.0) = true ∨
    signumFloat32 x = (-1.0 : Float32) ∨
    signumFloat32 x = (1.0 : Float32) := by
  dsimp [signumFloat32]
  by_cases h0 : (x.isNaN || x == 0.0) = true
  · simp only [h0, ↓reduceIte]
    rcases Bool.or_eq_true_iff.mp h0 with hnan | hzero
    · exact Or.inl hnan
    · exact Or.inr (Or.inl hzero)
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases hneg : x < 0.0
    · simp [hneg]
    · simp [hneg]

theorem sideOfLineModel_range_Impl (point startPt endPt : UInt64) :
    (sideOfLineModel point startPt endPt).isNaN = true ∨
    (sideOfLineModel point startPt endPt == 0.0) = true ∨
    sideOfLineModel point startPt endPt = (-1.0 : Float32) ∨
    sideOfLineModel point startPt endPt = (1.0 : Float32) :=
  signumFloat32_range_Impl _

end Geometry.KotlinModel

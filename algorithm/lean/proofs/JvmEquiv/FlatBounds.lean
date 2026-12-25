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

namespace Algorithm.JvmVerification

/-! ### Basic arithmetic & `Nat.all` helpers -/

theorem natAll_true_iff {n : Nat} {p : Nat → Bool} :
    natAll n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i h; exact absurd h (Nat.not_lt_zero i)
    · intro _; rfl
  | succ m ih =>
    simp only [natAll, Bool.and_eq_true]
    constructor
    · intro ⟨hrest, hlast⟩ i hi
      by_cases heq : i = m
      · subst heq; exact hlast
      · exact (ih.mp hrest) i (by omega)
    · intro hall
      exact ⟨ih.mpr (fun i hi => hall i (by omega)), hall m (Nat.lt_succ_self m)⟩

private theorem ui32_sub_toNat {a b : UInt32} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt32.toNat_sub_of_le a b (UInt32.le_iff_toNat_le.mpr h)

private theorem ui8_sub_toNat {a b : UInt8} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat :=
  UInt8.toNat_sub_of_le a b (UInt8.le_iff_toNat_le.mpr h)

private theorem ui32_sub1_toNat {a : UInt32} (h : 1 ≤ a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  rw [ui32_sub_toNat (by simpa using h)]; rfl

private theorem ui8_sub1_toNat {a : UInt8} (h : 1 ≤ a.toNat) : (a - 1).toNat = a.toNat - 1 := by
  rw [ui8_sub_toNat (by simpa using h)]; rfl

private theorem ui8_sub2_toNat {a : UInt8} (h : 2 ≤ a.toNat) : (a - 2).toNat = a.toNat - 2 := by
  rw [ui8_sub_toNat (by simpa using h)]; rfl

private theorem ui32_add1_lt_of_lt {a b : UInt32} (h : a < b) : (a + 1).toNat = a.toNat + 1 := by
  have h1 : a.toNat < b.toNat := h
  have h2 := UInt32.toNat_lt b
  rw [UInt32.toNat_add]
  simp only [UInt32.toNat_one]
  omega

private theorem ui32_toNat_mask_add1 {m : UInt32} (h : m.toNat + 1 < 2147483648) :
    (m + 1).toNat = m.toNat + 1 := by
  rw [UInt32.toNat_add]
  simp only [UInt32.toNat_one]
  omega

theorem array_getElem!_set!_ne {α : Type} [Inhabited α] (arr : Array α) (i j : Nat) (v : α)
    (hne : j ≠ i) : (arr.set! i v)[j]! = arr[j]! := by
  simp only [Array.set!, Array.setIfInBounds]
  by_cases hi : i < arr.size
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j < arr.size
    · have hj' : j < (arr.set i v hi).size := by simpa [Array.size_set] using hj
      rw [getElem!_pos (c := arr.set i v hi) (i := j) hj', getElem!_pos (c := arr) (i := j) hj]
      exact Array.getElem_set_ne hi hj hne.symm
    · have hj' : ¬ j < (arr.set i v hi).size := by simpa [Array.size_set] using hj
      rw [getElem!_neg (c := arr.set i v hi) (i := j) hj', getElem!_neg (c := arr) (i := j) hj]
  · simp only [hi, ↓reduceDIte]

theorem array_getElem!_set!_eq {α : Type} [Inhabited α] (arr : Array α) (i : Nat) (v : α)
    (hi : i < arr.size) : (arr.set! i v)[i]! = v := by
  simp only [Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
  have hi' : i < (arr.set i v hi).size := by simpa [Array.size_set] using hi
  rw [getElem!_pos (c := arr.set i v hi) (i := i) hi', Array.getElem_set_self]

/-! ### Index & table-bounds lemmas -/

theorem arenaL4IdxOk_of_table {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (ht : arenaL4TableOk a = true) (hlt : id < a.l4Count) :
    arenaL4IdxOk a id = true := by
  simp only [arenaL4TableOk, arenaL4IdxOk, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hcnt⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩
  have hid : id.toNat < a.l4Count.toNat := hlt
  omega

theorem arenaCellIdxOk_of_table {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (ht : arenaCellTableOk a = true) (hlt : id < a.cellCount) :
    arenaCellIdxOk a id = true := by
  simp only [arenaCellTableOk, arenaCellIdxOk, Bool.and_eq_true, decide_eq_true_eq] at ht ⊢
  rcases ht with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hcnt⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, _⟩, _⟩
  have hid : id.toNat < a.cellCount.toNat := hlt
  omega

theorem arenaL4TableOk_setRemapL4 {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.setRemapL4 idx val) = true := h

theorem arenaL4TableOk_setRemapCell {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.setRemapCell idx val) = true := h

theorem arenaL4TableOk_setCellStepRes {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.setCellStepRes idx val) = true := h

theorem arenaL4TableOk_setL4StepRes {a : Algorithm.FlatHashLifeArena} {idx : UInt32} {val : UInt64}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.setL4StepRes idx val) = true := by
  simp only [Algorithm.FlatHashLifeArena.setL4StepRes, arenaL4TableOk, Array.size_set!] at h ⊢
  exact h

theorem arenaL4TableOk_setOverflow {a : Algorithm.FlatHashLifeArena}
    (h : arenaL4TableOk a = true) : arenaL4TableOk a.setOverflow = true := h

theorem arenaCellTableOk_setRemapL4 {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.setRemapL4 idx val) = true := h

theorem arenaCellTableOk_setRemapCell {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.setRemapCell idx val) = true := h

theorem arenaCellTableOk_setCellStepRes {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.setCellStepRes idx val) = true := by
  simp only [Algorithm.FlatHashLifeArena.setCellStepRes, arenaCellTableOk, Array.size_set!] at h ⊢
  exact h

theorem arenaCellTableOk_setL4StepRes {a : Algorithm.FlatHashLifeArena} {idx : UInt32} {val : UInt64}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.setL4StepRes idx val) = true := h

theorem arenaCellTableOk_setOverflow {a : Algorithm.FlatHashLifeArena}
    (h : arenaCellTableOk a = true) : arenaCellTableOk a.setOverflow = true := h

theorem arenaL4TableOk_internLevel4 {a : Algorithm.FlatHashLifeArena} {nw ne sw se : UInt64}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.internLevel4 nw ne sw se).2 = true := by
  unfold Algorithm.FlatHashLifeArena.internLevel4
  dsimp +zetaHave only
  split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · rename_i hge
          simp only [arenaL4TableOk, Bool.and_eq_true, decide_eq_true_eq, Array.size_set!] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hcnt⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
          have hltN : a.l4Count.toNat < (a.l4Mask + 1).toNat := by
            have : ¬((a.l4Mask + 1).toNat ≤ a.l4Count.toNat) := hge; omega
          have hm : (a.l4Mask + 1).toNat = a.l4Mask.toNat + 1 := ui32_toNat_mask_add1 hcap
          have hc1 : (a.l4Count + 1).toNat = a.l4Count.toNat + 1 := by
            rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, by omega⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩

theorem arenaCellTableOk_internLevel4 {a : Algorithm.FlatHashLifeArena} {nw ne sw se : UInt64}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.internLevel4 nw ne sw se).2 = true := by
  unfold Algorithm.FlatHashLifeArena.internLevel4
  dsimp +zetaHave only
  repeat' (split <;> try exact h)

theorem arenaL4TableOk_internCellNode {a : Algorithm.FlatHashLifeArena}
    {lvl : UInt8} {nw ne sw se : UInt32} (h : arenaL4TableOk a = true) :
    arenaL4TableOk (a.internCellNode lvl nw ne sw se).2 = true := by
  unfold Algorithm.FlatHashLifeArena.internCellNode
  dsimp +zetaHave only
  repeat' (split <;> try exact h)

theorem arenaCellTableOk_internCellNode {a : Algorithm.FlatHashLifeArena}
    {lvl : UInt8} {nw ne sw se : UInt32} (h : arenaCellTableOk a = true) :
    arenaCellTableOk (a.internCellNode lvl nw ne sw se).2 = true := by
  unfold Algorithm.FlatHashLifeArena.internCellNode
  dsimp +zetaHave only
  split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · rename_i hge
          simp only [arenaCellTableOk, Bool.and_eq_true, decide_eq_true_eq, Array.size_set!] at h ⊢
          rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hcnt⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
          have hltN : a.cellCount.toNat < (a.cellMask + 1).toNat := by
            have : ¬((a.cellMask + 1).toNat ≤ a.cellCount.toNat) := hge; omega
          have hm : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := ui32_toNat_mask_add1 hcap
          have hc1 : (a.cellCount + 1).toNat = a.cellCount.toNat + 1 := by
            rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, by omega⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩

theorem internLevel4_remap_eq (a : Algorithm.FlatHashLifeArena) (nw ne sw se : UInt64) :
    (a.internLevel4 nw ne sw se).2.remapL4 = a.remapL4 ∧
    (a.internLevel4 nw ne sw se).2.remapCell = a.remapCell := by
  unfold Algorithm.FlatHashLifeArena.internLevel4
  dsimp +zetaHave only
  repeat' (split <;> try exact ⟨rfl, rfl⟩)

theorem internCellNode_remap_eq (a : Algorithm.FlatHashLifeArena) (lvl : UInt8) (nw ne sw se : UInt32) :
    (a.internCellNode lvl nw ne sw se).2.remapL4 = a.remapL4 ∧
    (a.internCellNode lvl nw ne sw se).2.remapCell = a.remapCell := by
  unfold Algorithm.FlatHashLifeArena.internCellNode
  dsimp +zetaHave only
  repeat' (split <;> try exact ⟨rfl, rfl⟩)

/-! ### Probe postconditions -/

theorem probeLevel4_lt_l4Count (a : Algorithm.FlatHashLifeArena) (head : UInt32)
    (nw ne sw se : UInt64) (fuel : UInt32) :
    let r := Algorithm.probeLevel4 a head nw ne sw se fuel
    r = Algorithm.EMPTY_BUCKET ∨ r < a.l4Count := by
  induction hfn : fuel.toNat generalizing fuel head with
  | zero =>
    have hf0 : fuel = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfn)
    unfold Algorithm.probeLevel4; simp [hf0]
  | succ m ih =>
    have hf0 : fuel ≠ 0 := by intro h; subst h; simp at hfn
    unfold Algorithm.probeLevel4
    simp only [hf0, ↓reduceDIte]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · rename_i hge
        split
        · exact Or.inr (by exact UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.l4Count.toNat ≤ head.toNat) := hge; omega))
        · have hsub : (fuel - 1).toNat = m := by
            rw [ui32_sub1_toNat (by omega)]; omega
          exact ih (a.l4Next[head.toNat]!) (fuel - 1) hsub

theorem probeCellNode_lt_cellCount_and_lvl (a : Algorithm.FlatHashLifeArena) (head : UInt32)
    (lvl : UInt8) (nw ne sw se : UInt32) (fuel : UInt32) :
    let r := Algorithm.probeCellNode a head lvl nw ne sw se fuel
    r = Algorithm.EMPTY_BUCKET ∨ (r < a.cellCount ∧ a.cellLevel[r.toNat]! = lvl) := by
  induction hfn : fuel.toNat generalizing fuel head with
  | zero =>
    have hf0 : fuel = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfn)
    unfold Algorithm.probeCellNode; simp [hf0]
  | succ m ih =>
    have hf0 : fuel ≠ 0 := by intro h; subst h; simp at hfn
    unfold Algorithm.probeCellNode
    simp only [hf0, ↓reduceDIte]
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · rename_i hge
        split
        · rename_i hmatch
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          exact Or.inr ⟨UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ head.toNat) := hge; omega),
            hmatch.1.1.1.1⟩
        · have hsub : (fuel - 1).toNat = m := by
            rw [ui32_sub1_toNat (by omega)]; omega
          exact ih (a.cellNext[head.toNat]!) (fuel - 1) hsub

/-! ### `arenaValidGraph` preservation and structural consequences -/

/-- Structural monotonicity of cell tables across arena mutations (interning never mutates existing slots). -/
structure ArenaCellMono (a b : Algorithm.FlatHashLifeArena) : Prop where
  l4CountLe : a.l4Count.toNat ≤ b.l4Count.toNat
  cellCountLe : a.cellCount.toNat ≤ b.cellCount.toNat
  cellLevelEq : ∀ i : Nat, i < a.cellCount.toNat → b.cellLevel[i]! = a.cellLevel[i]!
  cellNwEq : ∀ i : Nat, i < a.cellCount.toNat → b.cellNw[i]! = a.cellNw[i]!
  cellNeEq : ∀ i : Nat, i < a.cellCount.toNat → b.cellNe[i]! = a.cellNe[i]!
  cellSwEq : ∀ i : Nat, i < a.cellCount.toNat → b.cellSw[i]! = a.cellSw[i]!
  cellSeEq : ∀ i : Nat, i < a.cellCount.toNat → b.cellSe[i]! = a.cellSe[i]!
  overflowMono : a.overflow ≠ 0 → b.overflow ≠ 0

theorem ArenaCellMono.refl (a : Algorithm.FlatHashLifeArena) : ArenaCellMono a a :=
  ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩

theorem ArenaCellMono.trans {a b c : Algorithm.FlatHashLifeArena}
    (hab : ArenaCellMono a b) (hbc : ArenaCellMono b c) : ArenaCellMono a c :=
  ⟨Nat.le_trans hab.l4CountLe hbc.l4CountLe,
   Nat.le_trans hab.cellCountLe hbc.cellCountLe,
   fun i hi => (hbc.cellLevelEq i (Nat.lt_of_lt_of_le hi hab.cellCountLe)).trans (hab.cellLevelEq i hi),
   fun i hi => (hbc.cellNwEq i (Nat.lt_of_lt_of_le hi hab.cellCountLe)).trans (hab.cellNwEq i hi),
   fun i hi => (hbc.cellNeEq i (Nat.lt_of_lt_of_le hi hab.cellCountLe)).trans (hab.cellNeEq i hi),
   fun i hi => (hbc.cellSwEq i (Nat.lt_of_lt_of_le hi hab.cellCountLe)).trans (hab.cellSwEq i hi),
   fun i hi => (hbc.cellSeEq i (Nat.lt_of_lt_of_le hi hab.cellCountLe)).trans (hab.cellSeEq i hi),
   fun h => hbc.overflowMono (hab.overflowMono h)⟩

theorem ArenaCellMono.overflowZero {a b : Algorithm.FlatHashLifeArena}
    (h : ArenaCellMono a b) (hb : b.overflow = 0) : a.overflow = 0 :=
  Classical.byContradiction fun hne => h.overflowMono hne hb

theorem ArenaCellMono.lvlEq {a b : Algorithm.FlatHashLifeArena}
    (h : ArenaCellMono a b) {i : UInt32} (hi : i < a.cellCount) :
    b.cellLevel[i.toNat]! = a.cellLevel[i.toNat]! :=
  h.cellLevelEq i.toNat hi

theorem ArenaCellMono.setRemapL4 {a b : Algorithm.FlatHashLifeArena}
    (h : ArenaCellMono a b) (idx v : UInt32) : ArenaCellMono a (b.setRemapL4 idx v) :=
  ⟨h.l4CountLe, h.cellCountLe, h.cellLevelEq, h.cellNwEq, h.cellNeEq, h.cellSwEq, h.cellSeEq, h.overflowMono⟩

theorem ArenaCellMono.withRemapL4 {a b : Algorithm.FlatHashLifeArena}
    (h : ArenaCellMono a b) (arr : Array UInt32) : ArenaCellMono a { b with remapL4 := arr } :=
  ⟨h.l4CountLe, h.cellCountLe, h.cellLevelEq, h.cellNwEq, h.cellNeEq, h.cellSwEq, h.cellSeEq, h.overflowMono⟩

theorem arenaValidGraph_l4Table {a : Algorithm.FlatHashLifeArena} (h : arenaValidGraph a = true) :
    arenaL4TableOk a = true := by
  simp only [arenaValidGraph, Bool.and_eq_true] at h; exact h.1.1.1.1

theorem arenaValidGraph_cellTable {a : Algorithm.FlatHashLifeArena} (h : arenaValidGraph a = true) :
    arenaCellTableOk a = true := by
  simp only [arenaValidGraph, Bool.and_eq_true] at h; exact h.1.1.1.2

theorem arenaValidGraph_cellCount56 {a : Algorithm.FlatHashLifeArena} (h : arenaValidGraph a = true) :
    56 ≤ a.cellCount.toNat := by
  simp only [arenaValidGraph, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2

theorem arenaValidGraph_emptyLvls {a : Algorithm.FlatHashLifeArena} (h : arenaValidGraph a = true)
    {k : Nat} (hk : k < 56) :
    a.cellLevel[k]! = (k + 5).toUInt8 := by
  simp only [arenaValidGraph, Bool.and_eq_true, natAll_true_iff, beq_iff_eq] at h
  exact h.1.2 k hk

theorem arenaValidGraph_node {a : Algorithm.FlatHashLifeArena} (h : arenaValidGraph a = true)
    {i : Nat} (hi : i < a.cellCount.toNat) : arenaNodeGraphOk a i = true := by
  simp only [arenaValidGraph, Bool.and_eq_true, natAll_true_iff] at h
  exact h.2 i hi

theorem arenaValidGraph_setRemapL4 {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaValidGraph a = true) : arenaValidGraph (a.setRemapL4 idx val) = true := h

theorem arenaValidGraph_setRemapCell {a : Algorithm.FlatHashLifeArena} {idx val : UInt32}
    (h : arenaValidGraph a = true) : arenaValidGraph (a.setRemapCell idx val) = true := h

theorem arenaValidGraph_setOverflow {a : Algorithm.FlatHashLifeArena}
    (h : arenaValidGraph a = true) : arenaValidGraph a.setOverflow = true := h

theorem arenaValidGraph_setL4StepRes {a : Algorithm.FlatHashLifeArena} {idx : UInt32} {val : UInt64}
    (h : arenaValidGraph a = true) : arenaValidGraph (a.setL4StepRes idx val) = true := by
  simp only [arenaValidGraph, Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨arenaL4TableOk_setL4StepRes h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

theorem arenaNodeGraphOk_of_mono_l4 {a b : Algorithm.FlatHashLifeArena} {i : Nat}
    (hl4 : a.l4Count.toNat ≤ b.l4Count.toNat)
    (hcell : b.cellCount = a.cellCount)
    (hlvl : b.cellLevel = a.cellLevel)
    (hnw : b.cellNw = a.cellNw) (hne : b.cellNe = a.cellNe)
    (hsw : b.cellSw = a.cellSw) (hse : b.cellSe = a.cellSe)
    (hsr : b.cellStepRes = a.cellStepRes)
    (h : arenaNodeGraphOk a i = true) : arenaNodeGraphOk b i = true := by
  unfold arenaNodeGraphOk at h ⊢
  rw [hlvl, hnw, hne, hsw, hse, hsr, hcell]
  dsimp only at h ⊢
  split at h
  · rename_i h5
    simp only [h5, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      UInt32.lt_iff_toNat_lt] at h ⊢
    rcases h with ⟨hge5, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5'⟩⟩
    exact ⟨hge5, ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩,
      h5'.imp id (fun hlt => by omega)⟩⟩
  · rename_i h5
    simp only [h5] at h ⊢
    exact h

theorem internLevel4_spec {a : Algorithm.FlatHashLifeArena} {nw ne sw se : UInt64}
    (hv : arenaValidGraph a = true) :
    let (resId, a') := a.internLevel4 nw ne sw se
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    (a'.overflow = 0 → resId < a'.l4Count) := by
  have hl4t := arenaValidGraph_l4Table hv
  have hv' := hv
  simp only [arenaValidGraph, Bool.and_eq_true] at hv'
  unfold Algorithm.FlatHashLifeArena.internLevel4
  dsimp +zetaHave only
  split
  · rename_i hov
    dsimp only
    refine ⟨hv, ArenaCellMono.refl a, fun h0 => ?_⟩
    simp [h0] at hov
  · split
    · rename_i hzero
      dsimp only
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hzero
      exact ⟨hv, ArenaCellMono.refl a, fun _ => hzero.2⟩
    · split
      · rename_i hfound
        dsimp only
        have hp := probeLevel4_lt_l4Count a (a.l4Buckets[(Algorithm.level4Hash nw ne sw se &&& a.l4Mask).toNat]!)
          nw ne sw se (a.l4Count + 1)
        have hne : Algorithm.probeLevel4 a (a.l4Buckets[(Algorithm.level4Hash nw ne sw se &&& a.l4Mask).toNat]!)
            nw ne sw se (a.l4Count + 1) ≠ Algorithm.EMPTY_BUCKET := by
          simpa [bne_iff_ne] using hfound
        exact ⟨hv, ArenaCellMono.refl a, fun _ => hp.resolve_left hne⟩
      · split
        · dsimp only
          refine ⟨hv, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by dsimp only; decide⟩, fun h0 => ?_⟩
          simp at h0
        · rename_i hge
          dsimp only
          have hl4t' := hl4t
          simp only [arenaL4TableOk, Bool.and_eq_true, decide_eq_true_eq] at hl4t'
          have hcap := hl4t'.1.1.1.1.1.1.1.1.1
          have hltN : a.l4Count.toNat < (a.l4Mask + 1).toNat := by
            have : ¬((a.l4Mask + 1).toNat ≤ a.l4Count.toNat) := hge; omega
          have hm : (a.l4Mask + 1).toNat = a.l4Mask.toNat + 1 := ui32_toNat_mask_add1 hcap
          have hc1 : (a.l4Count + 1).toNat = a.l4Count.toNat + 1 := by
            rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
          refine ⟨?_, ⟨by dsimp only; omega, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩, ?_⟩
          · simp only [arenaValidGraph, Bool.and_eq_true]
            refine ⟨⟨⟨⟨?_, hv'.1.1.1.2⟩, hv'.1.1.2⟩, hv'.1.2⟩, natAll_true_iff.mpr fun i hi => ?_⟩
            · simp only [arenaL4TableOk, Bool.and_eq_true, decide_eq_true_eq, Array.size_set!] at hl4t ⊢
              rcases hl4t with ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, by omega⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
            · exact arenaNodeGraphOk_of_mono_l4 (a := a) (by dsimp only; omega) rfl rfl rfl rfl rfl rfl rfl
                (arenaValidGraph_node hv hi)
          · intro _
            exact UInt32.lt_iff_toNat_lt.mpr (by omega)

/-- Children `(nw, ne, sw, se)` are valid for a new CellNode of level `lvl` in `a`. -/
def ValidNewChildren (a : Algorithm.FlatHashLifeArena) (lvl : UInt8) (nw ne sw se : UInt32) : Prop :=
  5 ≤ lvl ∧
  if lvl = 5 then
    nw < a.l4Count ∧ ne < a.l4Count ∧ sw < a.l4Count ∧ se < a.l4Count
  else
    nw < a.cellCount ∧ ne < a.cellCount ∧ sw < a.cellCount ∧ se < a.cellCount ∧
    a.cellLevel[nw.toNat]! = lvl - 1 ∧ a.cellLevel[ne.toNat]! = lvl - 1 ∧
    a.cellLevel[sw.toNat]! = lvl - 1 ∧ a.cellLevel[se.toNat]! = lvl - 1

theorem internCellNode_spec {a : Algorithm.FlatHashLifeArena} {lvl : UInt8} {nw ne sw se : UInt32}
    (hv : arenaValidGraph a = true) (hkids : ValidNewChildren a lvl nw ne sw se) :
    let (resId, a') := a.internCellNode lvl nw ne sw se
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    (a'.overflow = 0 → resId < a'.cellCount ∧ a'.cellLevel[resId.toNat]! = lvl) := by
  have hct := arenaValidGraph_cellTable hv
  have hv' := hv
  simp only [arenaValidGraph, Bool.and_eq_true] at hv'
  unfold Algorithm.FlatHashLifeArena.internCellNode
  dsimp +zetaHave only
  split
  · rename_i hov
    dsimp only
    refine ⟨hv, ArenaCellMono.refl a, fun h0 => ?_⟩
    simp [h0] at hov
  · split
    · rename_i hempty
      dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hempty
      rcases hempty with ⟨⟨⟨⟨⟨⟨hl5, hl60⟩, h56⟩, _⟩, _⟩, _⟩, _⟩
      refine ⟨hv, ArenaCellMono.refl a, fun _ => ?_⟩
      have hl5n : 5 ≤ lvl.toNat := hl5
      have hl60n : lvl.toNat ≤ 60 := hl60
      have h56n : 56 ≤ a.cellCount.toNat := h56
      have hlt56 : (lvl.toUInt32 - 5).toNat < 56 := by
        have : lvl.toUInt32.toNat = lvl.toNat := rfl
        rw [ui32_sub_toNat (by change 5 ≤ lvl.toUInt32.toNat; omega)]
        change lvl.toUInt32.toNat - 5 < 56; omega
      have heq : Algorithm.emptyNodeForLevel lvl.toUInt32 = lvl.toUInt32 - 5 := by
        unfold Algorithm.emptyNodeForLevel
        have hnot : ¬ (lvl.toUInt32 ≤ 4) := by
          intro hle; have : lvl.toUInt32.toNat ≤ 4 := hle
          have : lvl.toUInt32.toNat = lvl.toNat := rfl; omega
        simp [hnot]
      rw [heq]
      refine ⟨UInt32.lt_iff_toNat_lt.mpr (by omega), ?_⟩
      have hel := arenaValidGraph_emptyLvls hv hlt56
      rw [hel]
      have hkn : (lvl.toUInt32 - 5).toNat + 5 = lvl.toNat := by
        have : lvl.toUInt32.toNat = lvl.toNat := rfl
        rw [ui32_sub_toNat (by change 5 ≤ lvl.toUInt32.toNat; omega)]
        change lvl.toUInt32.toNat - 5 + 5 = lvl.toNat; omega
      rw [hkn]
      exact UInt8.ofNat_toNat
    · split
      · rename_i hfound
        dsimp only
        have hp := probeCellNode_lt_cellCount_and_lvl a
          (a.cellBuckets[(Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat]!)
          lvl nw ne sw se (a.cellCount + 1)
        have hne : Algorithm.probeCellNode a
            (a.cellBuckets[(Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat]!)
            lvl nw ne sw se (a.cellCount + 1) ≠ Algorithm.EMPTY_BUCKET := by
          simpa [bne_iff_ne] using hfound
        exact ⟨hv, ArenaCellMono.refl a, fun _ => hp.resolve_left hne⟩
      · split
        · dsimp only
          refine ⟨hv, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl,
            fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => by dsimp only; decide⟩, fun h0 => ?_⟩
          simp at h0
        · rename_i hge
          dsimp only
          have hct' := hct
          simp only [arenaCellTableOk, Bool.and_eq_true, decide_eq_true_eq] at hct'
          rcases hct' with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, hcnt⟩, hnwS⟩, hneS⟩, hswS⟩, hseS⟩, hlvlS⟩, hpopS⟩, hsrS⟩, hbkS⟩, hnxS⟩
          have hltN : a.cellCount.toNat < (a.cellMask + 1).toNat := by
            have : ¬((a.cellMask + 1).toNat ≤ a.cellCount.toNat) := hge; omega
          have hm : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := ui32_toNat_mask_add1 hcap
          have hc1 : (a.cellCount + 1).toNat = a.cellCount.toNat + 1 := by
            rw [UInt32.toNat_add]; simp only [UInt32.toNat_one]; omega
          have hidx_lvl : a.cellCount.toNat < a.cellLevel.size := by omega
          have hidx_nw : a.cellCount.toNat < a.cellNw.size := by omega
          have hidx_ne : a.cellCount.toNat < a.cellNe.size := by omega
          have hidx_sw : a.cellCount.toNat < a.cellSw.size := by omega
          have hidx_se : a.cellCount.toNat < a.cellSe.size := by omega
          have hidx_sr : a.cellCount.toNat < a.cellStepRes.size := by omega
          have hmono : ArenaCellMono a
              { a with
                cellNw := a.cellNw.set! a.cellCount.toNat nw,
                cellNe := a.cellNe.set! a.cellCount.toNat ne,
                cellSw := a.cellSw.set! a.cellCount.toNat sw,
                cellSe := a.cellSe.set! a.cellCount.toNat se,
                cellLevel := a.cellLevel.set! a.cellCount.toNat lvl,
                cellPop := a.cellPop.set! a.cellCount.toNat (Algorithm.computePopulation a lvl nw ne sw se),
                cellStepRes := a.cellStepRes.set! a.cellCount.toNat Algorithm.UNCOMPUTED,
                cellNext := a.cellNext.set! a.cellCount.toNat
                  (a.cellBuckets[(Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat]!),
                cellBuckets := a.cellBuckets.set!
                  (Algorithm.cellNodeHash lvl.toUInt32 nw ne sw se &&& a.cellMask).toNat a.cellCount,
                cellCount := a.cellCount + 1 } :=
            ⟨Nat.le_refl _, by dsimp only; omega,
             fun i hi => array_getElem!_set!_ne _ _ _ _ (by omega),
             fun i hi => array_getElem!_set!_ne _ _ _ _ (by omega),
             fun i hi => array_getElem!_set!_ne _ _ _ _ (by omega),
             fun i hi => array_getElem!_set!_ne _ _ _ _ (by omega),
             fun i hi => array_getElem!_set!_ne _ _ _ _ (by omega),
             id⟩
          refine ⟨?_, hmono, ?_⟩
          · simp only [arenaValidGraph, Bool.and_eq_true, natAll_true_iff]
            have h56old := arenaValidGraph_cellCount56 hv
            refine ⟨⟨⟨⟨hv'.1.1.1.1, ?_⟩, by simp only [decide_eq_true_eq]; omega⟩, ?_⟩, fun i hi => ?_⟩
            · simp only [arenaCellTableOk, Bool.and_eq_true, decide_eq_true_eq, Array.size_set!]
              exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcap, by omega⟩, hnwS⟩, hneS⟩, hswS⟩, hseS⟩, hlvlS⟩, hpopS⟩, hsrS⟩, hbkS⟩, hnxS⟩
            · simp only [beq_iff_eq]
              intro k hk
              rw [array_getElem!_set!_ne _ _ _ _ (by omega)]
              exact arenaValidGraph_emptyLvls hv hk
            · by_cases hi_old : i < a.cellCount.toNat
              · have hold := arenaValidGraph_node hv hi_old
                unfold arenaNodeGraphOk at hold ⊢
                rw [array_getElem!_set!_ne _ _ _ _ (by omega),
                    array_getElem!_set!_ne _ _ _ _ (by omega),
                    array_getElem!_set!_ne _ _ _ _ (by omega),
                    array_getElem!_set!_ne _ _ _ _ (by omega),
                    array_getElem!_set!_ne _ _ _ _ (by omega),
                    array_getElem!_set!_ne _ _ _ _ (by omega)]
                dsimp only at hold ⊢
                by_cases h5 : a.cellLevel[i]! = 5
                · simp only [h5, beq_self_eq_true, ↓reduceIte] at hold ⊢; exact hold
                · have h5b : (a.cellLevel[i]! == 5) = false := beq_false_of_ne h5
                  simp only [h5b, Bool.false_eq_true, ↓reduceIte] at hold ⊢
                  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
                    beq_iff_eq, UInt32.lt_iff_toNat_lt] at hold ⊢
                  rcases hold with ⟨hge5, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hsr⟩⟩
                  refine ⟨hge5, ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact hl1
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact hl2
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact hl3
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact hl4
                  · rcases hsr with hunc | ⟨hsr_lt, hsr_lvl⟩
                    · exact Or.inl hunc
                    · right; refine ⟨by omega, ?_⟩
                      rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact hsr_lvl
              · have hieq : i = a.cellCount.toNat := by omega
                subst hieq
                unfold arenaNodeGraphOk
                rw [array_getElem!_set!_eq _ _ _ hidx_lvl,
                    array_getElem!_set!_eq _ _ _ hidx_nw,
                    array_getElem!_set!_eq _ _ _ hidx_ne,
                    array_getElem!_set!_eq _ _ _ hidx_sw,
                    array_getElem!_set!_eq _ _ _ hidx_se,
                    array_getElem!_set!_eq _ _ _ hidx_sr]
                rcases hkids with ⟨hge5, hkids'⟩
                dsimp only
                by_cases h5 : lvl = 5
                · simp only [h5, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, true_or, and_true] at hkids' ⊢
                  exact ⟨Nat.le_refl _, ⟨⟨⟨hkids'.1, hkids'.2.1⟩, hkids'.2.2.1⟩, hkids'.2.2.2⟩⟩
                · have h5b : (lvl == 5) = false := beq_false_of_ne h5
                  simp only [h5, ↓reduceIte] at hkids'
                  simp only [h5b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                    decide_eq_true_eq, beq_iff_eq, true_or, and_true, UInt32.lt_iff_toNat_lt]
                  rcases hkids' with ⟨k1, k2, k3, k4, kl1, kl2, kl3, kl4⟩
                  have k1n : nw.toNat < a.cellCount.toNat := k1
                  have k2n : ne.toNat < a.cellCount.toNat := k2
                  have k3n : sw.toNat < a.cellCount.toNat := k3
                  have k4n : se.toNat < a.cellCount.toNat := k4
                  refine ⟨hge5, ⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact kl1
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact kl2
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact kl3
                  · rw [array_getElem!_set!_ne _ _ _ _ (by omega)]; exact kl4
          · intro _
            refine ⟨UInt32.lt_iff_toNat_lt.mpr (by omega), ?_⟩
            exact array_getElem!_set!_eq _ _ _ hidx_lvl

theorem arenaValidGraph_setCellStepRes {a : Algorithm.FlatHashLifeArena} {nodeId resId : UInt32}
    (hv : arenaValidGraph a = true)
    (hvalid : nodeId < a.cellCount →
      if a.cellLevel[nodeId.toNat]! = 5 then
        resId = Algorithm.UNCOMPUTED ∨ resId < a.l4Count
      else
        resId = Algorithm.UNCOMPUTED ∨ (resId < a.cellCount ∧ a.cellLevel[resId.toNat]! = a.cellLevel[nodeId.toNat]! - 1)) :
    arenaValidGraph (a.setCellStepRes nodeId resId) = true := by
  have hct := arenaValidGraph_cellTable hv
  have hv' := hv
  simp only [arenaValidGraph, Bool.and_eq_true, natAll_true_iff] at hv' ⊢
  refine ⟨⟨⟨⟨hv'.1.1.1.1, arenaCellTableOk_setCellStepRes hct⟩, hv'.1.1.2⟩, hv'.1.2⟩, fun i hi => ?_⟩
  change i < a.cellCount.toNat at hi
  by_cases hieq : i = nodeId.toNat
  · subst hieq
    have hlt : nodeId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr hi
    have hsr_lt : nodeId.toNat < a.cellStepRes.size := by
      simp only [arenaCellTableOk, Bool.and_eq_true, decide_eq_true_eq] at hct
      omega
    have hold := arenaValidGraph_node hv hi
    have hval := hvalid hlt
    unfold arenaNodeGraphOk at hold ⊢
    dsimp only [Algorithm.FlatHashLifeArena.setCellStepRes] at hold ⊢
    rw [array_getElem!_set!_eq _ _ _ hsr_lt]
    by_cases h5 : a.cellLevel[nodeId.toNat]! = 5
    · simp only [h5, beq_self_eq_true, ↓reduceIte] at hold hval ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hold ⊢
      exact ⟨hold.1, ⟨hold.2.1, hval.imp id decide_eq_true⟩⟩
    · have h5b : (a.cellLevel[nodeId.toNat]! == 5) = false := beq_false_of_ne h5
      simp only [h5, ↓reduceIte] at hval
      simp only [h5b, Bool.false_eq_true, ↓reduceIte] at hold ⊢
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hold ⊢
      exact ⟨hold.1, ⟨hold.2.1, hval.imp id (fun h => ⟨decide_eq_true h.1, h.2⟩)⟩⟩
  · have hold := arenaValidGraph_node hv hi
    unfold arenaNodeGraphOk at hold ⊢
    dsimp only [Algorithm.FlatHashLifeArena.setCellStepRes]
    rw [array_getElem!_set!_ne _ _ _ _ hieq]
    exact hold

/-! ### Structural implications from `arenaValidGraph` -/

theorem arenaValidGraph_node_kids {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) (hlt : id < a.cellCount) :
    5 ≤ a.cellLevel[id.toNat]! ∧
    (a.cellLevel[id.toNat]! = 5 →
      a.cellNw[id.toNat]! < a.l4Count ∧ a.cellNe[id.toNat]! < a.l4Count ∧
      a.cellSw[id.toNat]! < a.l4Count ∧ a.cellSe[id.toNat]! < a.l4Count ∧
      (a.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED ∨ a.cellStepRes[id.toNat]! < a.l4Count)) ∧
    (a.cellLevel[id.toNat]! ≠ 5 →
      a.cellNw[id.toNat]! < a.cellCount ∧ a.cellNe[id.toNat]! < a.cellCount ∧
      a.cellSw[id.toNat]! < a.cellCount ∧ a.cellSe[id.toNat]! < a.cellCount ∧
      a.cellLevel[a.cellNw[id.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 1 ∧
      a.cellLevel[a.cellNe[id.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 1 ∧
      a.cellLevel[a.cellSw[id.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 1 ∧
      a.cellLevel[a.cellSe[id.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 1 ∧
      (a.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED ∨
        (a.cellStepRes[id.toNat]! < a.cellCount ∧
         a.cellLevel[a.cellStepRes[id.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 1))) := by
  have hn := arenaValidGraph_node hv (UInt32.lt_iff_toNat_lt.mp hlt)
  unfold arenaNodeGraphOk at hn
  dsimp only at hn
  by_cases h5 : a.cellLevel[id.toNat]! = 5
  · simp only [h5, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hn
    refine ⟨by rw [h5]; exact hn.1, fun _ => ⟨hn.2.1.1.1.1, hn.2.1.1.1.2, hn.2.1.1.2, hn.2.1.2, hn.2.2⟩,
      fun hne => absurd h5 hne⟩
  · have h5b : (a.cellLevel[id.toNat]! == 5) = false := beq_false_of_ne h5
    simp only [h5b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hn
    rcases hn with ⟨hge5, ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, l1⟩, l2⟩, l3⟩, l4⟩, sr⟩⟩
    exact ⟨hge5, fun heq => absurd heq h5, fun _ => ⟨k1, k2, k3, k4, l1, l2, l3, l4, sr⟩⟩

theorem arenaValidGraph_centeredSubnodeOk {a : Algorithm.FlatHashLifeArena} (nodeId : UInt32)
    (hv : arenaValidGraph a = true) : arenaCenteredSubnodeOk a nodeId = true := by
  unfold arenaCenteredSubnodeOk arenaCellChildrenOk
  by_cases hlt : nodeId < a.cellCount
  · simp only [hlt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true]
    have hidx := arenaCellIdxOk_of_table (arenaValidGraph_cellTable hv) hlt
    have ⟨_, h5, hne5⟩ := arenaValidGraph_node_kids hv hlt
    refine ⟨hidx, ?_⟩
    by_cases hl : a.cellLevel[nodeId.toNat]! = 5
    · simp only [hl, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨k1, k2, k3, k4, _⟩ := h5 hl
      have ht := arenaValidGraph_l4Table hv
      exact ⟨⟨⟨arenaL4IdxOk_of_table ht k1, arenaL4IdxOk_of_table ht k2⟩,
        arenaL4IdxOk_of_table ht k3⟩, arenaL4IdxOk_of_table ht k4⟩
    · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨k1, k2, k3, k4, _⟩ := hne5 hl
      have ht := arenaValidGraph_cellTable hv
      exact ⟨⟨⟨arenaCellIdxOk_of_table ht k1, arenaCellIdxOk_of_table ht k2⟩,
        arenaCellIdxOk_of_table ht k3⟩, arenaCellIdxOk_of_table ht k4⟩
  · simp [hlt]

theorem arenaValidGraph_centeredHorizOk {a : Algorithm.FlatHashLifeArena} {wId eId : UInt32}
    (hv : arenaValidGraph a = true)
    (heq : wId < a.cellCount → eId < a.cellCount → a.cellLevel[wId.toNat]! = a.cellLevel[eId.toNat]!) :
    arenaCenteredHorizOk a wId eId = true := by
  unfold arenaCenteredHorizOk
  by_cases hlt : wId < a.cellCount ∧ eId < a.cellCount
  · rcases hlt with ⟨hw, he⟩
    simp only [hw, he, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true]
    have hct := arenaValidGraph_cellTable hv
    have hl4 := arenaValidGraph_l4Table hv
    have ⟨_, hw5, hwne5⟩ := arenaValidGraph_node_kids hv hw
    have ⟨_, he5, hene5⟩ := arenaValidGraph_node_kids hv he
    have hle := heq hw he
    refine ⟨⟨arenaCellIdxOk_of_table hct hw, arenaCellIdxOk_of_table hct he⟩, ?_⟩
    by_cases hl : a.cellLevel[wId.toNat]! = 5
    · simp only [hl, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨_, k2, _, k4, _⟩ := hw5 hl
      obtain ⟨e1, _, e3, _, _⟩ := he5 (hle.symm.trans hl)
      exact ⟨⟨⟨arenaL4IdxOk_of_table hl4 k2, arenaL4IdxOk_of_table hl4 e1⟩,
        arenaL4IdxOk_of_table hl4 k4⟩, arenaL4IdxOk_of_table hl4 e3⟩
    · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨_, k2, _, k4, _⟩ := hwne5 hl
      obtain ⟨e1, _, e3, _, _⟩ := hene5 (by rw [← hle]; exact hl)
      exact ⟨⟨⟨arenaCellIdxOk_of_table hct k2, arenaCellIdxOk_of_table hct e1⟩,
        arenaCellIdxOk_of_table hct k4⟩, arenaCellIdxOk_of_table hct e3⟩
  · have hbf : (decide (wId < a.cellCount) && decide (eId < a.cellCount)) = false := by
      cases h1 : decide (wId < a.cellCount) <;> cases h2 : decide (eId < a.cellCount)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hlt
    simp [hbf]

theorem arenaValidGraph_centeredVertOk {a : Algorithm.FlatHashLifeArena} {nId sId : UInt32}
    (hv : arenaValidGraph a = true)
    (heq : nId < a.cellCount → sId < a.cellCount → a.cellLevel[nId.toNat]! = a.cellLevel[sId.toNat]!) :
    arenaCenteredVertOk a nId sId = true := by
  unfold arenaCenteredVertOk
  by_cases hlt : nId < a.cellCount ∧ sId < a.cellCount
  · rcases hlt with ⟨hn, hs⟩
    simp only [hn, hs, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true]
    have hct := arenaValidGraph_cellTable hv
    have hl4 := arenaValidGraph_l4Table hv
    have ⟨_, hn5, hnne5⟩ := arenaValidGraph_node_kids hv hn
    have ⟨_, hs5, hsne5⟩ := arenaValidGraph_node_kids hv hs
    have hle := heq hn hs
    refine ⟨⟨arenaCellIdxOk_of_table hct hn, arenaCellIdxOk_of_table hct hs⟩, ?_⟩
    by_cases hl : a.cellLevel[nId.toNat]! = 5
    · simp only [hl, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨_, _, k3, k4, _⟩ := hn5 hl
      obtain ⟨s1, s2, _, _, _⟩ := hs5 (hle.symm.trans hl)
      exact ⟨⟨⟨arenaL4IdxOk_of_table hl4 k3, arenaL4IdxOk_of_table hl4 k4⟩,
        arenaL4IdxOk_of_table hl4 s1⟩, arenaL4IdxOk_of_table hl4 s2⟩
    · simp only [beq_false_of_ne hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      obtain ⟨_, _, k3, k4, _⟩ := hnne5 hl
      obtain ⟨s1, s2, _, _, _⟩ := hsne5 (by rw [← hle]; exact hl)
      exact ⟨⟨⟨arenaCellIdxOk_of_table hct k3, arenaCellIdxOk_of_table hct k4⟩,
        arenaCellIdxOk_of_table hct s1⟩, arenaCellIdxOk_of_table hct s2⟩
  · have hbf : (decide (nId < a.cellCount) && decide (sId < a.cellCount)) = false := by
      cases h1 : decide (nId < a.cellCount) <;> cases h2 : decide (sId < a.cellCount)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hlt
    simp [hbf]

theorem arenaValidGraph_centeredSubSubnodeOk {a : Algorithm.FlatHashLifeArena} {nodeId : UInt32}
    (hv : arenaValidGraph a = true)
    (hlvl : nodeId < a.cellCount → a.cellLevel[nodeId.toNat]! ≠ 5) :
    arenaCenteredSubSubnodeOk a nodeId = true := by
  unfold arenaCenteredSubSubnodeOk
  by_cases hlt : nodeId < a.cellCount
  · dsimp only
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true]
    have hct := arenaValidGraph_cellTable hv
    have hl4 := arenaValidGraph_l4Table hv
    have hne5 := hlvl hlt
    have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
    obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
    have ⟨_, g1_5, g1_ne⟩ := arenaValidGraph_node_kids hv k1
    have ⟨_, g2_5, g2_ne⟩ := arenaValidGraph_node_kids hv k2
    have ⟨_, g3_5, g3_ne⟩ := arenaValidGraph_node_kids hv k3
    have ⟨_, g4_5, g4_ne⟩ := arenaValidGraph_node_kids hv k4
    refine ⟨arenaCellIdxOk_of_table hct hlt,
      ⟨⟨⟨⟨arenaCellIdxOk_of_table hct k1, arenaCellIdxOk_of_table hct k2⟩,
          arenaCellIdxOk_of_table hct k3⟩, arenaCellIdxOk_of_table hct k4⟩, ?_⟩⟩
    by_cases h6 : a.cellLevel[nodeId.toNat]! = 6
    · simp only [h6, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true]
      have l1' : a.cellLevel[a.cellNw[nodeId.toNat]!.toNat]! = 5 := by rw [l1, h6]; rfl
      have l2' : a.cellLevel[a.cellNe[nodeId.toNat]!.toNat]! = 5 := by rw [l2, h6]; rfl
      have l3' : a.cellLevel[a.cellSw[nodeId.toNat]!.toNat]! = 5 := by rw [l3, h6]; rfl
      have l4' : a.cellLevel[a.cellSe[nodeId.toNat]!.toNat]! = 5 := by rw [l4, h6]; rfl
      exact ⟨⟨⟨arenaL4IdxOk_of_table hl4 (g1_5 l1').2.2.2.1,
               arenaL4IdxOk_of_table hl4 (g2_5 l2').2.2.1⟩,
               arenaL4IdxOk_of_table hl4 (g3_5 l3').2.1⟩,
               arenaL4IdxOk_of_table hl4 (g4_5 l4').1⟩
    · simp only [beq_false_of_ne h6, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      have hne5_sub : a.cellLevel[nodeId.toNat]! - 1 ≠ 5 := by
        intro hsub; apply h6
        have hge5n : 5 ≤ a.cellLevel[nodeId.toNat]!.toNat := hge5
        have hsubn : (a.cellLevel[nodeId.toNat]! - 1).toNat = 5 := congrArg UInt8.toNat hsub
        rw [ui8_sub_toNat (by change 1 ≤ a.cellLevel[nodeId.toNat]!.toNat; omega)] at hsubn
        simp only [UInt8.toNat_one] at hsubn
        exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change a.cellLevel[nodeId.toNat]!.toNat = 6; omega))
      exact ⟨⟨⟨arenaCellIdxOk_of_table hct (g1_ne (by rw [l1]; exact hne5_sub)).2.2.2.1,
               arenaCellIdxOk_of_table hct (g2_ne (by rw [l2]; exact hne5_sub)).2.2.1⟩,
               arenaCellIdxOk_of_table hct (g3_ne (by rw [l3]; exact hne5_sub)).2.1⟩,
               arenaCellIdxOk_of_table hct (g4_ne (by rw [l4]; exact hne5_sub)).1⟩
  · simp [hlt]

/-! ### Preservation & postconditions for `centered*`, `quadrant*`, `stepLevel4/5`, `expandFrame*`, `combineQuadrants`, `stepCellSerialLoop` -/

theorem centeredSubnode_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) :
    let (r, a') := a.centeredSubnode id
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a'.overflow = 0 →
      if a.cellLevel[id.toNat]! = 5 then r < a'.l4Count
      else r < a'.cellCount ∧ a'.cellLevel[r.toNat]! = a.cellLevel[id.toNat]! - 1) := by
  unfold Algorithm.FlatHashLifeArena.centeredSubnode
  dsimp +zetaHave only
  split
  · rename_i hge
    dsimp only
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge
    have : id.toNat < a.cellCount.toNat := hlt
    omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    have ⟨hge5, h5, hne5⟩ := arenaValidGraph_node_kids hv hlt
    split
    · rename_i hl5
      have hl5e : a.cellLevel[id.toNat]! = 5 := beq_iff_eq.mp hl5
      have ⟨hv', hmono, hres⟩ := internLevel4_spec (nw := a.l4Se[a.cellNw[id.toNat]!.toNat]!)
        (ne := a.l4Sw[a.cellNe[id.toNat]!.toNat]!) (sw := a.l4Ne[a.cellSw[id.toNat]!.toNat]!)
        (se := a.l4Nw[a.cellSe[id.toNat]!.toNat]!) hv
      have ⟨hr1, hr2⟩ := internLevel4_remap_eq a (a.l4Se[a.cellNw[id.toNat]!.toNat]!)
        (a.l4Sw[a.cellNe[id.toNat]!.toNat]!) (a.l4Ne[a.cellSw[id.toNat]!.toNat]!)
        (a.l4Nw[a.cellSe[id.toNat]!.toNat]!)
      refine ⟨hv', hmono, hr1, hr2, fun _ hov => ?_⟩
      simp only [hl5e, ↓reduceIte]
      exact hres hov
    · rename_i hl5
      have hlne5 : a.cellLevel[id.toNat]! ≠ 5 := by intro h; exact hl5 (beq_iff_eq.mpr h)
      obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hne5 hlne5
      have hge6 : 6 ≤ a.cellLevel[id.toNat]!.toNat := by
        have h1 : 5 ≤ a.cellLevel[id.toNat]!.toNat := hge5
        have h2 : a.cellLevel[id.toNat]!.toNat ≠ 5 := fun he => hlne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq he))
        omega
      have hsub_ge5 : 5 ≤ a.cellLevel[id.toNat]! - 1 := by
        exact UInt8.le_iff_toNat_le.mpr (by
          rw [ui8_sub1_toNat (by omega)]; change 5 ≤ _; omega)
      have hkids : ValidNewChildren a (a.cellLevel[id.toNat]! - 1)
          a.cellSe[a.cellNw[id.toNat]!.toNat]! a.cellSw[a.cellNe[id.toNat]!.toNat]!
          a.cellNe[a.cellSw[id.toNat]!.toNat]! a.cellNw[a.cellSe[id.toNat]!.toNat]! := by
        refine ⟨hsub_ge5, ?_⟩
        have ⟨_, g1_5, g1_ne⟩ := arenaValidGraph_node_kids hv k1
        have ⟨_, g2_5, g2_ne⟩ := arenaValidGraph_node_kids hv k2
        have ⟨_, g3_5, g3_ne⟩ := arenaValidGraph_node_kids hv k3
        have ⟨_, g4_5, g4_ne⟩ := arenaValidGraph_node_kids hv k4
        by_cases hs5 : a.cellLevel[id.toNat]! - 1 = 5
        · simp only [hs5, ↓reduceIte]
          exact ⟨(g1_5 (l1.trans hs5)).2.2.2.1, (g2_5 (l2.trans hs5)).2.2.1,
            (g3_5 (l3.trans hs5)).2.1, (g4_5 (l4.trans hs5)).1⟩
        · simp only [hs5, ↓reduceIte]
          have h1 := g1_ne (by rw [l1]; exact hs5)
          have h2 := g2_ne (by rw [l2]; exact hs5)
          have h3 := g3_ne (by rw [l3]; exact hs5)
          have h4 := g4_ne (by rw [l4]; exact hs5)
          exact ⟨h1.2.2.2.1, h2.2.2.1, h3.2.1, h4.1,
            by rw [h1.2.2.2.2.2.2.2.1, l1], by rw [h2.2.2.2.2.2.2.1, l2],
            by rw [h3.2.2.2.2.2.1, l3], by rw [h4.2.2.2.2.1, l4]⟩
      have ⟨hv', hmono, hres⟩ := internCellNode_spec hv hkids
      have ⟨hr1, hr2⟩ := internCellNode_remap_eq a (a.cellLevel[id.toNat]! - 1)
        a.cellSe[a.cellNw[id.toNat]!.toNat]! a.cellSw[a.cellNe[id.toNat]!.toNat]!
        a.cellNe[a.cellSw[id.toNat]!.toNat]! a.cellNw[a.cellSe[id.toNat]!.toNat]!
      refine ⟨hv', hmono, hr1, hr2, fun _ hov => ?_⟩
      simp only [hlne5, ↓reduceIte]
      exact hres hov

theorem centeredHorizontal_spec {a : Algorithm.FlatHashLifeArena} {wId eId : UInt32}
    (hv : arenaValidGraph a = true)
    (heq : wId < a.cellCount → eId < a.cellCount → a.cellLevel[wId.toNat]! = a.cellLevel[eId.toNat]!) :
    let (r, a') := a.centeredHorizontal wId eId
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (wId < a.cellCount → eId < a.cellCount → a'.overflow = 0 →
      if a.cellLevel[wId.toNat]! = 5 then r < a'.l4Count
      else r < a'.cellCount ∧ a'.cellLevel[r.toNat]! = a.cellLevel[wId.toNat]! - 1) := by
  unfold Algorithm.FlatHashLifeArena.centeredHorizontal
  dsimp +zetaHave only
  split
  · rename_i hor
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hw he _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    rcases hor with h1 | h2
    · have : a.cellCount.toNat ≤ wId.toNat := h1; have : wId.toNat < a.cellCount.toNat := hw; omega
    · have : a.cellCount.toNat ≤ eId.toNat := h2; have : eId.toNat < a.cellCount.toNat := he; omega
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hor
    have hw : wId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ wId.toNat) := hor.1; omega)
    have he : eId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ eId.toNat) := hor.2; omega)
    have hle := heq hw he
    have ⟨hge5, hw5, hwne5⟩ := arenaValidGraph_node_kids hv hw
    have ⟨_, he5, hene5⟩ := arenaValidGraph_node_kids hv he
    split
    · rename_i hl5
      have hl5e : a.cellLevel[wId.toNat]! = 5 := beq_iff_eq.mp hl5
      have ⟨hv', hmono, hres⟩ := internLevel4_spec (nw := a.l4Se[a.cellNe[wId.toNat]!.toNat]!)
        (ne := a.l4Sw[a.cellNw[eId.toNat]!.toNat]!) (sw := a.l4Ne[a.cellSe[wId.toNat]!.toNat]!)
        (se := a.l4Nw[a.cellSw[eId.toNat]!.toNat]!) hv
      have ⟨hr1, hr2⟩ := internLevel4_remap_eq a (a.l4Se[a.cellNe[wId.toNat]!.toNat]!)
        (a.l4Sw[a.cellNw[eId.toNat]!.toNat]!) (a.l4Ne[a.cellSe[wId.toNat]!.toNat]!)
        (a.l4Nw[a.cellSw[eId.toNat]!.toNat]!)
      refine ⟨hv', hmono, hr1, hr2, fun _ _ hov => ?_⟩
      simp only [hl5e, ↓reduceIte]; exact hres hov
    · rename_i hl5
      have hlne5 : a.cellLevel[wId.toNat]! ≠ 5 := by intro h; exact hl5 (beq_iff_eq.mpr h)
      obtain ⟨_, w2, _, w4, _, wl2, _, wl4, _⟩ := hwne5 hlne5
      obtain ⟨e1, _, e3, _, el1, _, el3, _, _⟩ := hene5 (by rw [← hle]; exact hlne5)
      have hge6 : 6 ≤ a.cellLevel[wId.toNat]!.toNat := by
        have h1 : 5 ≤ a.cellLevel[wId.toNat]!.toNat := hge5
        have h2 : a.cellLevel[wId.toNat]!.toNat ≠ 5 := fun hh => hlne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
        omega
      have hsub_ge5 : 5 ≤ a.cellLevel[wId.toNat]! - 1 :=
        UInt8.le_iff_toNat_le.mpr (by rw [ui8_sub1_toNat (by omega)]; change 5 ≤ _; omega)
      have hkids : ValidNewChildren a (a.cellLevel[wId.toNat]! - 1)
          a.cellSe[a.cellNe[wId.toNat]!.toNat]! a.cellSw[a.cellNw[eId.toNat]!.toNat]!
          a.cellNe[a.cellSe[wId.toNat]!.toNat]! a.cellNw[a.cellSw[eId.toNat]!.toNat]! := by
        refine ⟨hsub_ge5, ?_⟩
        have ⟨_, g1_5, g1_ne⟩ := arenaValidGraph_node_kids hv w2
        have ⟨_, g2_5, g2_ne⟩ := arenaValidGraph_node_kids hv e1
        have ⟨_, g3_5, g3_ne⟩ := arenaValidGraph_node_kids hv w4
        have ⟨_, g4_5, g4_ne⟩ := arenaValidGraph_node_kids hv e3
        have el1' : a.cellLevel[a.cellNw[eId.toNat]!.toNat]! = a.cellLevel[wId.toNat]! - 1 := by rw [el1, hle]
        have el3' : a.cellLevel[a.cellSw[eId.toNat]!.toNat]! = a.cellLevel[wId.toNat]! - 1 := by rw [el3, hle]
        by_cases hs5 : a.cellLevel[wId.toNat]! - 1 = 5
        · simp only [hs5, ↓reduceIte]
          exact ⟨(g1_5 (wl2.trans hs5)).2.2.2.1, (g2_5 (el1'.trans hs5)).2.2.1,
            (g3_5 (wl4.trans hs5)).2.1, (g4_5 (el3'.trans hs5)).1⟩
        · simp only [hs5, ↓reduceIte]
          have h1 := g1_ne (by rw [wl2]; exact hs5)
          have h2 := g2_ne (by rw [el1']; exact hs5)
          have h3 := g3_ne (by rw [wl4]; exact hs5)
          have h4 := g4_ne (by rw [el3']; exact hs5)
          exact ⟨h1.2.2.2.1, h2.2.2.1, h3.2.1, h4.1,
            by rw [h1.2.2.2.2.2.2.2.1, wl2], by rw [h2.2.2.2.2.2.2.1, el1'],
            by rw [h3.2.2.2.2.2.1, wl4], by rw [h4.2.2.2.2.1, el3']⟩
      have ⟨hv', hmono, hres⟩ := internCellNode_spec hv hkids
      have ⟨hr1, hr2⟩ := internCellNode_remap_eq a (a.cellLevel[wId.toNat]! - 1)
        a.cellSe[a.cellNe[wId.toNat]!.toNat]! a.cellSw[a.cellNw[eId.toNat]!.toNat]!
        a.cellNe[a.cellSe[wId.toNat]!.toNat]! a.cellNw[a.cellSw[eId.toNat]!.toNat]!
      refine ⟨hv', hmono, hr1, hr2, fun _ _ hov => ?_⟩
      simp only [hlne5, ↓reduceIte]; exact hres hov

theorem centeredVertical_spec {a : Algorithm.FlatHashLifeArena} {nId sId : UInt32}
    (hv : arenaValidGraph a = true)
    (heq : nId < a.cellCount → sId < a.cellCount → a.cellLevel[nId.toNat]! = a.cellLevel[sId.toNat]!) :
    let (r, a') := a.centeredVertical nId sId
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (nId < a.cellCount → sId < a.cellCount → a'.overflow = 0 →
      if a.cellLevel[nId.toNat]! = 5 then r < a'.l4Count
      else r < a'.cellCount ∧ a'.cellLevel[r.toNat]! = a.cellLevel[nId.toNat]! - 1) := by
  unfold Algorithm.FlatHashLifeArena.centeredVertical
  dsimp +zetaHave only
  split
  · rename_i hor
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hn hs _ => ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hor
    rcases hor with h1 | h2
    · have : a.cellCount.toNat ≤ nId.toNat := h1; have : nId.toNat < a.cellCount.toNat := hn; omega
    · have : a.cellCount.toNat ≤ sId.toNat := h2; have : sId.toNat < a.cellCount.toNat := hs; omega
  · rename_i hor
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hor
    have hn : nId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ nId.toNat) := hor.1; omega)
    have hs : sId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ sId.toNat) := hor.2; omega)
    have hle := heq hn hs
    have ⟨hge5, hn5, hnne5⟩ := arenaValidGraph_node_kids hv hn
    have ⟨_, hs5, hsne5⟩ := arenaValidGraph_node_kids hv hs
    split
    · rename_i hl5
      have hl5e : a.cellLevel[nId.toNat]! = 5 := beq_iff_eq.mp hl5
      have ⟨hv', hmono, hres⟩ := internLevel4_spec (nw := a.l4Se[a.cellSw[nId.toNat]!.toNat]!)
        (ne := a.l4Sw[a.cellSe[nId.toNat]!.toNat]!) (sw := a.l4Ne[a.cellNw[sId.toNat]!.toNat]!)
        (se := a.l4Nw[a.cellNe[sId.toNat]!.toNat]!) hv
      have ⟨hr1, hr2⟩ := internLevel4_remap_eq a (a.l4Se[a.cellSw[nId.toNat]!.toNat]!)
        (a.l4Sw[a.cellSe[nId.toNat]!.toNat]!) (a.l4Ne[a.cellNw[sId.toNat]!.toNat]!)
        (a.l4Nw[a.cellNe[sId.toNat]!.toNat]!)
      refine ⟨hv', hmono, hr1, hr2, fun _ _ hov => ?_⟩
      simp only [hl5e, ↓reduceIte]; exact hres hov
    · rename_i hl5
      have hlne5 : a.cellLevel[nId.toNat]! ≠ 5 := by intro h; exact hl5 (beq_iff_eq.mpr h)
      obtain ⟨_, _, n3, n4, _, _, nl3, nl4, _⟩ := hnne5 hlne5
      obtain ⟨s1, s2, _, _, sl1, sl2, _, _, _⟩ := hsne5 (by rw [← hle]; exact hlne5)
      have hge6 : 6 ≤ a.cellLevel[nId.toNat]!.toNat := by
        have h1 : 5 ≤ a.cellLevel[nId.toNat]!.toNat := hge5
        have h2 : a.cellLevel[nId.toNat]!.toNat ≠ 5 := fun hh => hlne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
        omega
      have hsub_ge5 : 5 ≤ a.cellLevel[nId.toNat]! - 1 :=
        UInt8.le_iff_toNat_le.mpr (by rw [ui8_sub1_toNat (by omega)]; change 5 ≤ _; omega)
      have hkids : ValidNewChildren a (a.cellLevel[nId.toNat]! - 1)
          a.cellSe[a.cellSw[nId.toNat]!.toNat]! a.cellSw[a.cellSe[nId.toNat]!.toNat]!
          a.cellNe[a.cellNw[sId.toNat]!.toNat]! a.cellNw[a.cellNe[sId.toNat]!.toNat]! := by
        refine ⟨hsub_ge5, ?_⟩
        have ⟨_, g1_5, g1_ne⟩ := arenaValidGraph_node_kids hv n3
        have ⟨_, g2_5, g2_ne⟩ := arenaValidGraph_node_kids hv n4
        have ⟨_, g3_5, g3_ne⟩ := arenaValidGraph_node_kids hv s1
        have ⟨_, g4_5, g4_ne⟩ := arenaValidGraph_node_kids hv s2
        have sl1' : a.cellLevel[a.cellNw[sId.toNat]!.toNat]! = a.cellLevel[nId.toNat]! - 1 := by rw [sl1, hle]
        have sl2' : a.cellLevel[a.cellNe[sId.toNat]!.toNat]! = a.cellLevel[nId.toNat]! - 1 := by rw [sl2, hle]
        by_cases hs5 : a.cellLevel[nId.toNat]! - 1 = 5
        · simp only [hs5, ↓reduceIte]
          exact ⟨(g1_5 (nl3.trans hs5)).2.2.2.1, (g2_5 (nl4.trans hs5)).2.2.1,
            (g3_5 (sl1'.trans hs5)).2.1, (g4_5 (sl2'.trans hs5)).1⟩
        · simp only [hs5, ↓reduceIte]
          have h1 := g1_ne (by rw [nl3]; exact hs5)
          have h2 := g2_ne (by rw [nl4]; exact hs5)
          have h3 := g3_ne (by rw [sl1']; exact hs5)
          have h4 := g4_ne (by rw [sl2']; exact hs5)
          exact ⟨h1.2.2.2.1, h2.2.2.1, h3.2.1, h4.1,
            by rw [h1.2.2.2.2.2.2.2.1, nl3], by rw [h2.2.2.2.2.2.2.1, nl4],
            by rw [h3.2.2.2.2.2.1, sl1'], by rw [h4.2.2.2.2.1, sl2']⟩
      have ⟨hv', hmono, hres⟩ := internCellNode_spec hv hkids
      have ⟨hr1, hr2⟩ := internCellNode_remap_eq a (a.cellLevel[nId.toNat]! - 1)
        a.cellSe[a.cellSw[nId.toNat]!.toNat]! a.cellSw[a.cellSe[nId.toNat]!.toNat]!
        a.cellNe[a.cellNw[sId.toNat]!.toNat]! a.cellNw[a.cellNe[sId.toNat]!.toNat]!
      refine ⟨hv', hmono, hr1, hr2, fun _ _ hov => ?_⟩
      simp only [hlne5, ↓reduceIte]; exact hres hov

theorem centeredSubSubnode_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true)
    (hlvl : id < a.cellCount → a.cellLevel[id.toNat]! ≠ 5) :
    let (r, a') := a.centeredSubSubnode id
    arenaValidGraph a' = true ∧
    ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a'.overflow = 0 →
      if a.cellLevel[id.toNat]! = 6 then r < a'.l4Count
      else r < a'.cellCount ∧ a'.cellLevel[r.toNat]! = a.cellLevel[id.toNat]! - 2) := by
  unfold Algorithm.FlatHashLifeArena.centeredSubSubnode
  dsimp +zetaHave only
  split
  · rename_i hge
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge; have : id.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    have hne5 := hlvl hlt
    have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
    obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
    split
    · rename_i hl6
      have hl6e : a.cellLevel[id.toNat]! = 6 := beq_iff_eq.mp hl6
      have ⟨hv', hmono, hres⟩ := internLevel4_spec
        (nw := a.l4Se[a.cellSe[a.cellNw[id.toNat]!.toNat]!.toNat]!)
        (ne := a.l4Sw[a.cellSw[a.cellNe[id.toNat]!.toNat]!.toNat]!)
        (sw := a.l4Ne[a.cellNe[a.cellSw[id.toNat]!.toNat]!.toNat]!)
        (se := a.l4Nw[a.cellNw[a.cellSe[id.toNat]!.toNat]!.toNat]!) hv
      have ⟨hr1, hr2⟩ := internLevel4_remap_eq a
        (a.l4Se[a.cellSe[a.cellNw[id.toNat]!.toNat]!.toNat]!)
        (a.l4Sw[a.cellSw[a.cellNe[id.toNat]!.toNat]!.toNat]!)
        (a.l4Ne[a.cellNe[a.cellSw[id.toNat]!.toNat]!.toNat]!)
        (a.l4Nw[a.cellNw[a.cellSe[id.toNat]!.toNat]!.toNat]!)
      refine ⟨hv', hmono, hr1, hr2, fun _ hov => ?_⟩
      simp only [hl6e, ↓reduceIte]; exact hres hov
    · rename_i hl6
      have hlne6 : a.cellLevel[id.toNat]! ≠ 6 := by intro h; exact hl6 (beq_iff_eq.mpr h)
      have hge7 : 7 ≤ a.cellLevel[id.toNat]!.toNat := by
        have h1 : 5 ≤ a.cellLevel[id.toNat]!.toNat := hge5
        have h2 : a.cellLevel[id.toNat]!.toNat ≠ 5 := fun hh => hne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
        have h3 : a.cellLevel[id.toNat]!.toNat ≠ 6 := fun hh => hlne6 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
        omega
      have hsub2_ge5 : 5 ≤ a.cellLevel[id.toNat]! - 2 :=
        UInt8.le_iff_toNat_le.mpr (by rw [ui8_sub2_toNat (by omega)]; change 5 ≤ _; omega)
      have hsub1_ne5 : a.cellLevel[id.toNat]! - 1 ≠ 5 := by
        intro h; have hn := congrArg UInt8.toNat h
        rw [ui8_sub1_toNat (by omega)] at hn; change _ = 5 at hn; omega
      have hsub11 : (a.cellLevel[id.toNat]! - 1) - 1 = a.cellLevel[id.toNat]! - 2 := by
        apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        change ((a.cellLevel[id.toNat]! - 1) - 1).toNat = (a.cellLevel[id.toNat]! - 2).toNat
        rw [ui8_sub1_toNat (by rw [ui8_sub1_toNat (by omega)]; omega),
          ui8_sub1_toNat (by omega),
          ui8_sub2_toNat (by omega)]
        omega
      have g1 := (arenaValidGraph_node_kids hv k1).2.2 (by rw [l1]; exact hsub1_ne5)
      have g2 := (arenaValidGraph_node_kids hv k2).2.2 (by rw [l2]; exact hsub1_ne5)
      have g3 := (arenaValidGraph_node_kids hv k3).2.2 (by rw [l3]; exact hsub1_ne5)
      have g4 := (arenaValidGraph_node_kids hv k4).2.2 (by rw [l4]; exact hsub1_ne5)
      have gl1 : a.cellLevel[a.cellSe[a.cellNw[id.toNat]!.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 2 := by
        rw [g1.2.2.2.2.2.2.2.1, l1, hsub11]
      have gl2 : a.cellLevel[a.cellSw[a.cellNe[id.toNat]!.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 2 := by
        rw [g2.2.2.2.2.2.2.1, l2, hsub11]
      have gl3 : a.cellLevel[a.cellNe[a.cellSw[id.toNat]!.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 2 := by
        rw [g3.2.2.2.2.2.1, l3, hsub11]
      have gl4 : a.cellLevel[a.cellNw[a.cellSe[id.toNat]!.toNat]!.toNat]! = a.cellLevel[id.toNat]! - 2 := by
        rw [g4.2.2.2.2.1, l4, hsub11]
      have hkids : ValidNewChildren a (a.cellLevel[id.toNat]! - 2)
          a.cellSe[a.cellSe[a.cellNw[id.toNat]!.toNat]!.toNat]!
          a.cellSw[a.cellSw[a.cellNe[id.toNat]!.toNat]!.toNat]!
          a.cellNe[a.cellNe[a.cellSw[id.toNat]!.toNat]!.toNat]!
          a.cellNw[a.cellNw[a.cellSe[id.toNat]!.toNat]!.toNat]! := by
        refine ⟨hsub2_ge5, ?_⟩
        have ⟨_, gg1_5, gg1_ne⟩ := arenaValidGraph_node_kids hv g1.2.2.2.1
        have ⟨_, gg2_5, gg2_ne⟩ := arenaValidGraph_node_kids hv g2.2.2.1
        have ⟨_, gg3_5, gg3_ne⟩ := arenaValidGraph_node_kids hv g3.2.1
        have ⟨_, gg4_5, gg4_ne⟩ := arenaValidGraph_node_kids hv g4.1
        by_cases hs5 : a.cellLevel[id.toNat]! - 2 = 5
        · simp only [hs5, ↓reduceIte]
          exact ⟨(gg1_5 (gl1.trans hs5)).2.2.2.1, (gg2_5 (gl2.trans hs5)).2.2.1,
            (gg3_5 (gl3.trans hs5)).2.1, (gg4_5 (gl4.trans hs5)).1⟩
        · simp only [hs5, ↓reduceIte]
          have h1 := gg1_ne (by rw [gl1]; exact hs5)
          have h2 := gg2_ne (by rw [gl2]; exact hs5)
          have h3 := gg3_ne (by rw [gl3]; exact hs5)
          have h4 := gg4_ne (by rw [gl4]; exact hs5)
          exact ⟨h1.2.2.2.1, h2.2.2.1, h3.2.1, h4.1,
            by rw [h1.2.2.2.2.2.2.2.1, gl1], by rw [h2.2.2.2.2.2.2.1, gl2],
            by rw [h3.2.2.2.2.2.1, gl3], by rw [h4.2.2.2.2.1, gl4]⟩
      have ⟨hv', hmono, hres⟩ := internCellNode_spec hv hkids
      have ⟨hr1, hr2⟩ := internCellNode_remap_eq a (a.cellLevel[id.toNat]! - 2)
        a.cellSe[a.cellSe[a.cellNw[id.toNat]!.toNat]!.toNat]!
        a.cellSw[a.cellSw[a.cellNe[id.toNat]!.toNat]!.toNat]!
        a.cellNe[a.cellNe[a.cellSw[id.toNat]!.toNat]!.toNat]!
        a.cellNw[a.cellNw[a.cellSe[id.toNat]!.toNat]!.toNat]!
      refine ⟨hv', hmono, hr1, hr2, fun _ hov => ?_⟩
      simp only [hlne6, ↓reduceIte]; exact hres hov

theorem arenaValidGraph_stepLevel4 {a : Algorithm.FlatHashLifeArena} {l4Id : UInt32}
    (hv : arenaValidGraph a = true) :
    arenaValidGraph (a.stepLevel4 l4Id).2 = true ∧
    ArenaCellMono a (a.stepLevel4 l4Id).2 ∧
    (a.stepLevel4 l4Id).2.remapL4 = a.remapL4 ∧
    (a.stepLevel4 l4Id).2.remapCell = a.remapCell := by
  unfold Algorithm.FlatHashLifeArena.stepLevel4
  dsimp +zetaHave only
  split
  · exact ⟨hv, ArenaCellMono.refl a, rfl, rfl⟩
  · split
    · exact ⟨hv, ArenaCellMono.refl a, rfl, rfl⟩
    · exact ⟨arenaValidGraph_setL4StepRes hv, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩, rfl, rfl⟩

theorem internLevel4_overflow_mono {a : Algorithm.FlatHashLifeArena} {nw ne sw se : UInt64}
    (h : a.overflow ≠ 0) : (a.internLevel4 nw ne sw se).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.internLevel4; simp [h]

theorem internCellNode_overflow_mono {a : Algorithm.FlatHashLifeArena} {lvl : UInt8} {nw ne sw se : UInt32}
    (h : a.overflow ≠ 0) : (a.internCellNode lvl nw ne sw se).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.internCellNode; simp [h]

theorem centeredSubnode_overflow_mono {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (h : a.overflow ≠ 0) : (a.centeredSubnode id).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.centeredSubnode; dsimp +zetaHave only
  split
  · exact h
  · split
    · exact internLevel4_overflow_mono h
    · exact internCellNode_overflow_mono h

theorem centeredHorizontal_overflow_mono {a : Algorithm.FlatHashLifeArena} {w e : UInt32}
    (h : a.overflow ≠ 0) : (a.centeredHorizontal w e).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.centeredHorizontal; dsimp +zetaHave only
  split
  · exact h
  · split
    · exact internLevel4_overflow_mono h
    · exact internCellNode_overflow_mono h

theorem centeredVertical_overflow_mono {a : Algorithm.FlatHashLifeArena} {n s : UInt32}
    (h : a.overflow ≠ 0) : (a.centeredVertical n s).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.centeredVertical; dsimp +zetaHave only
  split
  · exact h
  · split
    · exact internLevel4_overflow_mono h
    · exact internCellNode_overflow_mono h

theorem centeredSubSubnode_overflow_mono {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (h : a.overflow ≠ 0) : (a.centeredSubSubnode id).2.overflow ≠ 0 := by
  unfold Algorithm.FlatHashLifeArena.centeredSubSubnode; dsimp +zetaHave only
  split
  · exact h
  · split
    · exact internLevel4_overflow_mono h
    · exact internCellNode_overflow_mono h

private theorem internLevel4_quad_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) (nw ne sw se : UInt64) :
    let (r, a') := a.internLevel4 nw ne sw se
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a.cellLevel[id.toNat]! = 5 → a'.overflow = 0 → r < a'.l4Count) := by
  have ⟨hv', hm, hr⟩ := internLevel4_spec (nw := nw) (ne := ne) (sw := sw) (se := se) hv
  have ⟨r1, r2⟩ := internLevel4_remap_eq a nw ne sw se
  exact ⟨hv', hm, r1, r2, fun _ _ hov => hr hov⟩

/-- Helper to combine 4 sub-pieces of level `lvl - 1` (L4 if `lvl = 6`, else Cell of level `lvl - 2`)
    into `internCellNode (lvl - 1)`. -/
private theorem internQuadrant_spec {a : Algorithm.FlatHashLifeArena} {lvl : UInt8}
    {p1 p2 p3 p4 : UInt32} (hv : arenaValidGraph a = true)
    (hge5 : 5 ≤ lvl) (hne5 : lvl ≠ 5)
    (hpieces : a.overflow = 0 →
      if lvl = 6 then p1 < a.l4Count ∧ p2 < a.l4Count ∧ p3 < a.l4Count ∧ p4 < a.l4Count
      else p1 < a.cellCount ∧ p2 < a.cellCount ∧ p3 < a.cellCount ∧ p4 < a.cellCount ∧
           a.cellLevel[p1.toNat]! = lvl - 2 ∧ a.cellLevel[p2.toNat]! = lvl - 2 ∧
           a.cellLevel[p3.toNat]! = lvl - 2 ∧ a.cellLevel[p4.toNat]! = lvl - 2) :
    let (r, a') := a.internCellNode (lvl - 1) p1 p2 p3 p4
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (a'.overflow = 0 → r < a'.cellCount ∧ a'.cellLevel[r.toNat]! = lvl - 1) := by
  by_cases hov : a.overflow = 0
  · have hp := hpieces hov
    have hge6 : 6 ≤ lvl.toNat := by
      have h1 : 5 ≤ lvl.toNat := hge5
      change (5 : Nat) ≤ lvl.toNat at h1
      have h2 : lvl.toNat ≠ 5 := fun hh => hne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh)); omega
    have hsub_ge5 : 5 ≤ lvl - 1 :=
      UInt8.le_iff_toNat_le.mpr (by rw [ui8_sub1_toNat (by omega)]; change 5 ≤ _; omega)
    have hkids : ValidNewChildren a (lvl - 1) p1 p2 p3 p4 := by
      refine ⟨hsub_ge5, ?_⟩
      by_cases h6 : lvl = 6
      · have hsub5 : lvl - 1 = 5 := by rw [h6]; rfl
        simp only [h6, ↓reduceIte] at hp
        simp only [hsub5, ↓reduceIte]
        exact hp
      · have hsubne5 : lvl - 1 ≠ 5 := by
          intro hs; apply h6
          have hn := congrArg UInt8.toNat hs
          rw [ui8_sub1_toNat (by omega)] at hn
          change lvl.toNat - 1 = 5 at hn
          exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change lvl.toNat = 6; omega))
        have hsub11 : (lvl - 1) - 1 = lvl - 2 := by
          apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          change ((lvl - 1) - 1).toNat = (lvl - 2).toNat
          have hge7 : 7 ≤ lvl.toNat := by
            have h3 : lvl.toNat ≠ 6 := fun hh => h6 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh)); omega
          rw [ui8_sub1_toNat (by rw [ui8_sub1_toNat (by omega)]; omega),
            ui8_sub1_toNat (by omega),
            ui8_sub2_toNat (by omega)]
          omega
        simp only [h6, ↓reduceIte] at hp
        simp only [hsubne5, ↓reduceIte, hsub11]
        exact hp
    have ⟨hv', hm, hr⟩ := internCellNode_spec hv hkids
    have ⟨r1, r2⟩ := internCellNode_remap_eq a (lvl - 1) p1 p2 p3 p4
    exact ⟨hv', hm, r1, r2, hr⟩
  · have hne0 : (a.overflow != 0) = true := bne_iff_ne.mpr hov
    have hintern : a.internCellNode (lvl - 1) p1 p2 p3 p4 = (Algorithm.UNCOMPUTED, a) := by
      unfold Algorithm.FlatHashLifeArena.internCellNode; simp [hne0]
    rw [hintern]
    exact ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun h0 => absurd h0 hov⟩

private theorem lvl_sub1_eq5_iff {lvl : UInt8} (hge5 : 5 ≤ lvl) (hne5 : lvl ≠ 5) :
    (lvl - 1 = 5) ↔ (lvl = 6) := by
  have hge6 : 6 ≤ lvl.toNat := by
    have h1 : 5 ≤ lvl.toNat := hge5
    change (5 : Nat) ≤ lvl.toNat at h1
    have h2 : lvl.toNat ≠ 5 := fun hh => hne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh)); omega
  constructor
  · intro h
    have hn := congrArg UInt8.toNat h
    rw [ui8_sub1_toNat (by omega)] at hn
    change lvl.toNat - 1 = 5 at hn
    exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by change lvl.toNat = 6; omega))
  · intro h; rw [h]; rfl

private theorem lvl_sub1_sub1 {lvl : UInt8} (hge5 : 5 ≤ lvl) (hne5 : lvl ≠ 5) (hne6 : lvl ≠ 6) :
    (lvl - 1) - 1 = lvl - 2 := by
  have h1 : 5 ≤ lvl.toNat := hge5
  change (5 : Nat) ≤ lvl.toNat at h1
  have h2 : lvl.toNat ≠ 5 := fun hh => hne5 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
  have h3 : lvl.toNat ≠ 6 := fun hh => hne6 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hh))
  apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  change ((lvl - 1) - 1).toNat = (lvl - 2).toNat
  rw [ui8_sub1_toNat (by rw [ui8_sub1_toNat (by omega)]; omega),
    ui8_sub1_toNat (by omega),
    ui8_sub2_toNat (by omega)]
  omega

theorem quadrantNW_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) :
    let (r, a') := a.quadrantNW id
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a.cellLevel[id.toNat]! = 5 → a'.overflow = 0 → r < a'.l4Count) := by
  dsimp only; unfold Algorithm.FlatHashLifeArena.quadrantNW
  split
  · rename_i hge
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge; have : id.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    dsimp +zetaHave only
    split
    · exact internLevel4_quad_spec hv _ _ _ _
    · rename_i hl5
      have hne5 : a.cellLevel[id.toNat]! ≠ 5 := fun h => hl5 (beq_iff_eq.mpr h)
      have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
      obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
      have h1 := centeredSubnode_spec (id := a.cellNw[id.toNat]!) hv
      generalize a.centeredSubnode a.cellNw[id.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n00, a1⟩
      obtain ⟨hv1, hm1, r11, r12, hr1⟩ := h1
      have k1_1 : a.cellNw[id.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k1 hm1.cellCountLe)
      have k2_1 : a.cellNe[id.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k2 hm1.cellCountLe)
      have h2 := centeredHorizontal_spec (wId := a.cellNw[id.toNat]!) (eId := a.cellNe[id.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
      generalize a1.centeredHorizontal a.cellNw[id.toNat]! a.cellNe[id.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n01, a2⟩
      obtain ⟨hv2, hm2, r21, r22, hr2⟩ := h2
      have hm12 := hm1.trans hm2
      have k1_2 : a.cellNw[id.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k1 hm12.cellCountLe)
      have k3_2 : a.cellSw[id.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k3 hm12.cellCountLe)
      have h3 := centeredVertical_spec (nId := a.cellNw[id.toNat]!) (sId := a.cellSw[id.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k1, hm12.lvlEq k3, l1, l3])
      generalize a2.centeredVertical a.cellNw[id.toNat]! a.cellSw[id.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n10, a3⟩
      obtain ⟨hv3, hm3, r31, r32, hr3⟩ := h3
      have hm13 := hm12.trans hm3
      have hid3 : id < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm13.cellCountLe)
      have h4 := centeredSubSubnode_spec (id := id) hv3 (fun _ => by rw [hm13.lvlEq hlt]; exact hne5)
      generalize a3.centeredSubSubnode id = p4 at h4 ⊢; rcases p4 with ⟨n11, a4⟩
      obtain ⟨hv4, hm4, r41, r42, hr4⟩ := h4
      have hm14 := hm13.trans hm4
      dsimp only
      have ⟨hv5, hm5, r51, r52, _⟩ := internQuadrant_spec (p1 := n00) (p2 := n01) (p3 := n10) (p4 := n11)
        hv4 hge5 hne5 (fun hov4 => by
          have hov3 := hm4.overflowZero hov4
          have hov2 := hm3.overflowZero hov3
          have hov1 := hm2.overflowZero hov2
          have q1 := hr1 k1 hov1; have q2 := hr2 k1_1 k2_1 hov2
          have q3 := hr3 k1_2 k3_2 hov3; have q4 := hr4 hid3 hov4
          rw [hm1.lvlEq k1] at q2; rw [hm12.lvlEq k1] at q3
          rw [hm13.lvlEq hlt] at q4; rw [l1] at q1 q2 q3
          have hm24 := (hm2.trans hm3).trans hm4; have hm34 := hm3.trans hm4
          by_cases h6 : a.cellLevel[id.toNat]! = 6
          · have hs5 : a.cellLevel[id.toNat]! - 1 = 5 := (lvl_sub1_eq5_iff hge5 hne5).mpr h6
            simp only [hs5, ↓reduceIte] at q1 q2 q3; simp only [h6, ↓reduceIte] at q4 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1 hm24.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2 hm34.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3 hm4.l4CountLe), q4⟩
          · have hsne5 : a.cellLevel[id.toNat]! - 1 ≠ 5 := fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
            have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
            simp only [hsne5, ↓reduceIte] at q1 q2 q3; simp only [h6, ↓reduceIte] at q4 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1.1 hm24.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2.1 hm34.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3.1 hm4.cellCountLe), q4.1,
              by rw [hm24.lvlEq q1.1, q1.2, hsub11],
              by rw [hm34.lvlEq q2.1, q2.2, hsub11],
              by rw [hm4.lvlEq q3.1, q3.2, hsub11],
              by rw [q4.2]⟩)
      exact ⟨hv5, hm14.trans hm5, r51.trans (r41.trans (r31.trans (r21.trans r11))),
        r52.trans (r42.trans (r32.trans (r22.trans r12))), fun _ h5 => absurd h5 hne5⟩

theorem quadrantNE_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) :
    let (r, a') := a.quadrantNE id
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a.cellLevel[id.toNat]! = 5 → a'.overflow = 0 → r < a'.l4Count) := by
  dsimp only; unfold Algorithm.FlatHashLifeArena.quadrantNE
  split
  · rename_i hge
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge; have : id.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    dsimp +zetaHave only
    split
    · exact internLevel4_quad_spec hv _ _ _ _
    · rename_i hl5
      have hne5 : a.cellLevel[id.toNat]! ≠ 5 := fun h => hl5 (beq_iff_eq.mpr h)
      have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
      obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
      have h1 := centeredHorizontal_spec (wId := a.cellNw[id.toNat]!) (eId := a.cellNe[id.toNat]!) hv
        (fun _ _ => by rw [l1, l2])
      generalize a.centeredHorizontal a.cellNw[id.toNat]! a.cellNe[id.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n01, a1⟩
      obtain ⟨hv1, hm1, r11, r12, hr1⟩ := h1
      have k2_1 : a.cellNe[id.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k2 hm1.cellCountLe)
      have h2 := centeredSubnode_spec (id := a.cellNe[id.toNat]!) hv1
      generalize a1.centeredSubnode a.cellNe[id.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n02, a2⟩
      obtain ⟨hv2, hm2, r21, r22, hr2⟩ := h2
      have hm12 := hm1.trans hm2
      have hid2 : id < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm12.cellCountLe)
      have h3 := centeredSubSubnode_spec (id := id) hv2 (fun _ => by rw [hm12.lvlEq hlt]; exact hne5)
      generalize a2.centeredSubSubnode id = p3 at h3 ⊢; rcases p3 with ⟨n11, a3⟩
      obtain ⟨hv3, hm3, r31, r32, hr3⟩ := h3
      have hm13 := hm12.trans hm3
      have k2_3 : a.cellNe[id.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k2 hm13.cellCountLe)
      have k4_3 : a.cellSe[id.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k4 hm13.cellCountLe)
      have h4 := centeredVertical_spec (nId := a.cellNe[id.toNat]!) (sId := a.cellSe[id.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k2, hm13.lvlEq k4, l2, l4])
      generalize a3.centeredVertical a.cellNe[id.toNat]! a.cellSe[id.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n12, a4⟩
      obtain ⟨hv4, hm4, r41, r42, hr4⟩ := h4
      have hm14 := hm13.trans hm4
      dsimp only
      have ⟨hv5, hm5, r51, r52, _⟩ := internQuadrant_spec (p1 := n01) (p2 := n02) (p3 := n11) (p4 := n12)
        hv4 hge5 hne5 (fun hov4 => by
          have hov3 := hm4.overflowZero hov4
          have hov2 := hm3.overflowZero hov3
          have hov1 := hm2.overflowZero hov2
          have q1 := hr1 k1 k2 hov1; have q2 := hr2 k2_1 hov2
          have q3 := hr3 hid2 hov3; have q4 := hr4 k2_3 k4_3 hov4
          rw [hm1.lvlEq k2] at q2; rw [hm12.lvlEq hlt] at q3
          rw [hm13.lvlEq k2] at q4; rw [l1] at q1; rw [l2] at q2 q4
          have hm24 := (hm2.trans hm3).trans hm4; have hm34 := hm3.trans hm4
          by_cases h6 : a.cellLevel[id.toNat]! = 6
          · have hs5 : a.cellLevel[id.toNat]! - 1 = 5 := (lvl_sub1_eq5_iff hge5 hne5).mpr h6
            simp only [hs5, ↓reduceIte] at q1 q2 q4; simp only [h6, ↓reduceIte] at q3 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1 hm24.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2 hm34.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3 hm4.l4CountLe), q4⟩
          · have hsne5 : a.cellLevel[id.toNat]! - 1 ≠ 5 := fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
            have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
            simp only [hsne5, ↓reduceIte] at q1 q2 q4; simp only [h6, ↓reduceIte] at q3 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1.1 hm24.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2.1 hm34.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3.1 hm4.cellCountLe), q4.1,
              by rw [hm24.lvlEq q1.1, q1.2, hsub11],
              by rw [hm34.lvlEq q2.1, q2.2, hsub11],
              by rw [hm4.lvlEq q3.1, q3.2],
              by rw [q4.2, hsub11]⟩)
      exact ⟨hv5, hm14.trans hm5, r51.trans (r41.trans (r31.trans (r21.trans r11))),
        r52.trans (r42.trans (r32.trans (r22.trans r12))), fun _ h5 => absurd h5 hne5⟩

theorem quadrantSW_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) :
    let (r, a') := a.quadrantSW id
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a.cellLevel[id.toNat]! = 5 → a'.overflow = 0 → r < a'.l4Count) := by
  dsimp only; unfold Algorithm.FlatHashLifeArena.quadrantSW
  split
  · rename_i hge
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge; have : id.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    dsimp +zetaHave only
    split
    · exact internLevel4_quad_spec hv _ _ _ _
    · rename_i hl5
      have hne5 : a.cellLevel[id.toNat]! ≠ 5 := fun h => hl5 (beq_iff_eq.mpr h)
      have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
      obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
      have h1 := centeredVertical_spec (nId := a.cellNw[id.toNat]!) (sId := a.cellSw[id.toNat]!) hv
        (fun _ _ => by rw [l1, l3])
      generalize a.centeredVertical a.cellNw[id.toNat]! a.cellSw[id.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n10, a1⟩
      obtain ⟨hv1, hm1, r11, r12, hr1⟩ := h1
      have hid1 : id < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm1.cellCountLe)
      have h2 := centeredSubSubnode_spec (id := id) hv1 (fun _ => by rw [hm1.lvlEq hlt]; exact hne5)
      generalize a1.centeredSubSubnode id = p2 at h2 ⊢; rcases p2 with ⟨n11, a2⟩
      obtain ⟨hv2, hm2, r21, r22, hr2⟩ := h2
      have hm12 := hm1.trans hm2
      have k3_2 : a.cellSw[id.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k3 hm12.cellCountLe)
      have h3 := centeredSubnode_spec (id := a.cellSw[id.toNat]!) hv2
      generalize a2.centeredSubnode a.cellSw[id.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n20, a3⟩
      obtain ⟨hv3, hm3, r31, r32, hr3⟩ := h3
      have hm13 := hm12.trans hm3
      have k3_3 : a.cellSw[id.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k3 hm13.cellCountLe)
      have k4_3 : a.cellSe[id.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k4 hm13.cellCountLe)
      have h4 := centeredHorizontal_spec (wId := a.cellSw[id.toNat]!) (eId := a.cellSe[id.toNat]!) hv3
        (fun _ _ => by rw [hm13.lvlEq k3, hm13.lvlEq k4, l3, l4])
      generalize a3.centeredHorizontal a.cellSw[id.toNat]! a.cellSe[id.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n21, a4⟩
      obtain ⟨hv4, hm4, r41, r42, hr4⟩ := h4
      have hm14 := hm13.trans hm4
      dsimp only
      have ⟨hv5, hm5, r51, r52, _⟩ := internQuadrant_spec (p1 := n10) (p2 := n11) (p3 := n20) (p4 := n21)
        hv4 hge5 hne5 (fun hov4 => by
          have hov3 := hm4.overflowZero hov4
          have hov2 := hm3.overflowZero hov3
          have hov1 := hm2.overflowZero hov2
          have q1 := hr1 k1 k3 hov1; have q2 := hr2 hid1 hov2
          have q3 := hr3 k3_2 hov3; have q4 := hr4 k3_3 k4_3 hov4
          rw [hm1.lvlEq hlt] at q2; rw [hm12.lvlEq k3] at q3
          rw [hm13.lvlEq k3] at q4; rw [l1] at q1; rw [l3] at q3 q4
          have hm24 := (hm2.trans hm3).trans hm4; have hm34 := hm3.trans hm4
          by_cases h6 : a.cellLevel[id.toNat]! = 6
          · have hs5 : a.cellLevel[id.toNat]! - 1 = 5 := (lvl_sub1_eq5_iff hge5 hne5).mpr h6
            simp only [hs5, ↓reduceIte] at q1 q3 q4; simp only [h6, ↓reduceIte] at q2 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1 hm24.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2 hm34.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3 hm4.l4CountLe), q4⟩
          · have hsne5 : a.cellLevel[id.toNat]! - 1 ≠ 5 := fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
            have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
            simp only [hsne5, ↓reduceIte] at q1 q3 q4; simp only [h6, ↓reduceIte] at q2 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1.1 hm24.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2.1 hm34.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3.1 hm4.cellCountLe), q4.1,
              by rw [hm24.lvlEq q1.1, q1.2, hsub11],
              by rw [hm34.lvlEq q2.1, q2.2],
              by rw [hm4.lvlEq q3.1, q3.2, hsub11],
              by rw [q4.2, hsub11]⟩)
      exact ⟨hv5, hm14.trans hm5, r51.trans (r41.trans (r31.trans (r21.trans r11))),
        r52.trans (r42.trans (r32.trans (r22.trans r12))), fun _ h5 => absurd h5 hne5⟩

theorem quadrantSE_spec {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (hv : arenaValidGraph a = true) :
    let (r, a') := a.quadrantSE id
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell ∧
    (id < a.cellCount → a.cellLevel[id.toNat]! = 5 → a'.overflow = 0 → r < a'.l4Count) := by
  dsimp only; unfold Algorithm.FlatHashLifeArena.quadrantSE
  split
  · rename_i hge
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun hlt _ _ => ?_⟩
    have : a.cellCount.toNat ≤ id.toNat := hge; have : id.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : id < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ id.toNat) := hge; omega)
    dsimp +zetaHave only
    split
    · exact internLevel4_quad_spec hv _ _ _ _
    · rename_i hl5
      have hne5 : a.cellLevel[id.toNat]! ≠ 5 := fun h => hl5 (beq_iff_eq.mpr h)
      have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
      obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
      have h1 := centeredSubSubnode_spec (id := id) hv (fun _ => hne5)
      generalize a.centeredSubSubnode id = p1 at h1 ⊢; rcases p1 with ⟨n11, a1⟩
      obtain ⟨hv1, hm1, r11, r12, hr1⟩ := h1
      have k2_1 : a.cellNe[id.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k2 hm1.cellCountLe)
      have k4_1 : a.cellSe[id.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k4 hm1.cellCountLe)
      have h2 := centeredVertical_spec (nId := a.cellNe[id.toNat]!) (sId := a.cellSe[id.toNat]!) hv1
        (fun _ _ => by rw [hm1.lvlEq k2, hm1.lvlEq k4, l2, l4])
      generalize a1.centeredVertical a.cellNe[id.toNat]! a.cellSe[id.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n12, a2⟩
      obtain ⟨hv2, hm2, r21, r22, hr2⟩ := h2
      have hm12 := hm1.trans hm2
      have k3_2 : a.cellSw[id.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k3 hm12.cellCountLe)
      have k4_2 : a.cellSe[id.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k4 hm12.cellCountLe)
      have h3 := centeredHorizontal_spec (wId := a.cellSw[id.toNat]!) (eId := a.cellSe[id.toNat]!) hv2
        (fun _ _ => by rw [hm12.lvlEq k3, hm12.lvlEq k4, l3, l4])
      generalize a2.centeredHorizontal a.cellSw[id.toNat]! a.cellSe[id.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n21, a3⟩
      obtain ⟨hv3, hm3, r31, r32, hr3⟩ := h3
      have hm13 := hm12.trans hm3
      have k4_3 : a.cellSe[id.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le k4 hm13.cellCountLe)
      have h4 := centeredSubnode_spec (id := a.cellSe[id.toNat]!) hv3
      generalize a3.centeredSubnode a.cellSe[id.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n22, a4⟩
      obtain ⟨hv4, hm4, r41, r42, hr4⟩ := h4
      have hm14 := hm13.trans hm4
      dsimp only
      have ⟨hv5, hm5, r51, r52, _⟩ := internQuadrant_spec (p1 := n11) (p2 := n12) (p3 := n21) (p4 := n22)
        hv4 hge5 hne5 (fun hov4 => by
          have hov3 := hm4.overflowZero hov4
          have hov2 := hm3.overflowZero hov3
          have hov1 := hm2.overflowZero hov2
          have q1 := hr1 hlt hov1; have q2 := hr2 k2_1 k4_1 hov2
          have q3 := hr3 k3_2 k4_2 hov3; have q4 := hr4 k4_3 hov4
          rw [hm1.lvlEq k2] at q2; rw [hm12.lvlEq k3] at q3
          rw [hm13.lvlEq k4] at q4; rw [l2] at q2; rw [l3] at q3; rw [l4] at q4
          have hm24 := (hm2.trans hm3).trans hm4; have hm34 := hm3.trans hm4
          by_cases h6 : a.cellLevel[id.toNat]! = 6
          · have hs5 : a.cellLevel[id.toNat]! - 1 = 5 := (lvl_sub1_eq5_iff hge5 hne5).mpr h6
            simp only [hs5, ↓reduceIte] at q2 q3 q4; simp only [h6, ↓reduceIte] at q1 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1 hm24.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2 hm34.l4CountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3 hm4.l4CountLe), q4⟩
          · have hsne5 : a.cellLevel[id.toNat]! - 1 ≠ 5 := fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
            have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
            simp only [hsne5, ↓reduceIte] at q2 q3 q4; simp only [h6, ↓reduceIte] at q1 ⊢
            exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q1.1 hm24.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q2.1 hm34.cellCountLe),
              UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le q3.1 hm4.cellCountLe), q4.1,
              by rw [hm24.lvlEq q1.1, q1.2],
              by rw [hm34.lvlEq q2.1, q2.2, hsub11],
              by rw [hm4.lvlEq q3.1, q3.2, hsub11],
              by rw [q4.2, hsub11]⟩)
      exact ⟨hv5, hm14.trans hm5, r51.trans (r41.trans (r31.trans (r21.trans r11))),
        r52.trans (r42.trans (r32.trans (r22.trans r12))), fun _ h5 => absurd h5 hne5⟩

theorem stepLevel5_spec {a : Algorithm.FlatHashLifeArena} {nodeId : UInt32}
    (hv : arenaValidGraph a = true)
    (hlvl : nodeId < a.cellCount → a.cellLevel[nodeId.toNat]! = 5) :
    let (_, a') := a.stepLevel5 nodeId
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4 = a.remapL4 ∧ a'.remapCell = a.remapCell := by
  dsimp only; unfold Algorithm.FlatHashLifeArena.stepLevel5
  split
  · exact ⟨hv, ArenaCellMono.refl a, rfl, rfl⟩
  · rename_i hge
    have hlt : nodeId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ nodeId.toNat) := hge; omega)
    dsimp +zetaHave only
    split
    · exact ⟨hv, ArenaCellMono.refl a, rfl, rfl⟩
    · have h1 := quadrantNW_spec (id := nodeId) hv
      generalize a.quadrantNW nodeId = p1 at h1 ⊢; rcases p1 with ⟨q1, a1⟩
      obtain ⟨hv1, hm1, r11, r12, _⟩ := h1
      have h2 := quadrantNE_spec (id := nodeId) hv1
      generalize a1.quadrantNE nodeId = p2 at h2 ⊢; rcases p2 with ⟨q2, a2⟩
      obtain ⟨hv2, hm2, r21, r22, _⟩ := h2
      have h3 := quadrantSW_spec (id := nodeId) hv2
      generalize a2.quadrantSW nodeId = p3 at h3 ⊢; rcases p3 with ⟨q3, a3⟩
      obtain ⟨hv3, hm3, r31, r32, _⟩ := h3
      have h4 := quadrantSE_spec (id := nodeId) hv3
      generalize a3.quadrantSE nodeId = p4 at h4 ⊢; rcases p4 with ⟨q4, a4⟩
      obtain ⟨hv4, hm4, r41, r42, _⟩ := h4
      have hm14 := ((hm1.trans hm2).trans hm3).trans hm4
      have rr41 := r41.trans (r31.trans (r21.trans r11))
      have rr42 := r42.trans (r32.trans (r22.trans r12))
      dsimp only
      split
      · exact ⟨hv4, hm14, rr41, rr42⟩
      · have h5 := arenaValidGraph_stepLevel4 (l4Id := q1) hv4
        generalize a4.stepLevel4 q1 = p5 at h5 ⊢; rcases p5 with ⟨w1, a5⟩
        obtain ⟨hv5, hm5, r51, r52⟩ := h5
        have h6 := arenaValidGraph_stepLevel4 (l4Id := q2) hv5
        generalize a5.stepLevel4 q2 = p6 at h6 ⊢; rcases p6 with ⟨w2, a6⟩
        obtain ⟨hv6, hm6, r61, r62⟩ := h6
        have h7 := arenaValidGraph_stepLevel4 (l4Id := q3) hv6
        generalize a6.stepLevel4 q3 = p7 at h7 ⊢; rcases p7 with ⟨w3, a7⟩
        obtain ⟨hv7, hm7, r71, r72⟩ := h7
        have h8 := arenaValidGraph_stepLevel4 (l4Id := q4) hv7
        generalize a7.stepLevel4 q4 = p8 at h8 ⊢; rcases p8 with ⟨w4, a8⟩
        obtain ⟨hv8, hm8, r81, r82⟩ := h8
        have h9 := internLevel4_spec (nw := w1) (ne := w2) (sw := w3) (se := w4) hv8
        have h9r := internLevel4_remap_eq a8 w1 w2 w3 w4
        generalize a8.internLevel4 w1 w2 w3 w4 = p9 at h9 h9r ⊢; rcases p9 with ⟨resId, a9⟩
        obtain ⟨hv9, hm9, hr9⟩ := h9; obtain ⟨r91, r92⟩ := h9r
        have hm19 := hm14.trans ((((hm5.trans hm6).trans hm7).trans hm8).trans hm9)
        have rr91 := r91.trans (r81.trans (r71.trans (r61.trans (r51.trans rr41))))
        have rr92 := r92.trans (r82.trans (r72.trans (r62.trans (r52.trans rr42))))
        dsimp only
        split
        · exact ⟨hv9, hm19, rr91, rr92⟩
        · rename_i hov9
          have hov0 : a9.overflow = 0 := Classical.byContradiction fun hne => hov9 (bne_iff_ne.mpr hne)
          have hv10 : arenaValidGraph (a9.setCellStepRes nodeId resId) = true :=
            arenaValidGraph_setCellStepRes hv9 (fun _ => by
              rw [hm19.cellLevelEq nodeId.toNat hlt, hlvl hlt]
              simp only [↓reduceIte]
              exact Or.inr (hr9 hov0))
          have hm10 : ArenaCellMono a (a9.setCellStepRes nodeId resId) :=
            hm19.trans ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩
          exact ⟨hv10, hm10, rr91, rr92⟩

private def ExpandFramePost (a a' : Algorithm.FlatHashLifeArena) (nodeId base : UInt32) : Prop :=
  arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
  a'.remapL4.size = a.remapL4.size ∧ a'.remapCell = a.remapCell ∧
  (∀ j : Nat, j ≠ (base + 1).toNat → j ≠ (base + 2).toNat →
              j ≠ (base + 3).toNat → j ≠ (base + 4).toNat →
              a'.remapL4[j]! = a.remapL4[j]!) ∧
  (a'.overflow ≠ 0 → a'.remapL4 = a.remapL4) ∧
  (nodeId < a.cellCount → a'.overflow = 0 →
    let lvl := a.cellLevel[nodeId.toNat]!
    let q1 := a'.remapL4[(base + 1).toNat]!
    let q2 := a'.remapL4[(base + 2).toNat]!
    let q3 := a'.remapL4[(base + 3).toNat]!
    let q4 := a'.remapL4[(base + 4).toNat]!
    q1 < a'.cellCount ∧ a'.cellLevel[q1.toNat]! = lvl - 1 ∧
    q2 < a'.cellCount ∧ a'.cellLevel[q2.toNat]! = lvl - 1 ∧
    q3 < a'.cellCount ∧ a'.cellLevel[q3.toNat]! = lvl - 1 ∧
    q4 < a'.cellCount ∧ a'.cellLevel[q4.toNat]! = lvl - 1)

private theorem ui32_add_ne_add (x a b : UInt32) (h : a ≠ b) :
    (x + a).toNat ≠ (x + b).toNat := by
  intro heq
  have h1 : x + a = x + b := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq)
  have h2 : a - b = 0 := by
    have hsub : (x + a) - (x + b) = a - b := by bv_normalize
    rw [h1, UInt32.sub_self] at hsub
    exact hsub.symm
  apply h
  have h3 : a = b + (a - b) := by bv_normalize
  rw [h2, UInt32.add_zero] at h3
  exact h3

private theorem getCellStepRes_eq_of_lt {a : Algorithm.FlatHashLifeArena} {id : UInt32}
    (h : id < a.cellCount) : Algorithm.getCellStepRes a id = a.cellStepRes[id.toNat]! := by
  unfold Algorithm.getCellStepRes; simp [h]

private theorem with_remapL4_setRemapL4 (a : Algorithm.FlatHashLifeArena) (arr : Array UInt32) (i v : UInt32) :
    ({ a with remapL4 := arr }).setRemapL4 i v = { a with remapL4 := arr.set! i.toNat v } := rfl

private theorem setRemapL4_four (a : Algorithm.FlatHashLifeArena) (i1 v1 i2 v2 i3 v3 i4 v4 : UInt32) :
    ((((a.setRemapL4 i1 v1).setRemapL4 i2 v2).setRemapL4 i3 v3).setRemapL4 i4 v4) =
      { a with remapL4 := (((a.remapL4.set! i1.toNat v1).set! i2.toNat v2).set! i3.toNat v3).set! i4.toNat v4 } := by
  have h1 : a.setRemapL4 i1 v1 = { a with remapL4 := a.remapL4.set! i1.toNat v1 } := rfl
  rw [h1, with_remapL4_setRemapL4, with_remapL4_setRemapL4, with_remapL4_setRemapL4]

private theorem expandFrame_write_post {a b4 : Algorithm.FlatHashLifeArena}
    {nodeId base q_nw q_ne q_sw q_se : UInt32}
    (hvb4 : arenaValidGraph b4 = true)
    (hm_all : ArenaCellMono a b4)
    (rb4_1 : b4.remapL4 = a.remapL4)
    (rb4_2 : b4.remapCell = a.remapCell)
    (hb4o : b4.overflow = 0)
    (hbase : arenaFrameBaseOk a base = true)
    (hq : q_nw < b4.cellCount ∧ b4.cellLevel[q_nw.toNat]! = a.cellLevel[nodeId.toNat]! - 1 ∧
          q_ne < b4.cellCount ∧ b4.cellLevel[q_ne.toNat]! = a.cellLevel[nodeId.toNat]! - 1 ∧
          q_sw < b4.cellCount ∧ b4.cellLevel[q_sw.toNat]! = a.cellLevel[nodeId.toNat]! - 1 ∧
          q_se < b4.cellCount ∧ b4.cellLevel[q_se.toNat]! = a.cellLevel[nodeId.toNat]! - 1) :
    ExpandFramePost a
      ((((b4.setRemapL4 (base + 1) q_nw).setRemapL4 (base + 2) q_ne).setRemapL4
        (base + 3) q_sw).setRemapL4 (base + 4) q_se) nodeId base := by
  rw [setRemapL4_four]
  unfold ExpandFramePost
  simp only [arenaFrameBaseOk, Bool.and_eq_true, decide_eq_true_eq] at hbase
  rcases hbase with ⟨⟨⟨⟨⟨⟨⟨_, hb1_sz⟩, _⟩, hb2_sz⟩, _⟩, hb3_sz⟩, _⟩, hb4_sz⟩
  have hne12 : (base + 1).toNat ≠ (base + 2).toNat := ui32_add_ne_add base 1 2 (by decide)
  have hne13 : (base + 1).toNat ≠ (base + 3).toNat := ui32_add_ne_add base 1 3 (by decide)
  have hne14 : (base + 1).toNat ≠ (base + 4).toNat := ui32_add_ne_add base 1 4 (by decide)
  have hne23 : (base + 2).toNat ≠ (base + 3).toNat := ui32_add_ne_add base 2 3 (by decide)
  have hne24 : (base + 2).toNat ≠ (base + 4).toNat := ui32_add_ne_add base 2 4 (by decide)
  have hne34 : (base + 3).toNat ≠ (base + 4).toNat := ui32_add_ne_add base 3 4 (by decide)
  refine ⟨hvb4, hm_all.withRemapL4 _,
    by dsimp only; simp only [Array.size_set!, rb4_1],
    rb4_2,
    fun j hj1 hj2 hj3 hj4 => by
      dsimp only
      rw [array_getElem!_set!_ne _ _ _ _ hj4, array_getElem!_set!_ne _ _ _ _ hj3,
          array_getElem!_set!_ne _ _ _ _ hj2, array_getElem!_set!_ne _ _ _ _ hj1, rb4_1],
    fun hov_abs => absurd hb4o hov_abs,
    fun _ _ => by
      dsimp only
      have hs1 : (base + 1).toNat < b4.remapL4.size := by rw [rb4_1]; exact hb1_sz
      have hs2 : (base + 2).toNat < (b4.remapL4.set! (base + 1).toNat q_nw).size := by
        rw [Array.size_set!, rb4_1]; exact hb2_sz
      have hs3 : (base + 3).toNat < ((b4.remapL4.set! (base + 1).toNat q_nw).set! (base + 2).toNat q_ne).size := by
        rw [Array.size_set!, Array.size_set!, rb4_1]; exact hb3_sz
      have hs4 : (base + 4).toNat < (((b4.remapL4.set! (base + 1).toNat q_nw).set! (base + 2).toNat q_ne).set! (base + 3).toNat q_sw).size := by
        rw [Array.size_set!, Array.size_set!, Array.size_set!, rb4_1]; exact hb4_sz
      rw [array_getElem!_set!_ne _ _ _ _ hne14, array_getElem!_set!_ne _ _ _ _ hne13,
          array_getElem!_set!_ne _ _ _ _ hne12, array_getElem!_set!_eq _ _ _ hs1,
          array_getElem!_set!_ne _ _ _ _ hne24, array_getElem!_set!_ne _ _ _ _ hne23,
          array_getElem!_set!_eq _ _ _ hs2,
          array_getElem!_set!_ne _ _ _ _ hne34, array_getElem!_set!_eq _ _ _ hs3,
          array_getElem!_set!_eq _ _ _ hs4]
      exact hq⟩

set_option maxHeartbeats 400000 in
theorem expandFrame_spec {a : Algorithm.FlatHashLifeArena} {nodeId base : UInt32}
    (hv : arenaValidGraph a = true)
    (hlvl : nodeId < a.cellCount → a.cellLevel[nodeId.toNat]! ≠ 5)
    (hbase : arenaFrameBaseOk a base = true) :
    let a' := a.expandFrame nodeId base
    arenaValidGraph a' = true ∧ ArenaCellMono a a' ∧
    a'.remapL4.size = a.remapL4.size ∧ a'.remapCell = a.remapCell ∧
    (∀ j : Nat, j ≠ (base + 1).toNat → j ≠ (base + 2).toNat →
                j ≠ (base + 3).toNat → j ≠ (base + 4).toNat →
                a'.remapL4[j]! = a.remapL4[j]!) ∧
    (a'.overflow ≠ 0 → a'.remapL4 = a.remapL4) ∧
    (nodeId < a.cellCount → a'.overflow = 0 →
      let lvl := a.cellLevel[nodeId.toNat]!
      let q1 := a'.remapL4[(base + 1).toNat]!
      let q2 := a'.remapL4[(base + 2).toNat]!
      let q3 := a'.remapL4[(base + 3).toNat]!
      let q4 := a'.remapL4[(base + 4).toNat]!
      q1 < a'.cellCount ∧ a'.cellLevel[q1.toNat]! = lvl - 1 ∧
      q2 < a'.cellCount ∧ a'.cellLevel[q2.toNat]! = lvl - 1 ∧
      q3 < a'.cellCount ∧ a'.cellLevel[q3.toNat]! = lvl - 1 ∧
      q4 < a'.cellCount ∧ a'.cellLevel[q4.toNat]! = lvl - 1) := by
  change ExpandFramePost a (a.expandFrame nodeId base) nodeId base
  unfold Algorithm.FlatHashLifeArena.expandFrame
  split
  · rename_i hge
    unfold ExpandFramePost
    refine ⟨hv, ArenaCellMono.refl a, rfl, rfl, fun _ _ _ _ _ => rfl, fun _ => rfl, fun hlt _ => ?_⟩
    have : a.cellCount.toNat ≤ nodeId.toNat := hge; have : nodeId.toNat < a.cellCount.toNat := hlt; omega
  · rename_i hge
    have hlt : nodeId < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ nodeId.toNat) := hge; omega)
    have hne5 := hlvl hlt
    have ⟨hge5, _, hk⟩ := arenaValidGraph_node_kids hv hlt
    obtain ⟨k1, k2, k3, k4, l1, l2, l3, l4, _⟩ := hk hne5
    dsimp +zetaHave only
    have h1 := centeredSubnode_spec (id := a.cellNw[nodeId.toNat]!) hv
    generalize a.centeredSubnode a.cellNw[nodeId.toNat]! = p1 at h1 ⊢; rcases p1 with ⟨n00, a1⟩
    obtain ⟨hv1, hm1, r11, r12, hr1⟩ := h1
    have hnw1 : a1.cellNw[nodeId.toNat]! = a.cellNw[nodeId.toNat]! := hm1.cellNwEq nodeId.toNat hlt
    have hne1 : a1.cellNe[nodeId.toNat]! = a.cellNe[nodeId.toNat]! := hm1.cellNeEq nodeId.toNat hlt
    have k1_1 : a1.cellNw[nodeId.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hnw1]; exact Nat.lt_of_lt_of_le k1 hm1.cellCountLe)
    have k2_1 : a1.cellNe[nodeId.toNat]! < a1.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hne1]; exact Nat.lt_of_lt_of_le k2 hm1.cellCountLe)
    have h2 := centeredHorizontal_spec (wId := a1.cellNw[nodeId.toNat]!) (eId := a1.cellNe[nodeId.toNat]!) hv1
      (fun _ _ => by rw [hnw1, hne1, hm1.lvlEq k1, hm1.lvlEq k2, l1, l2])
    generalize a1.centeredHorizontal a1.cellNw[nodeId.toNat]! a1.cellNe[nodeId.toNat]! = p2 at h2 ⊢; rcases p2 with ⟨n01, a2⟩
    obtain ⟨hv2, hm2, r21, r22, hr2⟩ := h2
    have hm12 := hm1.trans hm2
    have hne2 : a2.cellNe[nodeId.toNat]! = a.cellNe[nodeId.toNat]! := hm12.cellNeEq nodeId.toNat hlt
    have k2_2 : a2.cellNe[nodeId.toNat]! < a2.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hne2]; exact Nat.lt_of_lt_of_le k2 hm12.cellCountLe)
    have h3 := centeredSubnode_spec (id := a2.cellNe[nodeId.toNat]!) hv2
    generalize a2.centeredSubnode a2.cellNe[nodeId.toNat]! = p3 at h3 ⊢; rcases p3 with ⟨n02, a3⟩
    obtain ⟨hv3, hm3, r31, r32, hr3⟩ := h3
    have hm13 := hm12.trans hm3
    have hnw3 : a3.cellNw[nodeId.toNat]! = a.cellNw[nodeId.toNat]! := hm13.cellNwEq nodeId.toNat hlt
    have hsw3 : a3.cellSw[nodeId.toNat]! = a.cellSw[nodeId.toNat]! := hm13.cellSwEq nodeId.toNat hlt
    have k1_3 : a3.cellNw[nodeId.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hnw3]; exact Nat.lt_of_lt_of_le k1 hm13.cellCountLe)
    have k3_3 : a3.cellSw[nodeId.toNat]! < a3.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hsw3]; exact Nat.lt_of_lt_of_le k3 hm13.cellCountLe)
    have h4 := centeredVertical_spec (nId := a3.cellNw[nodeId.toNat]!) (sId := a3.cellSw[nodeId.toNat]!) hv3
      (fun _ _ => by rw [hnw3, hsw3, hm13.lvlEq k1, hm13.lvlEq k3, l1, l3])
    generalize a3.centeredVertical a3.cellNw[nodeId.toNat]! a3.cellSw[nodeId.toNat]! = p4 at h4 ⊢; rcases p4 with ⟨n10, a4⟩
    obtain ⟨hv4, hm4, r41, r42, hr4⟩ := h4
    have hm14 := hm13.trans hm4
    have hid4 : nodeId < a4.cellCount := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm14.cellCountLe)
    have h5 := centeredSubSubnode_spec (id := nodeId) hv4 (fun _ => by rw [hm14.lvlEq hlt]; exact hne5)
    generalize a4.centeredSubSubnode nodeId = p5 at h5 ⊢; rcases p5 with ⟨n11, a5⟩
    obtain ⟨hv5, hm5, r51, r52, hr5⟩ := h5
    have hm15 := hm14.trans hm5
    have hne5' : a5.cellNe[nodeId.toNat]! = a.cellNe[nodeId.toNat]! := hm15.cellNeEq nodeId.toNat hlt
    have hse5' : a5.cellSe[nodeId.toNat]! = a.cellSe[nodeId.toNat]! := hm15.cellSeEq nodeId.toNat hlt
    have k2_5 : a5.cellNe[nodeId.toNat]! < a5.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hne5']; exact Nat.lt_of_lt_of_le k2 hm15.cellCountLe)
    have k4_5 : a5.cellSe[nodeId.toNat]! < a5.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hse5']; exact Nat.lt_of_lt_of_le k4 hm15.cellCountLe)
    have h6 := centeredVertical_spec (nId := a5.cellNe[nodeId.toNat]!) (sId := a5.cellSe[nodeId.toNat]!) hv5
      (fun _ _ => by rw [hne5', hse5', hm15.lvlEq k2, hm15.lvlEq k4, l2, l4])
    generalize a5.centeredVertical a5.cellNe[nodeId.toNat]! a5.cellSe[nodeId.toNat]! = p6 at h6 ⊢; rcases p6 with ⟨n12, a6⟩
    obtain ⟨hv6, hm6, r61, r62, hr6⟩ := h6
    have hm16 := hm15.trans hm6
    have hsw6 : a6.cellSw[nodeId.toNat]! = a.cellSw[nodeId.toNat]! := hm16.cellSwEq nodeId.toNat hlt
    have k3_6 : a6.cellSw[nodeId.toNat]! < a6.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hsw6]; exact Nat.lt_of_lt_of_le k3 hm16.cellCountLe)
    have h7 := centeredSubnode_spec (id := a6.cellSw[nodeId.toNat]!) hv6
    generalize a6.centeredSubnode a6.cellSw[nodeId.toNat]! = p7 at h7 ⊢; rcases p7 with ⟨n20, a7⟩
    obtain ⟨hv7, hm7, r71, r72, hr7⟩ := h7
    have hm17 := hm16.trans hm7
    have hsw7 : a7.cellSw[nodeId.toNat]! = a.cellSw[nodeId.toNat]! := hm17.cellSwEq nodeId.toNat hlt
    have hse7 : a7.cellSe[nodeId.toNat]! = a.cellSe[nodeId.toNat]! := hm17.cellSeEq nodeId.toNat hlt
    have k3_7 : a7.cellSw[nodeId.toNat]! < a7.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hsw7]; exact Nat.lt_of_lt_of_le k3 hm17.cellCountLe)
    have k4_7 : a7.cellSe[nodeId.toNat]! < a7.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hse7]; exact Nat.lt_of_lt_of_le k4 hm17.cellCountLe)
    have h8 := centeredHorizontal_spec (wId := a7.cellSw[nodeId.toNat]!) (eId := a7.cellSe[nodeId.toNat]!) hv7
      (fun _ _ => by rw [hsw7, hse7, hm17.lvlEq k3, hm17.lvlEq k4, l3, l4])
    generalize a7.centeredHorizontal a7.cellSw[nodeId.toNat]! a7.cellSe[nodeId.toNat]! = p8 at h8 ⊢; rcases p8 with ⟨n21, a8⟩
    obtain ⟨hv8, hm8, r81, r82, hr8⟩ := h8
    have hm18 := hm17.trans hm8
    have hse8 : a8.cellSe[nodeId.toNat]! = a.cellSe[nodeId.toNat]! := hm18.cellSeEq nodeId.toNat hlt
    have k4_8 : a8.cellSe[nodeId.toNat]! < a8.cellCount := UInt32.lt_iff_toNat_lt.mpr (by rw [hse8]; exact Nat.lt_of_lt_of_le k4 hm18.cellCountLe)
    have h9 := centeredSubnode_spec (id := a8.cellSe[nodeId.toNat]!) hv8
    generalize a8.centeredSubnode a8.cellSe[nodeId.toNat]! = p9 at h9 ⊢; rcases p9 with ⟨n22, a9⟩
    obtain ⟨hv9, hm9, r91, r92, hr9⟩ := h9
    have hm19 := hm18.trans hm9
    have hl9 : a9.cellLevel[nodeId.toNat]! = a.cellLevel[nodeId.toNat]! := hm19.cellLevelEq nodeId.toNat hlt
    have r9_1 : a9.remapL4 = a.remapL4 :=
      r91.trans (r81.trans (r71.trans (r61.trans (r51.trans (r41.trans (r31.trans (r21.trans r11)))))))
    have r9_2 : a9.remapCell = a.remapCell :=
      r92.trans (r82.trans (r72.trans (r62.trans (r52.trans (r42.trans (r32.trans (r22.trans r12)))))))
    have hov_chain : a9.overflow = 0 →
        a1.overflow = 0 ∧ a2.overflow = 0 ∧ a3.overflow = 0 ∧ a4.overflow = 0 ∧
        a5.overflow = 0 ∧ a6.overflow = 0 ∧ a7.overflow = 0 ∧ a8.overflow = 0 := by
      intro h9o
      have h8o := hm9.overflowZero h9o; have h7o := hm8.overflowZero h8o
      have h6o := hm7.overflowZero h7o; have h5o := hm6.overflowZero h6o
      have h4o := hm5.overflowZero h5o; have h3o := hm4.overflowZero h4o
      have h2o := hm3.overflowZero h3o; have h1o := hm2.overflowZero h2o
      exact ⟨h1o, h2o, h3o, h4o, h5o, h6o, h7o, h8o⟩
    have piece_ok : ∀ {b : Algorithm.FlatHashLifeArena}, ArenaCellMono a9 b → b.overflow = 0 → a9.overflow = 0 →
        if a.cellLevel[nodeId.toNat]! = 6 then
          n00 < b.l4Count ∧ n01 < b.l4Count ∧ n02 < b.l4Count ∧
          n10 < b.l4Count ∧ n11 < b.l4Count ∧ n12 < b.l4Count ∧
          n20 < b.l4Count ∧ n21 < b.l4Count ∧ n22 < b.l4Count
        else
          n00 < b.cellCount ∧ n01 < b.cellCount ∧ n02 < b.cellCount ∧
          n10 < b.cellCount ∧ n11 < b.cellCount ∧ n12 < b.cellCount ∧
          n20 < b.cellCount ∧ n21 < b.cellCount ∧ n22 < b.cellCount ∧
          b.cellLevel[n00.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n01.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n02.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n10.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n11.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n12.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n20.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n21.toNat]! = a.cellLevel[nodeId.toNat]! - 2 ∧
          b.cellLevel[n22.toNat]! = a.cellLevel[nodeId.toNat]! - 2 := by
      intro b hmb _ h9o
      obtain ⟨h1o, h2o, h3o, h4o, h5o, h6o, h7o, h8o⟩ := hov_chain h9o
      have p00 := hr1 k1 h1o; have p01 := hr2 k1_1 k2_1 h2o; have p02 := hr3 k2_2 h3o
      have p10 := hr4 k1_3 k3_3 h4o; have p11 := hr5 hid4 h5o; have p12 := hr6 k2_5 k4_5 h6o
      have p20 := hr7 k3_6 h7o; have p21 := hr8 k3_7 k4_7 h8o; have p22 := hr9 k4_8 h9o
      rw [hnw1, hm1.lvlEq k1, l1] at p01
      rw [hne2, hm12.lvlEq k2, l2] at p02
      rw [hnw3, hm13.lvlEq k1, l1] at p10
      rw [hm14.lvlEq hlt] at p11
      rw [hne5', hm15.lvlEq k2, l2] at p12
      rw [hsw6, hm16.lvlEq k3, l3] at p20
      rw [hsw7, hm17.lvlEq k3, l3] at p21
      rw [hse8, hm18.lvlEq k4, l4] at p22
      rw [l1] at p00
      have m1b := (((((((hm2.trans hm3).trans hm4).trans hm5).trans hm6).trans hm7).trans hm8).trans hm9).trans hmb
      have m2b := ((((((hm3.trans hm4).trans hm5).trans hm6).trans hm7).trans hm8).trans hm9).trans hmb
      have m3b := (((((hm4.trans hm5).trans hm6).trans hm7).trans hm8).trans hm9).trans hmb
      have m4b := ((((hm5.trans hm6).trans hm7).trans hm8).trans hm9).trans hmb
      have m5b := (((hm6.trans hm7).trans hm8).trans hm9).trans hmb
      have m6b := ((hm7.trans hm8).trans hm9).trans hmb
      have m7b := (hm8.trans hm9).trans hmb
      have m8b := hm9.trans hmb
      by_cases h6 : a.cellLevel[nodeId.toNat]! = 6
      · have hs5 : a.cellLevel[nodeId.toNat]! - 1 = 5 := (lvl_sub1_eq5_iff hge5 hne5).mpr h6
        simp only [hs5, ↓reduceIte] at p00 p01 p02 p10 p12 p20 p21 p22
        simp only [h6, ↓reduceIte] at p11 ⊢
        exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p00 m1b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p01 m2b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p02 m3b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p10 m4b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p11 m5b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p12 m6b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p20 m7b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p21 m8b.l4CountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p22 hmb.l4CountLe)⟩
      · have hsne5 : a.cellLevel[nodeId.toNat]! - 1 ≠ 5 := fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
        have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
        simp only [hsne5, ↓reduceIte] at p00 p01 p02 p10 p12 p20 p21 p22
        simp only [h6, ↓reduceIte] at p11 ⊢
        exact ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p00.1 m1b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p01.1 m2b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p02.1 m3b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p10.1 m4b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p11.1 m5b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p12.1 m6b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p20.1 m7b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p21.1 m8b.cellCountLe),
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le p22.1 hmb.cellCountLe),
          by rw [m1b.lvlEq p00.1, p00.2, hsub11],
          by rw [m2b.lvlEq p01.1, p01.2, hsub11],
          by rw [m3b.lvlEq p02.1, p02.2, hsub11],
          by rw [m4b.lvlEq p10.1, p10.2, hsub11],
          by rw [m5b.lvlEq p11.1, p11.2],
          by rw [m6b.lvlEq p12.1, p12.2, hsub11],
          by rw [m7b.lvlEq p20.1, p20.2, hsub11],
          by rw [m8b.lvlEq p21.1, p21.2, hsub11],
          by rw [hmb.lvlEq p22.1, p22.2, hsub11]⟩
    dsimp only; rw [hl9]
    have hb1 := internQuadrant_spec (p1 := n00) (p2 := n01) (p3 := n10) (p4 := n11)
      hv9 hge5 hne5 (fun h9o => by
        have hp := piece_ok (ArenaCellMono.refl a9) h9o h9o
        by_cases h6 : a.cellLevel[nodeId.toNat]! = 6 <;> simp only [h6, ↓reduceIte] at hp ⊢
        · exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩
        · exact ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    generalize a9.internCellNode (a.cellLevel[nodeId.toNat]! - 1) n00 n01 n10 n11 = pb1 at hb1 ⊢; rcases pb1 with ⟨q_nw, b1⟩
    obtain ⟨hvb1, hmb1, rb11, rb12, hqb1⟩ := hb1
    have hb2 := internQuadrant_spec (p1 := n01) (p2 := n02) (p3 := n11) (p4 := n12)
      hvb1 hge5 hne5 (fun hb1o => by
        have h9o := hmb1.overflowZero hb1o
        have hp := piece_ok hmb1 hb1o h9o
        by_cases h6 : a.cellLevel[nodeId.toNat]! = 6 <;> simp only [h6, ↓reduceIte] at hp ⊢
        · exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
        · exact ⟨hp.2.1, hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    generalize b1.internCellNode (a.cellLevel[nodeId.toNat]! - 1) n01 n02 n11 n12 = pb2 at hb2 ⊢; rcases pb2 with ⟨q_ne, b2⟩
    obtain ⟨hvb2, hmb2, rb21, rb22, hqb2⟩ := hb2
    have hmb12 := hmb1.trans hmb2
    have hb3 := internQuadrant_spec (p1 := n10) (p2 := n11) (p3 := n20) (p4 := n21)
      hvb2 hge5 hne5 (fun hb2o => by
        have h9o := hmb12.overflowZero hb2o
        have hp := piece_ok hmb12 hb2o h9o
        by_cases h6 : a.cellLevel[nodeId.toNat]! = 6 <;> simp only [h6, ↓reduceIte] at hp ⊢
        · exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
        · exact ⟨hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    generalize b2.internCellNode (a.cellLevel[nodeId.toNat]! - 1) n10 n11 n20 n21 = pb3 at hb3 ⊢; rcases pb3 with ⟨q_sw, b3⟩
    obtain ⟨hvb3, hmb3, rb31, rb32, hqb3⟩ := hb3
    have hmb13 := hmb12.trans hmb3
    have hb4 := internQuadrant_spec (p1 := n11) (p2 := n12) (p3 := n21) (p4 := n22)
      hvb3 hge5 hne5 (fun hb3o => by
        have h9o := hmb13.overflowZero hb3o
        have hp := piece_ok hmb13 hb3o h9o
        by_cases h6 : a.cellLevel[nodeId.toNat]! = 6 <;> simp only [h6, ↓reduceIte] at hp ⊢
        · exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2⟩
        · exact ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
    generalize b3.internCellNode (a.cellLevel[nodeId.toNat]! - 1) n11 n12 n21 n22 = pb4 at hb4 ⊢; rcases pb4 with ⟨q_se, b4⟩
    obtain ⟨hvb4, hmb4, rb41, rb42, hqb4⟩ := hb4
    have hmb14 := hmb13.trans hmb4
    have hm_all := hm19.trans hmb14
    have rb4_1 : b4.remapL4 = a.remapL4 := rb41.trans (rb31.trans (rb21.trans (rb11.trans r9_1)))
    have rb4_2 : b4.remapCell = a.remapCell := rb42.trans (rb32.trans (rb22.trans (rb12.trans r9_2)))
    dsimp only
    split
    · rename_i hov4
      unfold ExpandFramePost
      refine ⟨hvb4, hm_all, by rw [rb4_1], rb4_2, fun _ _ _ _ _ => by rw [rb4_1], fun _ => rb4_1, fun _ h0 => ?_⟩
      simp [h0] at hov4
    · rename_i hov4
      have hb4o : b4.overflow = 0 := Classical.byContradiction fun h => hov4 (bne_iff_ne.mpr h)
      have hb3o := hmb4.overflowZero hb4o
      have hb2o := hmb3.overflowZero hb3o
      have hb1o := hmb2.overflowZero hb2o
      have hq1 := hqb1 hb1o; have hq2 := hqb2 hb2o; have hq3 := hqb3 hb3o; have hq4 := hqb4 hb4o
      have hmb24 := (hmb2.trans hmb3).trans hmb4
      have hmb34 := hmb3.trans hmb4
      exact expandFrame_write_post hvb4 hm_all rb4_1 rb4_2 hb4o hbase
        ⟨UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hq1.1 hmb24.cellCountLe),
         by rw [hmb24.lvlEq hq1.1, hq1.2],
         UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hq2.1 hmb34.cellCountLe),
         by rw [hmb34.lvlEq hq2.1, hq2.2],
         UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hq3.1 hmb4.cellCountLe),
         by rw [hmb4.lvlEq hq3.1, hq3.2],
         hq4.1, hq4.2⟩

theorem arenaFrameOk_of_mono {a b : Algorithm.FlatHashLifeArena} {f : Nat}
    (hm : ArenaCellMono a b)
    (hrm : b.remapL4[f * 5]! = a.remapL4[f * 5]! ∧
           b.remapL4[f * 5 + 1]! = a.remapL4[f * 5 + 1]! ∧
           b.remapL4[f * 5 + 2]! = a.remapL4[f * 5 + 2]! ∧
           b.remapL4[f * 5 + 3]! = a.remapL4[f * 5 + 3]! ∧
           b.remapL4[f * 5 + 4]! = a.remapL4[f * 5 + 4]!)
    (hok : arenaFrameOk a f = true) :
    arenaFrameOk b f = true := by
  unfold arenaFrameOk at hok ⊢
  dsimp only at hok ⊢
  rw [hrm.1, hrm.2.1, hrm.2.2.1, hrm.2.2.2.1, hrm.2.2.2.2]
  by_cases hunc : a.remapL4[f * 5 + 1]! = Algorithm.UNCOMPUTED
  · simp [hunc]
  · have huncb : (a.remapL4[f * 5 + 1]! == Algorithm.UNCOMPUTED) = false := beq_false_of_ne hunc
    simp only [huncb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hok ⊢
    rcases hok with ⟨hlta, hrest⟩
    have hltb : a.remapL4[f * 5]! < b.cellCount :=
      UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlta hm.cellCountLe)
    refine ⟨hltb, ?_⟩
    have hceq : b.cellLevel[a.remapL4[f * 5]!.toNat]! = a.cellLevel[a.remapL4[f * 5]!.toNat]! :=
      hm.cellLevelEq _ hlta
    rw [hceq]
    by_cases hl5 : a.cellLevel[a.remapL4[f * 5]!.toNat]! ≤ 5
    · simp [hl5]
    · simp only [hl5, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq, UInt32.lt_iff_toNat_lt] at hrest ⊢
      rcases hrest with ⟨⟨⟨⟨⟨⟨⟨q1, l1⟩, q2⟩, l2⟩, q3⟩, l3⟩, q4⟩, l4⟩
      exact ⟨⟨⟨⟨⟨⟨⟨Nat.lt_of_lt_of_le q1 hm.cellCountLe, by rw [hm.cellLevelEq _ q1]; exact l1⟩,
        Nat.lt_of_lt_of_le q2 hm.cellCountLe⟩, by rw [hm.cellLevelEq _ q2]; exact l2⟩,
        Nat.lt_of_lt_of_le q3 hm.cellCountLe⟩, by rw [hm.cellLevelEq _ q3]; exact l3⟩,
        Nat.lt_of_lt_of_le q4 hm.cellCountLe⟩, by rw [hm.cellLevelEq _ q4]; exact l4⟩

theorem arenaStepSerialLoopOk_init {a : Algorithm.FlatHashLifeArena} {nodeId stackLimit : UInt32}
    (hv : arenaValidGraph a = true)
    (hrm31 : a.remapL4.size < 2147483648)
    (hlim : stackLimit.toNat * 5 ≤ a.remapL4.size)
    (hpos : 1 ≤ stackLimit.toNat) :
    arenaStepSerialLoopOk ((a.setRemapL4 0 nodeId).setRemapL4 1 Algorithm.UNCOMPUTED) 1 stackLimit = true := by
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff,
    Algorithm.FlatHashLifeArena.setRemapL4, Array.size_set!]
  refine ⟨⟨⟨⟨hv, hlim⟩, by omega⟩, hpos⟩, fun f hf => ?_⟩
  have hf0 : f = 0 := by
    change f < 1 at hf; omega
  subst hf0
  unfold arenaFrameOk
  have h1lt : 1 < (a.remapL4.set! 0 nodeId).size := by simp; omega
  dsimp only
  simp only [UInt32.toNat_zero, UInt32.toNat_one]
  rw [show (0 : Nat) * 5 + 1 = 1 from rfl, array_getElem!_set!_eq _ _ _ h1lt]
  simp

theorem arenaStepSerialLoopOk_pop {a : Algorithm.FlatHashLifeArena} {sp stackLimit : UInt32}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) (hsp : sp ≠ 0) :
    arenaStepSerialLoopOk a (sp - 1) stackLimit = true := by
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff] at hok ⊢
  rcases hok with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hall⟩
  have hsp1 : (sp - 1).toNat = sp.toNat - 1 := by
    have hpos : 1 ≤ sp.toNat := by
      have : sp.toNat ≠ 0 := fun h => hsp (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)); omega
    rw [ui32_sub1_toNat hpos]
  exact ⟨⟨⟨⟨hv, h1⟩, h2⟩, by omega⟩, fun f hf => hall f (by omega)⟩

theorem arenaStepSerialLoopOk_zero {a : Algorithm.FlatHashLifeArena} {sp stackLimit : UInt32}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) :
    arenaStepSerialLoopOk a 0 stackLimit = true := by
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff] at hok ⊢
  exact ⟨⟨⟨⟨hok.1.1.1.1, hok.1.1.1.2⟩, hok.1.1.2⟩, Nat.zero_le _⟩, fun f hf => by simp at hf⟩

theorem arenaStepSerialLoopOk_stepLevel5 {a : Algorithm.FlatHashLifeArena} {sp stackLimit nodeId : UInt32}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) (hsp : sp ≠ 0)
    (hlvl : nodeId < a.cellCount → a.cellLevel[nodeId.toNat]! = 5) :
    arenaStepSerialLoopOk (a.stepLevel5 nodeId).2 (sp - 1) stackLimit = true := by
  have hpop := arenaStepSerialLoopOk_pop hok hsp
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff] at hpop ⊢
  rcases hpop with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hall⟩
  have hspec := stepLevel5_spec hv hlvl
  generalize a.stepLevel5 nodeId = p at hspec ⊢; rcases p with ⟨_, a'⟩
  obtain ⟨hv', hm, hrm, _⟩ := hspec
  refine ⟨⟨⟨⟨hv', by rw [hrm]; exact h1⟩, h2⟩, h3⟩, fun f hf => ?_⟩
  exact arenaFrameOk_of_mono hm (by rw [hrm]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (hall f hf)

theorem arenaStepSerialLoopOk_expandFrameIfNeeded {a : Algorithm.FlatHashLifeArena} {sp stackLimit : UInt32}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) (hsp : sp ≠ 0)
    (hlt : a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! < a.cellCount)
    (hlvl : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! ≠ 5) :
    let base := (sp - 1) * Algorithm.stepFrameWidth
    let nodeId := a.remapL4[base.toNat]!
    let a4 := a.expandFrameIfNeeded nodeId base
    arenaStepSerialLoopOk a4 sp stackLimit = true ∧
    a4.remapL4[base.toNat]! = nodeId ∧
    ArenaCellMono a a4 ∧
    (a4.overflow = 0 →
      let lvl := a.cellLevel[nodeId.toNat]!
      let q1 := a4.remapL4[(base + 1).toNat]!
      let q2 := a4.remapL4[(base + 2).toNat]!
      let q3 := a4.remapL4[(base + 3).toNat]!
      let q4 := a4.remapL4[(base + 4).toNat]!
      q1 < a4.cellCount ∧ a4.cellLevel[q1.toNat]! = lvl - 1 ∧
      q2 < a4.cellCount ∧ a4.cellLevel[q2.toNat]! = lvl - 1 ∧
      q3 < a4.cellCount ∧ a4.cellLevel[q3.toNat]! = lvl - 1 ∧
      q4 < a4.cellCount ∧ a4.cellLevel[q4.toNat]! = lvl - 1) := by
  have hok' := hok
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff] at hok'
  rcases hok' with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hall⟩
  have hsp_pos : 1 ≤ sp.toNat := by
    have : sp.toNat ≠ 0 := fun h => hsp (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)); omega
  have hsp1 : (sp - 1).toNat = sp.toNat - 1 := by
    rw [ui32_sub1_toNat hsp_pos]
  have hbase_nat : ((sp - 1) * Algorithm.stepFrameWidth).toNat = (sp.toNat - 1) * 5 := by
    rw [Algorithm.stepFrameWidth, UInt32.toNat_mul, hsp1]
    change ((sp.toNat - 1) * 5) % 4294967296 = (sp.toNat - 1) * 5; omega
  have hb1 : (((sp - 1) * Algorithm.stepFrameWidth) + 1).toNat = (sp.toNat - 1) * 5 + 1 := by
    rw [UInt32.toNat_add, hbase_nat]; simp only [UInt32.toNat_one]; omega
  have hb2 : (((sp - 1) * Algorithm.stepFrameWidth) + 2).toNat = (sp.toNat - 1) * 5 + 2 := by
    rw [UInt32.toNat_add, hbase_nat]; change ((sp.toNat - 1) * 5 + 2) % 4294967296 = _; omega
  have hb3 : (((sp - 1) * Algorithm.stepFrameWidth) + 3).toNat = (sp.toNat - 1) * 5 + 3 := by
    rw [UInt32.toNat_add, hbase_nat]; change ((sp.toNat - 1) * 5 + 3) % 4294967296 = _; omega
  have hb4 : (((sp - 1) * Algorithm.stepFrameWidth) + 4).toNat = (sp.toNat - 1) * 5 + 4 := by
    rw [UInt32.toNat_add, hbase_nat]; change ((sp.toNat - 1) * 5 + 4) % 4294967296 = _; omega
  have hbase_ok : arenaFrameBaseOk a ((sp - 1) * Algorithm.stepFrameWidth) = true := by
    simp only [arenaFrameBaseOk, Bool.and_eq_true, decide_eq_true_eq, hb1, hb2, hb3, hb4]; omega
  unfold Algorithm.FlatHashLifeArena.expandFrameIfNeeded
  dsimp +zetaHave only
  split
  · rename_i hunc
    have ⟨hv', hm, hsz, _, hrm_ne, hrm_ov, hq⟩ := expandFrame_spec
      (nodeId := a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!)
      hv (fun _ => hlvl) hbase_ok
    have hbase_eq : (a.expandFrame a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! =
        a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! :=
      hrm_ne _ (by omega) (by omega) (by omega) (by omega)
    refine ⟨?_, hbase_eq, hm, hq hlt⟩
    simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff]
    refine ⟨⟨⟨⟨hv', by rw [hsz]; exact h1⟩, h2⟩, h3⟩, fun f hf => ?_⟩
    by_cases hfeq : f = sp.toNat - 1
    · subst hfeq
      unfold arenaFrameOk
      by_cases hov : (a.expandFrame a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).overflow = 0
      · have hq' := hq hlt hov
        have hn_lt : a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! <
            (a.expandFrame a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).cellCount :=
          UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm.cellCountLe)
        have hnlvl : (a.expandFrame a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! =
            a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! := hm.cellLevelEq _ hlt
        dsimp only
        rw [← hb1, ← hb2, ← hb3, ← hb4, ← hbase_nat, hbase_eq]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        right
        refine ⟨hn_lt, Or.inr ?_⟩
        rw [hnlvl]
        exact ⟨⟨⟨⟨⟨⟨⟨hq'.1, hq'.2.1⟩, hq'.2.2.1⟩, hq'.2.2.2.1⟩, hq'.2.2.2.2.1⟩, hq'.2.2.2.2.2.1⟩,
          hq'.2.2.2.2.2.2.1⟩, hq'.2.2.2.2.2.2.2⟩
      · have hrm_eq : (a.expandFrame a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).remapL4 = a.remapL4 :=
          hrm_ov hov
        dsimp only
        rw [hrm_eq, ← hb1, beq_iff_eq.mp hunc]
        simp
    · exact arenaFrameOk_of_mono hm
        ⟨hrm_ne _ (by omega) (by omega) (by omega) (by omega),
         hrm_ne _ (by omega) (by omega) (by omega) (by omega),
         hrm_ne _ (by omega) (by omega) (by omega) (by omega),
         hrm_ne _ (by omega) (by omega) (by omega) (by omega),
         hrm_ne _ (by omega) (by omega) (by omega) (by omega)⟩ (hall f hf)
  · rename_i hnotunc
    refine ⟨hok, rfl, ArenaCellMono.refl a, fun _ => ?_⟩
    have hf := hall (sp.toNat - 1) (by omega)
    unfold arenaFrameOk at hf; dsimp only at hf
    rw [← hb1, ← hb2, ← hb3, ← hb4, ← hbase_nat] at hf
    have huncf : (a.remapL4[((sp - 1) * Algorithm.stepFrameWidth + 1).toNat]! == Algorithm.UNCOMPUTED) = false := by
      cases h : (a.remapL4[((sp - 1) * Algorithm.stepFrameWidth + 1).toNat]! == Algorithm.UNCOMPUTED)
      · rfl
      · exact absurd h hnotunc
    have hge5 := (arenaValidGraph_node_kids hv hlt).1
    have hgt5 : ¬ (a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! ≤ 5) := by
      intro hle; apply hlvl
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.le_antisymm hle hge5))
    simp only [huncf, Bool.false_or, hlt, decide_true, Bool.true_and, hgt5, decide_false,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    rcases hf with ⟨⟨⟨⟨⟨⟨⟨q1, l1⟩, q2⟩, l2⟩, q3⟩, l3⟩, q4⟩, l4⟩
    exact ⟨q1, l1, q2, l2, q3, l3, q4, l4⟩

theorem arenaStepSerialLoopOk_push {a : Algorithm.FlatHashLifeArena} {sp stackLimit child : UInt32}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) (hlt : sp < stackLimit) :
    let top := sp * Algorithm.stepFrameWidth
    arenaStepSerialLoopOk ((a.setRemapL4 top child).setRemapL4 (top + 1) Algorithm.UNCOMPUTED) (sp + 1) stackLimit = true := by
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff,
    Algorithm.FlatHashLifeArena.setRemapL4, Array.size_set!] at hok ⊢
  rcases hok with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hall⟩
  have hsp_lt : sp.toNat < stackLimit.toNat := hlt
  have hsp1 : (sp + 1).toNat = sp.toNat + 1 := ui32_add1_lt_of_lt hlt
  have htop : (sp * Algorithm.stepFrameWidth).toNat = sp.toNat * 5 := by
    rw [Algorithm.stepFrameWidth, UInt32.toNat_mul]
    change (sp.toNat * 5) % 4294967296 = sp.toNat * 5; omega
  have htop1 : (sp * Algorithm.stepFrameWidth + 1).toNat = sp.toNat * 5 + 1 := by
    rw [UInt32.toNat_add, htop]; simp only [UInt32.toNat_one]; omega
  refine ⟨⟨⟨⟨hv, h1⟩, h2⟩, by omega⟩, fun f hf => ?_⟩
  by_cases hfeq : f = sp.toNat
  · subst hfeq
    unfold arenaFrameOk
    have hlt1 : sp.toNat * 5 + 1 < (a.remapL4.set! (sp * Algorithm.stepFrameWidth).toNat child).size := by
      simp; omega
    dsimp only
    rw [← htop1, array_getElem!_set!_eq _ _ _ (by rw [htop1]; exact hlt1)]
    simp
  · have hflt : f < sp.toNat := by omega
    have hrm : ∀ k : Nat, k < 5 →
        ((a.remapL4.set! (sp * Algorithm.stepFrameWidth).toNat child).set!
          (sp * Algorithm.stepFrameWidth + 1).toNat Algorithm.UNCOMPUTED)[f * 5 + k]! =
        a.remapL4[f * 5 + k]! := by
      intro k hk
      rw [array_getElem!_set!_ne _ _ _ _ (by omega), array_getElem!_set!_ne _ _ _ _ (by omega)]
    have hmono : ArenaCellMono a ((a.setRemapL4 (sp * Algorithm.stepFrameWidth) child).setRemapL4
        (sp * Algorithm.stepFrameWidth + 1) Algorithm.UNCOMPUTED) :=
      ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩
    exact arenaFrameOk_of_mono hmono
      ⟨by simpa using hrm 0 (by omega), hrm 1 (by omega), hrm 2 (by omega), hrm 3 (by omega), hrm 4 (by omega)⟩
      (hall f hflt)

theorem arenaStepSerialLoopOk_combineQuadrants {a : Algorithm.FlatHashLifeArena}
    {sp stackLimit nodeId r_nw r_ne r_sw r_se : UInt32} {lvl : UInt8}
    (hok : arenaStepSerialLoopOk a sp stackLimit = true) (hsp : sp ≠ 0)
    (hnode : nodeId < a.cellCount) (hlvl : a.cellLevel[nodeId.toNat]! = lvl)
    (hge5 : 5 ≤ lvl) (hne5 : lvl ≠ 5)
    (hr : if lvl = 6 then r_nw < a.l4Count ∧ r_ne < a.l4Count ∧ r_sw < a.l4Count ∧ r_se < a.l4Count
          else r_nw < a.cellCount ∧ r_ne < a.cellCount ∧ r_sw < a.cellCount ∧ r_se < a.cellCount ∧
               a.cellLevel[r_nw.toNat]! = lvl - 2 ∧ a.cellLevel[r_ne.toNat]! = lvl - 2 ∧
               a.cellLevel[r_sw.toNat]! = lvl - 2 ∧ a.cellLevel[r_se.toNat]! = lvl - 2) :
    arenaStepSerialLoopOk (a.combineQuadrants nodeId lvl r_nw r_ne r_sw r_se).2 (sp - 1) stackLimit = true := by
  have hpop := arenaStepSerialLoopOk_pop hok hsp
  simp only [arenaStepSerialLoopOk, Bool.and_eq_true, decide_eq_true_eq, natAll_true_iff] at hpop ⊢
  rcases hpop with ⟨⟨⟨⟨hv, h1⟩, h2⟩, h3⟩, hall⟩
  unfold Algorithm.FlatHashLifeArena.combineQuadrants; dsimp only
  have hint := internQuadrant_spec (p1 := r_nw) (p2 := r_ne) (p3 := r_sw) (p4 := r_se) hv hge5 hne5 (fun _ => hr)
  generalize a.internCellNode (lvl - 1) r_nw r_ne r_sw r_se = p1 at hint ⊢; rcases p1 with ⟨resId, a1⟩
  obtain ⟨hv1, hm1, r11, _, hres1⟩ := hint
  dsimp only
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    have ⟨hr_lt, hr_lvl⟩ := hres1 hcond.1
    have hv2 : arenaValidGraph (a1.setCellStepRes nodeId resId) = true :=
      arenaValidGraph_setCellStepRes hv1 (fun _ => by
        rw [hm1.cellLevelEq nodeId.toNat hnode, hlvl]
        simp only [hne5, ↓reduceIte]
        exact Or.inr ⟨hr_lt, hr_lvl⟩)
    have hm2 : ArenaCellMono a (a1.setCellStepRes nodeId resId) :=
      hm1.trans ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩
    refine ⟨⟨⟨⟨hv2, by dsimp only [Algorithm.FlatHashLifeArena.setCellStepRes]; rw [r11]; exact h1⟩, h2⟩, h3⟩, fun f hf => ?_⟩
    exact arenaFrameOk_of_mono hm2 (by dsimp only [Algorithm.FlatHashLifeArena.setCellStepRes]; rw [r11]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (hall f hf)
  · refine ⟨⟨⟨⟨hv1, by rw [r11]; exact h1⟩, h2⟩, h3⟩, fun f hf => ?_⟩
    exact arenaFrameOk_of_mono hm1 (by rw [r11]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩) (hall f hf)

theorem arenaValidGraph_stepCellSerialLoop {a : Algorithm.FlatHashLifeArena} {sp limit fuel : UInt32}
    (hok : arenaStepSerialLoopOk a sp limit = true) :
    arenaValidGraph (a.stepCellSerialLoop sp limit fuel) = true := by
  induction hfn : fuel.toNat generalizing a sp fuel with
  | zero =>
    have hf0 : fuel = 0 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hfn)
    rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]; simp only [hf0, ↓reduceDIte]
    simp only [arenaStepSerialLoopOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
  | succ m ih =>
    have hf0 : fuel ≠ 0 := by intro h; subst h; simp at hfn
    have hsub : (fuel - 1).toNat = m := by
      rw [ui32_sub1_toNat (by omega)]; omega
    rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]; dsimp only
    simp only [hf0, ↓reduceDIte]
    by_cases hstop : (sp == 0 || a.overflow != 0) = true
    · simp only [hstop, ↓reduceIte]
      simp only [arenaStepSerialLoopOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte]
      have hsp0 : sp ≠ 0 := by intro h; subst h; simp at hstop
      have hv : arenaValidGraph a = true := by
        simp only [arenaStepSerialLoopOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1
      split
      · exact ih (arenaStepSerialLoopOk_pop hok hsp0) hsub
      · rename_i hge
        have hlt : a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! < a.cellCount :=
          UInt32.lt_iff_toNat_lt.mpr (by have : ¬(a.cellCount.toNat ≤ a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat) := hge; omega)
        split
        · exact ih (arenaStepSerialLoopOk_pop hok hsp0) hsub
        · split
          · rename_i hle5
            have hge5 := (arenaValidGraph_node_kids hv hlt).1
            have heq5 : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! = 5 :=
              UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.le_antisymm hle5 hge5))
            exact ih (arenaStepSerialLoopOk_stepLevel5 hok hsp0 (fun _ => heq5)) hsub
          · rename_i hle5
            have hne5 : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! ≠ 5 := by
              intro h; exact hle5 (by rw [h]; exact Nat.le_refl _)
            have ⟨hok4, hbase4, hm4, hq4⟩ := arenaStepSerialLoopOk_expandFrameIfNeeded hok hsp0 hlt hne5
            split
            · exact ih (arenaStepSerialLoopOk_zero hok4) hsub
            · rename_i hov4
              have hov40 : (a.expandFrameIfNeeded a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).overflow = 0 :=
                Classical.byContradiction fun h => hov4 (bne_iff_ne.mpr h)
              split
              · split
                · exact ih (arenaStepSerialLoopOk_zero hok4) hsub
                · rename_i hge_lim
                  have hlt_lim : sp < limit := UInt32.lt_iff_toNat_lt.mpr (by have : ¬(limit.toNat ≤ sp.toNat) := hge_lim; omega)
                  exact ih (arenaStepSerialLoopOk_push hok4 hlt_lim) hsub
              · rename_i hnotunc
                simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hnotunc
                obtain ⟨q1lt, q1l, q2lt, q2l, q3lt, q3l, q4lt, q4l⟩ := hq4 hov40
                have hv4 : arenaValidGraph (a.expandFrameIfNeeded a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)) = true := by
                  simp only [arenaStepSerialLoopOk, Bool.and_eq_true] at hok4; exact hok4.1.1.1.1
                have hge5 := (arenaValidGraph_node_kids hv hlt).1
                have hnode4 : a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! <
                    (a.expandFrameIfNeeded a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]! ((sp - 1) * Algorithm.stepFrameWidth)).cellCount :=
                  UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_lt_of_le hlt hm4.cellCountLe)
                have hnlvl4 := hm4.lvlEq hlt
                have k1 := arenaValidGraph_node_kids hv4 q1lt
                have k2 := arenaValidGraph_node_kids hv4 q2lt
                have k3 := arenaValidGraph_node_kids hv4 q3lt
                have k4 := arenaValidGraph_node_kids hv4 q4lt
                refine ih (arenaStepSerialLoopOk_combineQuadrants hok4 hsp0 hnode4 hnlvl4 hge5 hne5 ?_) hsub
                rw [getCellStepRes_eq_of_lt q1lt, getCellStepRes_eq_of_lt q2lt,
                    getCellStepRes_eq_of_lt q3lt, getCellStepRes_eq_of_lt q4lt] at hnotunc ⊢
                rcases hnotunc with ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩
                by_cases h6 : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! = 6
                · have hs5 : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! - 1 = 5 :=
                    (lvl_sub1_eq5_iff hge5 hne5).mpr h6
                  simp only [h6, ↓reduceIte]
                  exact ⟨(k1.2.1 (q1l.trans hs5)).2.2.2.2.resolve_left hu1,
                         (k2.2.1 (q2l.trans hs5)).2.2.2.2.resolve_left hu2,
                         (k3.2.1 (q3l.trans hs5)).2.2.2.2.resolve_left hu3,
                         (k4.2.1 (q4l.trans hs5)).2.2.2.2.resolve_left hu4⟩
                · have hsne5 : a.cellLevel[a.remapL4[((sp - 1) * Algorithm.stepFrameWidth).toNat]!.toNat]! - 1 ≠ 5 :=
                    fun hs => h6 ((lvl_sub1_eq5_iff hge5 hne5).mp hs)
                  have hsub11 := lvl_sub1_sub1 hge5 hne5 h6
                  simp only [h6, ↓reduceIte]
                  have r1 := (k1.2.2 (by rw [q1l]; exact hsne5)).2.2.2.2.2.2.2.2.resolve_left hu1
                  have r2 := (k2.2.2 (by rw [q2l]; exact hsne5)).2.2.2.2.2.2.2.2.resolve_left hu2
                  have r3 := (k3.2.2 (by rw [q3l]; exact hsne5)).2.2.2.2.2.2.2.2.resolve_left hu3
                  have r4 := (k4.2.2 (by rw [q4l]; exact hsne5)).2.2.2.2.2.2.2.2.resolve_left hu4
                  exact ⟨r1.1, r2.1, r3.1, r4.1,
                    by rw [r1.2, q1l, hsub11], by rw [r2.2, q2l, hsub11],
                    by rw [r3.2, q3l, hsub11], by rw [r4.2, q4l, hsub11]⟩

/-! ### Copy & InitRemap preservation lemmas -/

theorem arenaL4TableOk_initRemapL4Loop {a : Algorithm.FlatHashLifeArena} {i limit : UInt32}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.initRemapL4Loop i limit) = true := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop; simp [hge, h]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      exact ih (arenaL4TableOk_setRemapL4 h) hnext
    · simp [hlt, h]

theorem arenaCellTableOk_initRemapL4Loop {a : Algorithm.FlatHashLifeArena} {i limit : UInt32}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.initRemapL4Loop i limit) = true := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop; simp [hge, h]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      exact ih (arenaCellTableOk_setRemapL4 h) hnext
    · simp [hlt, h]

theorem initRemapL4Loop_remap_size (a : Algorithm.FlatHashLifeArena) (i limit : UInt32) :
    (a.initRemapL4Loop i limit).remapL4.size = a.remapL4.size ∧
    (a.initRemapL4Loop i limit).remapCell.size = a.remapCell.size := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop; simp [hge]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapL4Loop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      simpa [Algorithm.FlatHashLifeArena.setRemapL4, Array.size_set!] using
        ih (a.setRemapL4 i (if i == 0 then 0 else Algorithm.UNCOMPUTED)) (i + 1) hnext
    · simp [hlt]

theorem arenaL4TableOk_initRemapCellLoop {a : Algorithm.FlatHashLifeArena} {i limit : UInt32}
    (h : arenaL4TableOk a = true) : arenaL4TableOk (a.initRemapCellLoop i limit) = true := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop; simp [hge, h]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      exact ih (arenaL4TableOk_setRemapCell h) hnext
    · simp [hlt, h]

theorem arenaCellTableOk_initRemapCellLoop {a : Algorithm.FlatHashLifeArena} {i limit : UInt32}
    (h : arenaCellTableOk a = true) : arenaCellTableOk (a.initRemapCellLoop i limit) = true := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop; simp [hge, h]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      exact ih (arenaCellTableOk_setRemapCell h) hnext
    · simp [hlt, h]

theorem initRemapCellLoop_remap_size (a : Algorithm.FlatHashLifeArena) (i limit : UInt32) :
    (a.initRemapCellLoop i limit).remapL4.size = a.remapL4.size ∧
    (a.initRemapCellLoop i limit).remapCell.size = a.remapCell.size := by
  induction hdiff : limit.toNat - i.toNat generalizing a i with
  | zero =>
    have hge : ¬ (i < limit) := by intro hlt; have : i.toNat < limit.toNat := hlt; omega
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop; simp [hge]
  | succ m ih =>
    unfold Algorithm.FlatHashLifeArena.initRemapCellLoop
    by_cases hlt : i < limit
    · simp only [hlt, ↓reduceDIte]
      have hnext : limit.toNat - (i + 1).toNat = m := by rw [ui32_add1_lt_of_lt hlt]; omega
      simpa [Algorithm.FlatHashLifeArena.setRemapCell, Array.size_set!] using
        ih (a.setRemapCell i (if i < 56 then i else Algorithm.UNCOMPUTED)) (i + 1) hnext
    · simp [hlt]

theorem copyL4From_tables {dst src : Algorithm.FlatHashLifeArena} {l4Id : UInt32} {cm : Bool}
    (h4 : arenaL4TableOk dst = true) (hC : arenaCellTableOk dst = true) :
    let d' := (dst.copyL4From src l4Id cm).2
    arenaL4TableOk d' = true ∧ arenaCellTableOk d' = true ∧
    d'.remapL4.size = dst.remapL4.size ∧ d'.remapCell.size = dst.remapCell.size := by
  unfold Algorithm.FlatHashLifeArena.copyL4From; dsimp +zetaHave only
  split
  · exact ⟨h4, hC, rfl, rfl⟩
  · split
    · exact ⟨h4, hC, rfl, rfl⟩
    · have h4' := arenaL4TableOk_internLevel4 (nw := src.l4Nw[l4Id.toNat]!) (ne := src.l4Ne[l4Id.toNat]!)
        (sw := src.l4Sw[l4Id.toNat]!) (se := src.l4Se[l4Id.toNat]!) h4
      have hC' := arenaCellTableOk_internLevel4 (nw := src.l4Nw[l4Id.toNat]!) (ne := src.l4Ne[l4Id.toNat]!)
        (sw := src.l4Sw[l4Id.toNat]!) (se := src.l4Se[l4Id.toNat]!) hC
      have ⟨hr1, hr2⟩ := internLevel4_remap_eq dst src.l4Nw[l4Id.toNat]! src.l4Ne[l4Id.toNat]!
        src.l4Sw[l4Id.toNat]! src.l4Se[l4Id.toNat]!
      split
      · exact ⟨h4', hC', by rw [hr1], by rw [hr2]⟩
      · split
        · exact ⟨arenaL4TableOk_setRemapL4 (arenaL4TableOk_setL4StepRes h4'),
            arenaCellTableOk_setRemapL4 (arenaCellTableOk_setL4StepRes hC'),
            by simp [Algorithm.FlatHashLifeArena.setRemapL4, Algorithm.FlatHashLifeArena.setL4StepRes, hr1],
            by simp [Algorithm.FlatHashLifeArena.setRemapL4, Algorithm.FlatHashLifeArena.setL4StepRes, hr2]⟩
        · exact ⟨arenaL4TableOk_setRemapL4 h4', arenaCellTableOk_setRemapL4 hC',
            by simp [Algorithm.FlatHashLifeArena.setRemapL4, hr1],
            by simp [Algorithm.FlatHashLifeArena.setRemapL4, hr2]⟩

theorem copyCellTryStep_tables {dst src : Algorithm.FlatHashLifeArena} {cellId : UInt32} {cm : Bool}
    (h4 : arenaL4TableOk dst = true) (hC : arenaCellTableOk dst = true) :
    let d' := (Algorithm.copyCellTryStep dst src cellId cm).2
    arenaL4TableOk d' = true ∧ arenaCellTableOk d' = true ∧
    d'.remapL4.size = dst.remapL4.size ∧ d'.remapCell.size = dst.remapCell.size := by
  unfold Algorithm.copyCellTryStep
  dsimp only
  split
  · have ht1 := copyL4From_tables (src := src) (l4Id := src.cellNw[cellId.toNat]!) (cm := cm) h4 hC
    generalize dst.copyL4From src src.cellNw[cellId.toNat]! cm = p1 at ht1 ⊢; rcases p1 with ⟨nw, d1⟩
    obtain ⟨h41, hC1, r11, r12⟩ := ht1
    have ht2 := copyL4From_tables (src := src) (l4Id := src.cellNe[cellId.toNat]!) (cm := cm) h41 hC1
    generalize d1.copyL4From src src.cellNe[cellId.toNat]! cm = p2 at ht2 ⊢; rcases p2 with ⟨ne, d2⟩
    obtain ⟨h42, hC2, r21, r22⟩ := ht2
    have ht3 := copyL4From_tables (src := src) (l4Id := src.cellSw[cellId.toNat]!) (cm := cm) h42 hC2
    generalize d2.copyL4From src src.cellSw[cellId.toNat]! cm = p3 at ht3 ⊢; rcases p3 with ⟨sw, d3⟩
    obtain ⟨h43, hC3, r31, r32⟩ := ht3
    have ht4 := copyL4From_tables (src := src) (l4Id := src.cellSe[cellId.toNat]!) (cm := cm) h43 hC3
    generalize d3.copyL4From src src.cellSe[cellId.toNat]! cm = p4 at ht4 ⊢; rcases p4 with ⟨se, d4⟩
    obtain ⟨h44, hC4, r41, r42⟩ := ht4
    have r14 := r41.trans (r31.trans (r21.trans r11))
    have r24 := r42.trans (r32.trans (r22.trans r12))
    dsimp only
    split
    · exact ⟨h44, hC4, r14, r24⟩
    · have h45 := arenaL4TableOk_internCellNode (lvl := 5) (nw := nw) (ne := ne) (sw := sw) (se := se) h44
      have hC5 := arenaCellTableOk_internCellNode (lvl := 5) (nw := nw) (ne := ne) (sw := sw) (se := se) hC4
      have hr5 := internCellNode_remap_eq d4 5 nw ne sw se
      generalize d4.internCellNode 5 nw ne sw se = p5 at h45 hC5 hr5 ⊢; rcases p5 with ⟨newId, d5⟩
      obtain ⟨r51, r52⟩ := hr5
      dsimp only
      split
      · exact ⟨h45, hC5, by rw [r51]; exact r14, by rw [r52]; exact r24⟩
      · split
        · have htm := copyL4From_tables (src := src) (l4Id := src.cellStepRes[cellId.toNat]!) (cm := cm) h45 hC5
          generalize d5.copyL4From src src.cellStepRes[cellId.toNat]! cm = pm at htm ⊢; rcases pm with ⟨remRes, d5m⟩
          obtain ⟨h4m, hCm, rm1, rm2⟩ := htm
          dsimp only
          split
          · exact ⟨arenaL4TableOk_setRemapCell (arenaL4TableOk_setCellStepRes h4m),
              arenaCellTableOk_setRemapCell (arenaCellTableOk_setCellStepRes hCm),
              by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell, Algorithm.FlatHashLifeArena.setCellStepRes]; rw [rm1, r51, r14],
              by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell, Algorithm.FlatHashLifeArena.setCellStepRes]; rw [Array.size_set!, rm2, r52, r24]⟩
          · exact ⟨arenaL4TableOk_setRemapCell h4m, arenaCellTableOk_setRemapCell hCm,
              by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [rm1, r51, r14],
              by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [Array.size_set!, rm2, r52, r24]⟩
        · exact ⟨arenaL4TableOk_setRemapCell h45, arenaCellTableOk_setRemapCell hC5,
            by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [r51, r14],
            by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [Array.size_set!, r52, r24]⟩
  · generalize (if (cm && src.cellStepRes[cellId.toNat]! != Algorithm.UNCOMPUTED) = true then Algorithm.getRemapCell dst src.cellStepRes[cellId.toNat]! else 0) = remappedRes
    split; · exact ⟨h4, hC, rfl, rfl⟩
    split; · exact ⟨h4, hC, rfl, rfl⟩
    split; · exact ⟨h4, hC, rfl, rfl⟩
    split; · exact ⟨h4, hC, rfl, rfl⟩
    split; · exact ⟨h4, hC, rfl, rfl⟩
    have h41 := arenaL4TableOk_internCellNode (lvl := src.cellLevel[cellId.toNat]!)
      (nw := Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (ne := Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (sw := Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (se := Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!) h4
    have hC1 := arenaCellTableOk_internCellNode (lvl := src.cellLevel[cellId.toNat]!)
      (nw := Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (ne := Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (sw := Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (se := Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!) hC
    have hr1 := internCellNode_remap_eq dst src.cellLevel[cellId.toNat]!
      (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!)
    generalize dst.internCellNode src.cellLevel[cellId.toNat]!
      (Algorithm.getRemapCell dst src.cellNw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellNe[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSw[cellId.toNat]!)
      (Algorithm.getRemapCell dst src.cellSe[cellId.toNat]!) = p1 at h41 hC1 hr1 ⊢
    rcases p1 with ⟨newId, d1⟩
    obtain ⟨r11, r12⟩ := hr1
    dsimp only
    split
    · exact ⟨h41, hC1, by rw [r11], by rw [r12]⟩
    · split
      · exact ⟨arenaL4TableOk_setRemapCell (arenaL4TableOk_setCellStepRes h41),
          arenaCellTableOk_setRemapCell (arenaCellTableOk_setCellStepRes hC1),
          by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell, Algorithm.FlatHashLifeArena.setCellStepRes]; rw [r11],
          by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell, Algorithm.FlatHashLifeArena.setCellStepRes]; rw [Array.size_set!, r12]⟩
      · exact ⟨arenaL4TableOk_setRemapCell h41, arenaCellTableOk_setRemapCell hC1,
          by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [r11],
          by dsimp only [Algorithm.FlatHashLifeArena.setRemapCell]; rw [Array.size_set!, r12]⟩

end Algorithm.JvmVerification

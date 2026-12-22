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

import ComposeLife.Algorithm.Model
import ComposeLife.Algorithm.Contract
import ComposeLife.Geometry.Extensions
import AlgorithmDefs
import Algorithm.Plaintext
import Algorithm.RLE
import theorems.GameOfLifeStepModelTheorems
import theorems.NaiveAlgorithmModelTheorems
import theorems.CellStateModelTheorems
import theorems.SerializerBridgeModelTheorems
import theorems.RLETheorems
import proofs.KotlinJvmEquiv.GameOfLifeStep
import proofs.KotlinJvmEquiv.NaiveAlgorithm
import proofs.KotlinJvmEquiv.CellState
import proofs.KotlinJvmEquiv.SerializerBridge

/-!
# Cross-Module Contract Discharges for `:algorithm`

Connects `:algorithm`'s proven mathematical models and JVM bytecode equivalence theorems
(`GameOfLifeStep`, `NaiveAlgorithm`, `CellState`, `SerializerBridge`, and `RLETheorems`)
directly to the collision-free exported specification `ComposeLife.Algorithm.Model` and
assume-guarantee contracts `ComposeLife.Algorithm.Contract`.
-/

namespace Algorithm.KotlinJvmVerification

open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

-- =========================================================================
-- Part 0: Small Core List Helpers
-- =========================================================================

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {xs : List α} (hnd : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun _ _ hne heq => hne (hinj _ _ heq)) hnd

private theorem nodup_of_map {α β : Type} (f : α → β) {xs : List α} (hnd : (xs.map f).Nodup) :
    xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hnd.2⟩

-- =========================================================================
-- Part 1: Model-Level Bridges to ComposeLife.Algorithm.Model
-- =========================================================================

theorem naiveNextCellAlive_eq_conwayRule (alive : Bool) (n : Nat) :
    naiveNextCellAlive alive n = conwayRule alive n := by
  unfold naiveNextCellAlive conwayRule
  cases alive <;> simp

theorem algorithm_lifeRule_eq_conwayRule (alive : Bool) (n : Nat) :
    Algorithm.lifeRule alive n = conwayRule alive n := by
  unfold Algorithm.lifeRule conwayRule
  cases alive <;> simp

theorem algorithm_nextGenAt_eq_conwayNextGen (g : Coord → Bool) (c : Coord) :
    Algorithm.nextGenAt (fun x y => g (x, y)) c.1 c.2 = conwayNextGen g c := by
  unfold Algorithm.nextGenAt Algorithm.neighborCountAt conwayNextGen neighborCount
    ComposeLife.Algorithm.Model.mooreNeighbors Algorithm.mooreOffsets ComposeLife.Algorithm.Model.mooreOffsets
  rw [algorithm_lifeRule_eq_conwayRule]
  congr 1
  rw [List.filter_map, List.length_map]
  rfl

theorem naiveStepN_conwayNextGen_eq_conwayIterate (n : Nat) (g : Coord → Bool) :
    naiveStepN conwayNextGen n g = conwayIterate n g := by
  induction n generalizing g with
  | zero => rfl
  | succ k ih =>
    simp only [naiveStepN, conwayIterate, ih]

/-- Convert a list of 32-bit coordinate pairs to unbounded `Coord`s. -/
def coordsOfInt32 (xs : List (Int32 × Int32)) : List Coord :=
  xs.map fun p => (p.1.toInt, p.2.toInt)

private theorem int32_toInt_range (x : Int32) :
    -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have h1 := Int32.le_toInt x
  have h2 := Int32.toInt_lt x
  omega

private theorem int32_ofInt_toInt_of_range {z : Int} (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

private theorem int32_ofInt_lower_wrap : (Int32.ofInt (-2147483649)).toInt = 2147483647 := by
  decide

private theorem int32_ofInt_upper_wrap : (Int32.ofInt 2147483648).toInt = -2147483648 := by
  decide

private theorem mem_coordsOfInt32_iff (xs : List (Int32 × Int32)) (p : Int32 × Int32) :
    (p.1.toInt, p.2.toInt) ∈ coordsOfInt32 xs ↔ p ∈ xs := by
  unfold coordsOfInt32
  simp only [List.mem_map, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a, b, hm, hx, hy⟩
    have ha : a = p.1 := Int32.toInt_inj.mp hx
    have hb : b = p.2 := Int32.toInt_inj.mp hy
    subst ha; subst hb; exact hm
  · intro hm
    exact ⟨p.1, p.2, hm, rfl, rfl⟩

private theorem wrapped_mem_eq_gridOfCells
    (alive : List (Int32 × Int32))
    (hmargin : ∀ a ∈ alive, InInt32Margin 1 (a.1.toInt, a.2.toInt))
    {x y : Int}
    (hx : -2147483649 ≤ x ∧ x ≤ 2147483648)
    (hy : -2147483649 ≤ y ∧ y ≤ 2147483648) :
    decide ((Int32.ofInt x, Int32.ofInt y) ∈ alive) =
      gridOfCells (coordsOfInt32 alive) (x, y) := by
  by_cases hxr : -2147483648 ≤ x ∧ x ≤ 2147483647
  · by_cases hyr : -2147483648 ≤ y ∧ y ≤ 2147483647
    · have hxo : (Int32.ofInt x).toInt = x := int32_ofInt_toInt_of_range hxr.1 hxr.2
      have hyo : (Int32.ofInt y).toInt = y := int32_ofInt_toInt_of_range hyr.1 hyr.2
      unfold gridOfCells
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.contains_iff_mem]
      have hmem := mem_coordsOfInt32_iff alive (Int32.ofInt x, Int32.ofInt y)
      rw [hxo, hyo] at hmem
      exact hmem.symm
    · have hfalseL : (Int32.ofInt x, Int32.ofInt y) ∉ alive := by
        intro hm
        have hma := hmargin _ hm
        unfold InInt32Margin at hma
        have hcases : y = -2147483649 ∨ y = 2147483648 := by omega
        rcases hcases with rfl | rfl
        · rw [int32_ofInt_lower_wrap] at hma; omega
        · rw [int32_ofInt_upper_wrap] at hma; omega
      have hfalseR : (x, y) ∉ coordsOfInt32 alive := by
        intro hm
        unfold coordsOfInt32 at hm
        rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
        have hyEq : a.2.toInt = y := congrArg Prod.snd heq
        have hma := hmargin a ha
        unfold InInt32Margin at hma
        omega
      simp [gridOfCells, hfalseL, hfalseR]
  · have hfalseL : (Int32.ofInt x, Int32.ofInt y) ∉ alive := by
      intro hm
      have hma := hmargin _ hm
      unfold InInt32Margin at hma
      have hcases : x = -2147483649 ∨ x = 2147483648 := by omega
      rcases hcases with rfl | rfl
      · rw [int32_ofInt_lower_wrap] at hma; omega
      · rw [int32_ofInt_upper_wrap] at hma; omega
    have hfalseR : (x, y) ∉ coordsOfInt32 alive := by
      intro hm
      unfold coordsOfInt32 at hm
      rcases List.mem_map.mp hm with ⟨a, ha, heq⟩
      have hxEq : a.1.toInt = x := congrArg Prod.fst heq
      have hma := hmargin a ha
      unfold InInt32Margin at hma
      omega
    simp [gridOfCells, hfalseL, hfalseR]

private theorem conwayNextGen_false_outside_int32
    (cells : List Coord)
    (hmargin : ∀ c ∈ cells, InInt32Margin 1 c)
    (c : Coord) (hout : ¬ InInt32Margin 0 c) :
    conwayNextGen (gridOfCells cells) c = false := by
  have hdead : gridOfCells cells c = false := by
    unfold gridOfCells
    rw [Bool.eq_false_iff]
    intro hmem
    rw [List.contains_iff_mem] at hmem
    have hm := hmargin c hmem
    unfold InInt32Margin at hm hout
    omega
  have hzero : neighborCount (gridOfCells cells) c = 0 := by
    unfold neighborCount ComposeLife.Algorithm.Model.mooreNeighbors
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro q hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    rcases d with ⟨dx, dy⟩
    intro hmem
    rw [gridOfCells, List.contains_iff_mem] at hmem
    have hm := hmargin _ hmem
    unfold InInt32Margin at hm hout
    have hdBounds : -1 ≤ dx ∧ dx ≤ 1 ∧ -1 ≤ dy ∧ dy ≤ 1 := by
      simp only [ComposeLife.Algorithm.Model.mooreOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with h | h | h | h | h | h | h | h <;> cases h <;> omega
    dsimp only at hm
    omega
  unfold conwayNextGen
  rw [hdead, hzero]
  rfl

private theorem stepGenerationModel_margin_shrink
    (alive : List (Int32 × Int32)) (k : Nat)
    (hmargin : ∀ a ∈ alive, InInt32Margin (k + 1) (a.1.toInt, a.2.toInt)) :
    ∀ c ∈ stepGenerationModel alive, InInt32Margin k (c.1.toInt, c.2.toInt) := by
  intro c hc
  rcases stepGenerationModel_candidate_sound alive c hc with hmem | ⟨p, hp, hnb⟩
  · have hm := hmargin c hmem
    unfold InInt32Margin at hm ⊢
    omega
  · have hmp := hmargin p hp
    unfold InInt32Margin at hmp ⊢
    unfold mooreNeighbors32 addOffset32 at hnb
    rcases List.mem_map.mp hnb with ⟨d, hd, hceq⟩
    have hdCases :
        d = (-1, -1) ∨ d = (0, -1) ∨ d = (1, -1) ∨ d = (-1, 0) ∨
        d = (1, 0) ∨ d = (-1, 1) ∨ d = (0, 1) ∨ d = (1, 1) := by
      simpa [mooreDeltas32] using hd
    have hadd_toInt : ∀ (u : Int32) (dv : Int32),
        -2147483648 + 1 ≤ u.toInt → u.toInt ≤ 2147483647 - 1 →
        (dv = -1 ∨ dv = 0 ∨ dv = 1) →
        (u + dv).toInt = u.toInt + dv.toInt := by
      intro u dv hlo hhi hdv
      rcases hdv with rfl | rfl | rfl
      · have h1 : (-1 : Int32).toInt = -1 := by decide
        rw [Int32.toInt_add, h1]
        have := int32_ofInt_toInt_of_range (z := u.toInt + -1) (by omega) (by omega)
        rw [Int32.toInt_ofInt] at this
        simpa [Int.bmod] using this
      · simp
      · have h1 : (1 : Int32).toInt = 1 := by decide
        rw [Int32.toInt_add, h1]
        have := int32_ofInt_toInt_of_range (z := u.toInt + 1) (by omega) (by omega)
        rw [Int32.toInt_ofInt] at this
        simpa [Int.bmod] using this
    have hd1 : d.1 = -1 ∨ d.1 = 0 ∨ d.1 = 1 := by
      rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hd2 : d.2 = -1 ∨ d.2 = 0 ∨ d.2 = 1 := by
      rcases hdCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have hd1b : -1 ≤ d.1.toInt ∧ d.1.toInt ≤ 1 := by
      rcases hd1 with h | h | h <;> rw [h] <;> decide
    have hd2b : -1 ≤ d.2.toInt ∧ d.2.toInt ≤ 1 := by
      rcases hd2 with h | h | h <;> rw [h] <;> decide
    have hcx : c.1 = p.1 + d.1 := (congrArg Prod.fst hceq).symm
    have hcy : c.2 = p.2 + d.2 := (congrArg Prod.snd hceq).symm
    rw [hcx, hcy, hadd_toInt p.1 d.1 (by omega) (by omega) hd1,
        hadd_toInt p.2 d.2 (by omega) (by omega) hd2]
    omega

/-- Exact equivalence between `GameOfLifeStep.stepGenerationModel` and `ComposeLife.Algorithm.Model.conwayNextGen`
on all finite patterns staying at least 1 cell inside the signed 32-bit boundary. -/
theorem stepGenerationModel_eq_conwayNextGen
    (alive : List (Int32 × Int32))
    (hmargin : ∀ a ∈ alive, InInt32Margin 1 (a.1.toInt, a.2.toInt)) :
    gridOfCells (coordsOfInt32 (stepGenerationModel alive)) =
      conwayNextGen (gridOfCells (coordsOfInt32 alive)) := by
  funext c
  rcases c with ⟨x, y⟩
  by_cases hin : InInt32Margin 0 (x, y)
  · unfold InInt32Margin at hin
    have hxr : -2147483648 ≤ x ∧ x ≤ 2147483647 := by omega
    have hyr : -2147483648 ≤ y ∧ y ≤ 2147483647 := by omega
    let p : Int32 × Int32 := (Int32.ofInt x, Int32.ofInt y)
    have hpx : p.1.toInt = x := int32_ofInt_toInt_of_range hxr.1 hxr.2
    have hpy : p.2.toInt = y := int32_ofInt_toInt_of_range hyr.1 hyr.2
    have hL : gridOfCells (coordsOfInt32 (stepGenerationModel alive)) (x, y) = true ↔
        p ∈ stepGenerationModel alive := by
      unfold gridOfCells
      rw [List.contains_iff_mem, ← hpx, ← hpy, mem_coordsOfInt32_iff]
    apply Bool.eq_iff_iff.mpr
    rw [hL, mem_stepGenerationModel_iff_nextGenAt, hpx, hpy]
    rw [← algorithm_nextGenAt_eq_conwayNextGen (gridOfCells (coordsOfInt32 alive)) (x, y)]
    have hcell : decide ((Int32.ofInt x, Int32.ofInt y) ∈ alive) =
        gridOfCells (coordsOfInt32 alive) (x, y) :=
      wrapped_mem_eq_gridOfCells alive hmargin (by omega) (by omega)
    have hnc : Algorithm.neighborCountAt (fun x' y' => decide ((Int32.ofInt x', Int32.ofInt y') ∈ alive)) x y =
        Algorithm.neighborCountAt (fun x' y' => gridOfCells (coordsOfInt32 alive) (x', y')) x y := by
      unfold Algorithm.neighborCountAt
      congr 1
      apply List.filter_congr
      intro d hd
      have hdBounds : -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
        simp only [Algorithm.mooreOffsets, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact wrapped_mem_eq_gridOfCells alive hmargin (by omega) (by omega)
    unfold Algorithm.nextGenAt
    dsimp only
    rw [hcell, hnc]
  · have hL : gridOfCells (coordsOfInt32 (stepGenerationModel alive)) (x, y) = false := by
      unfold gridOfCells
      rw [Bool.eq_false_iff]
      intro hmem
      rw [List.contains_iff_mem] at hmem
      unfold coordsOfInt32 at hmem
      rcases List.mem_map.mp hmem with ⟨a, _, heq⟩
      have hxEq : a.1.toInt = x := congrArg Prod.fst heq
      have hyEq : a.2.toInt = y := congrArg Prod.snd heq
      have h1 := int32_toInt_range a.1
      have h2 := int32_toInt_range a.2
      apply hin
      unfold InInt32Margin
      omega
    have hmc : ∀ q ∈ coordsOfInt32 alive, InInt32Margin 1 q := by
      intro q hq
      unfold coordsOfInt32 at hq
      rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
      exact hmargin a ha
    rw [hL, conwayNextGen_false_outside_int32 (coordsOfInt32 alive) hmc (x, y) hin]

/-- Exact equivalence between `GameOfLifeStep.stepGenerationsLoop` and `ComposeLife.Algorithm.Model.conwayIterate`
for any `n` generations on finite patterns with margin `n` inside `Int32`. -/
theorem stepGenerationsLoop_eq_conwayIterate :
    ∀ (n : Nat) (alive : List (Int32 × Int32)),
      (∀ a ∈ alive, InInt32Margin n (a.1.toInt, a.2.toInt)) →
      gridOfCells (coordsOfInt32 (stepGenerationsLoop n alive)) =
        conwayIterate n (gridOfCells (coordsOfInt32 alive))
  | 0, _, _ => rfl
  | k + 1, alive, hmargin => by
    have hmargin1 : ∀ a ∈ alive, InInt32Margin 1 (a.1.toInt, a.2.toInt) := fun a ha => by
      have hm := hmargin a ha
      unfold InInt32Margin at hm ⊢
      omega
    have hnextMargin := stepGenerationModel_margin_shrink alive k hmargin
    simp only [stepGenerationsLoop, conwayIterate]
    rw [stepGenerationsLoop_eq_conwayIterate k (stepGenerationModel alive) hnextMargin,
        stepGenerationModel_eq_conwayNextGen alive hmargin1]

-- =========================================================================
-- Part 2: NaiveAlgorithm Bridge to ComposeLife.Algorithm.Model
-- =========================================================================

private theorem dedupU64_foldl_mem (xs acc : List UInt64) (p : UInt64) :
    p ∈ xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc ↔ p ∈ acc ∨ p ∈ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.mem_cons]
    by_cases hc : acc.contains x
    · simp only [hc, ↓reduceIte]
      rw [ih acc]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl (List.contains_iff_mem.mp hc)
        · exact Or.inr h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc ++ [x])]
      simp only [List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | rfl) | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr h

private theorem mem_dedupU64_iff (xs : List UInt64) (p : UInt64) :
    p ∈ dedupU64 xs ↔ p ∈ xs := by
  unfold dedupU64
  rw [dedupU64_foldl_mem]
  simp

private theorem dedupU64_foldl_nodup (xs acc : List UInt64) (hacc : acc.Nodup) :
    (xs.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    simp only [List.foldl_cons]
    by_cases hc : acc.contains x
    · simp only [hc, ↓reduceIte]; exact ih acc hacc
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      apply ih (acc ++ [x])
      refine List.nodup_append.mpr ⟨hacc, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro a ha b hb heq
      simp only [List.mem_singleton] at hb
      subst hb; subst heq
      exact hc (List.contains_iff_mem.mpr ha)

theorem dedupU64_nodup (xs : List UInt64) : (dedupU64 xs).Nodup :=
  dedupU64_foldl_nodup xs [] List.nodup_nil

private theorem filter_contains_length_cons_mem {α : Type} [DecidableEq α]
    (x : α) (xs b : List α) (hxNotIn : x ∉ xs) (hxInB : x ∈ b) (hndB : b.Nodup) :
    (b.filter fun y => (x :: xs).contains y).length =
      (b.filter fun y => xs.contains y).length + 1 := by
  induction b with
  | nil => cases hxInB
  | cons y ys ih =>
    simp only [List.nodup_cons] at hndB
    simp only [List.filter_cons, List.contains_cons]
    rcases List.mem_cons.mp hxInB with rfl | htail
    · have hxsF : xs.contains x = false := by
        rw [Bool.eq_false_iff]; intro h; exact hxNotIn (List.contains_iff_mem.mp h)
      have hsub : ys.filter (fun z => (z == x || xs.contains z)) = ys.filter (fun z => xs.contains z) := by
        apply List.filter_congr
        intro z hz
        have hne : z ≠ x := fun heq => hndB.1 (heq ▸ hz)
        simp [beq_false_of_ne hne]
      rw [beq_self_eq_true, Bool.true_or, hxsF, hsub]
      rfl
    · have hne : y ≠ x := fun heq => hndB.1 (heq ▸ htail)
      have hbeq : (y == x) = false := beq_false_of_ne hne
      rw [hbeq, Bool.false_or]
      have hfold : (fun z => z == x || xs.contains z) = (fun z => (x :: xs).contains z) :=
        funext fun _ => (List.contains_cons ..).symm
      cases xs.contains y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hfold]
        exact ih htail hndB.2
      · simp only [↓reduceIte, List.length_cons]
        rw [hfold, ih htail hndB.2]

private theorem filter_contains_length_comm {α : Type} [DecidableEq α]
    (a b : List α) (ha : a.Nodup) (hb : b.Nodup) :
    (a.filter fun x => b.contains x).length = (b.filter fun y => a.contains y).length := by
  induction a with
  | nil =>
    have : b.filter (fun _ => false) = [] := by
      rw [List.filter_eq_nil_iff]; intro _ _; simp
    simp [this]
  | cons x xs ih =>
    simp only [List.nodup_cons] at ha
    simp only [List.filter_cons]
    by_cases hx : b.contains x
    · simp only [hx, ↓reduceIte, List.length_cons]
      rw [ih ha.2, filter_contains_length_cons_mem x xs b ha.1 (List.contains_iff_mem.mp hx) hb]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rw [ih ha.2]
      congr 1
      apply List.filter_congr
      intro y hy
      have hne : y ≠ x := fun heq => hx (List.contains_iff_mem.mpr (heq ▸ hy))
      simp only [List.contains_cons, beq_false_of_ne hne, Bool.false_or]

private theorem geomMoore_eq_map_pack (p : UInt64) :
    Geometry.KotlinModel.getMooreNeighborsModel p =
      (mooreNeighbors32 (unpackCoord32 p)).map fun q => packCoord32 q.1 q.2 := by
  have h := GolStep.moore_pk (unpackCoord32 p)
  have hpk : GolStep.pk (unpackCoord32 p) = p := packCoord32_unpackCoord32 p
  rw [hpk] at h
  exact h

private theorem geomMoore_nodup (p : UInt64) :
    (Geometry.KotlinModel.getMooreNeighborsModel p).Nodup := by
  rw [geomMoore_eq_map_pack]
  exact nodup_map_of_inj (fun _ _ heq => GolStep.pk_inj heq) (GolStep.moore_nodup (unpackCoord32 p))

private theorem geomMoore_symm (a b : UInt64) :
    a ∈ Geometry.KotlinModel.getMooreNeighborsModel b ↔
      b ∈ Geometry.KotlinModel.getMooreNeighborsModel a := by
  have hmem : ∀ u v : UInt64,
      u ∈ Geometry.KotlinModel.getMooreNeighborsModel v →
        v ∈ Geometry.KotlinModel.getMooreNeighborsModel u := by
    intro u v hm
    rw [geomMoore_eq_map_pack] at hm ⊢
    rcases List.mem_map.mp hm with ⟨q, hq, hqu⟩
    unfold mooreNeighbors32 addOffset32 at hq
    rcases List.mem_map.mp hq with ⟨d, hd, rfl⟩
    have hqu' : unpackCoord32 u = ((unpackCoord32 v).1 + d.1, (unpackCoord32 v).2 + d.2) := by
      rw [← hqu, unpackCoord32_packCoord32]
    have hnegIn : (-d.1, -d.2) ∈ mooreDeltas32 := by
      simp only [mooreDeltas32, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    apply List.mem_map.mpr
    refine ⟨unpackCoord32 v, ?_, packCoord32_unpackCoord32 v⟩
    apply List.mem_map.mpr
    refine ⟨(-d.1, -d.2), hnegIn, ?_⟩
    unfold addOffset32
    rw [hqu']
    apply Prod.ext <;>
      (simp only; apply Int32.toBitVec.inj; simp only [Int32.toBitVec_add, Int32.toBitVec_neg]; bv_omega)
  exact ⟨hmem a b, hmem b a⟩

/-- Exact equivalence between `NaiveGameOfLifeAlgorithm`'s `naiveNextGenerationModel` (using `:geometry`'s
`getMooreNeighborsModel`) and `GameOfLifeStep.stepGenerationModel`. -/
theorem mem_naiveNextGenerationModel_iff_stepGenerationModel
    (cells : List UInt64) (hnd : cells.Nodup) (p : UInt64) :
    p ∈ naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel cells ↔
      unpackCoord32 p ∈ stepGenerationModel (cells.map unpackCoord32) := by
  let moore := Geometry.KotlinModel.getMooreNeighborsModel
  have hnd32 : (cells.map unpackCoord32).Nodup :=
    nodup_map_of_inj (fun a b h => by
      rw [← packCoord32_unpackCoord32 a, ← packCoord32_unpackCoord32 b, h]) hnd
  have hcount :
      (cells.filter fun c => (moore p).contains c).length =
        neighborCountCoords (cells.map unpackCoord32) (unpackCoord32 p) := by
    rw [filter_contains_length_comm cells (moore p) hnd (geomMoore_nodup p)]
    unfold neighborCountCoords
    have hdedup : dedupCoords (cells.map unpackCoord32) = cells.map unpackCoord32 := by
      have := GolStep.foldl_ins_of_nodup [] (cells.map unpackCoord32) (by simpa using hnd32)
      simpa [GolStep.dedupCoords_eq] using this
    rw [hdedup, show moore p = (mooreNeighbors32 (unpackCoord32 p)).map (fun q => packCoord32 q.1 q.2) from
      geomMoore_eq_map_pack p]
    rw [List.filter_map, List.length_map]
    congr 1
    apply List.filter_congr
    intro q _
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, List.contains_iff_mem, List.mem_map]
    constructor
    · intro hm
      exact ⟨packCoord32 q.1 q.2, hm, unpackCoord32_packCoord32 q.1 q.2⟩
    · rintro ⟨x, hx, hxq⟩
      rw [← hxq, packCoord32_unpackCoord32]
      exact hx
  have hmemP : cells.contains p = true ↔ unpackCoord32 p ∈ cells.map unpackCoord32 := by
    simp only [List.contains_iff_mem, List.mem_map]
    exact ⟨fun h => ⟨p, h, rfl⟩, fun ⟨x, hx, hxp⟩ => by
      have : x = p := by rw [← packCoord32_unpackCoord32 x, ← packCoord32_unpackCoord32 p, hxp]
      exact this ▸ hx⟩
  rw [stepGenerationModel_conway_iff]
  unfold naiveNextGenerationModel
  rw [mem_dedupU64_iff, List.mem_filter]
  have hrule :
      naiveNextCellAlive (cells.contains p) (cells.filter fun c => (moore p).contains c).length = true ↔
        neighborCountCoords (cells.map unpackCoord32) (unpackCoord32 p) = 3 ∨
        (neighborCountCoords (cells.map unpackCoord32) (unpackCoord32 p) = 2 ∧
          unpackCoord32 p ∈ cells.map unpackCoord32) := by
    rw [hcount]
    unfold naiveNextCellAlive
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, hmemP]
  constructor
  · intro h
    exact hrule.mp h.2
  · intro h
    refine ⟨?_, hrule.mpr h⟩
    rw [mem_dedupU64_iff, List.mem_append, mem_dedupU64_iff, List.mem_flatMap]
    have hpos : 0 < (cells.filter fun c => (moore p).contains c).length := by
      rw [hcount]
      rcases h with h3 | ⟨h2, _⟩ <;> omega
    have hne : (cells.filter fun c => (moore p).contains c) ≠ [] :=
      List.ne_nil_of_length_pos hpos
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hc
    exact Or.inl ⟨c, hc.1, (geomMoore_symm c p).mp (List.contains_iff_mem.mp hc.2)⟩

/-- Exact equivalence between `NaiveGameOfLifeAlgorithm.computeNextGeneration` model and
`ComposeLife.Algorithm.Model.conwayNextGen` on patterns within `InInt32Margin 1`. -/
theorem naiveNextGenerationModel_eq_conwayNextGen
    (cells : List UInt64) (hnd : cells.Nodup)
    (hmargin : ∀ c ∈ unpackCells cells, InInt32Margin 1 c) :
    gridOfPackedCells (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel cells) =
      conwayNextGen (gridOfPackedCells cells) := by
  have hmargin32 : ∀ a ∈ cells.map unpackCoord32, InInt32Margin 1 (a.1.toInt, a.2.toInt) := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    exact hmargin (unpackCoord p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hcoords : coordsOfInt32 (cells.map unpackCoord32) = unpackCells cells := by
    unfold coordsOfInt32 unpackCells unpackCoord
    rw [List.map_map]
    rfl
  unfold gridOfPackedCells
  rw [← hcoords, ← stepGenerationModel_eq_conwayNextGen (cells.map unpackCoord32) hmargin32]
  funext c
  rcases c with ⟨x, y⟩
  unfold gridOfCells
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  constructor
  · intro hm
    rcases List.mem_map.mp hm with ⟨p, hp, hpEq⟩
    have hpStep := (mem_naiveNextGenerationModel_iff_stepGenerationModel cells hnd p).mp hp
    rw [← hpEq]
    exact List.mem_map.mpr ⟨unpackCoord32 p, hpStep, rfl⟩
  · intro hm
    rcases List.mem_map.mp hm with ⟨q, hq, hqEq⟩
    let p := packCoord32 q.1 q.2
    have hup : unpackCoord32 p = q := unpackCoord32_packCoord32 q.1 q.2
    have hpNaive : p ∈ naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel cells :=
      (mem_naiveNextGenerationModel_iff_stepGenerationModel cells hnd p).mpr (hup.symm ▸ hq)
    apply List.mem_map.mpr
    refine ⟨p, hpNaive, ?_⟩
    simpa [unpackCoord, hup] using hqEq

/-- Exact equivalence between iterated `naiveStepN` and `ComposeLife.Algorithm.Model.conwayIterate`. -/
theorem naiveStepN_nextGen_eq_conwayIterate :
    ∀ (n : Nat) (cells : List UInt64),
      cells.Nodup →
      (∀ c ∈ unpackCells cells, InInt32Margin n c) →
      gridOfPackedCells (naiveStepN (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel) n cells) =
        conwayIterate n (gridOfPackedCells cells)
  | 0, _, _, _ => rfl
  | k + 1, cells, hnd, hmargin => by
    let nextCells := naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel cells
    have hndNext : nextCells.Nodup := dedupU64_nodup _
    have hmargin1 : ∀ c ∈ unpackCells cells, InInt32Margin 1 c := fun c hc => by
      have hm := hmargin c hc
      unfold InInt32Margin at hm ⊢; omega
    have hmargin32 : ∀ a ∈ cells.map unpackCoord32, InInt32Margin (k + 1) (a.1.toInt, a.2.toInt) := by
      intro a ha
      rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
      exact hmargin (unpackCoord p) (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hnextMargin : ∀ c ∈ unpackCells nextCells, InInt32Margin k c := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨p, hp, rfl⟩
      have hpStep := (mem_naiveNextGenerationModel_iff_stepGenerationModel cells hnd p).mp hp
      exact stepGenerationModel_margin_shrink (cells.map unpackCoord32) k hmargin32 (unpackCoord32 p) hpStep
    simp only [naiveStepN, conwayIterate]
    rw [naiveStepN_nextGen_eq_conwayIterate k nextCells hndNext hnextMargin,
        naiveNextGenerationModel_eq_conwayNextGen cells hnd hmargin1]

-- =========================================================================
-- Part 3: Gosper Glider Gun Plaintext Verification
-- =========================================================================

/-- The 9 plaintext rows of `gosperGliderGun` in `CellUniversePaneState.kt` after `trimMargin()`. -/
def gosperGliderGunPlaintextLines : Array String :=
  #[ "........................O...........",
     "......................O.O...........",
     "............OO......OO............OO",
     "...........O...O....OO............OO",
     "OO........O.....O...OO..............",
     "OO........O...O.OO....O.O...........",
     "..........O.....O.......O...........",
     "...........O...O....................",
     "............OO......................" ]

/-- `Algorithm.deserializePlaintext` parses `gosperGliderGun` with zero warnings into the exact 36
coordinates of `ComposeLife.Algorithm.Model.gosperGliderGunCells`. -/
theorem gosperGliderGun_plaintext_equiv :
    (Algorithm.deserializePlaintext gosperGliderGunPlaintextLines).warnings = #[] ∧
    unpackCells (Algorithm.deserializePlaintext gosperGliderGunPlaintextLines).cells.toList =
      gosperGliderGunCells := by
  constructor <;> decide +kernel

-- =========================================================================
-- Part 4: JVM Bytecode Discharges of `StepCellStateContract`
-- =========================================================================

/-- Extract `List Coord` from a modeled collection of boxed `IntOffset`s in `GameOfLifeStep`'s `AlgExt` heap. -/
def extractGolSetCoords (jh : Jvm.JvmHeap Algorithm.JvmVerification.AlgExt) :
    Jvm.JvmVal Algorithm.JvmVerification.AlgExt → Option (List Coord)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance _ [("arr", .heapRef arrAddr)]) =>
      match jh.get? arrAddr with
      | some (.objArray _ elems) =>
        elems.toList.mapM fun
          | .ext (.intOffset p) => some (unpackCoord p)
          | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- Heap invariant for `GameOfLifeStep`: modeled collections on the heap are `java/util/Set` or `LinkedHashSet`. -/
def golSetsValid (jh : Jvm.JvmHeap Algorithm.JvmVerification.AlgExt)
    (_ : Algorithm.JvmVerification.AlgHeap) : Prop :=
  ∀ a cls arrAddr,
    jh.get? a = some (.instance cls [("arr", .heapRef arrAddr)]) →
    cls = "java/util/Set" ∨ cls = "java/util/LinkedHashSet"

private theorem mapM_unpack_enc (xs : List (Int32 × Int32)) :
    (GolStep.enc xs).mapM (fun
      | .ext (.intOffset p) => some (unpackCoord p)
      | _ => none) = some (coordsOfInt32 xs) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [GolStep.enc, GolStep.encV, List.map_cons, List.mapM_cons, coordsOfInt32]
    have hpk : unpackCoord (GolStep.pk a) = (a.1.toInt, a.2.toInt) :=
      unpackCoord_packCoord32 a.1 a.2
    rw [hpk]
    show (some (a.1.toInt, a.2.toInt) >>= fun hd =>
        (GolStep.enc rest).mapM (fun | .ext (.intOffset p) => some (unpackCoord p) | _ => none) >>= fun tl =>
        pure (hd :: tl)) = _
    rw [ih]
    rfl

private theorem extractGolSetCoords_of_isColl
    {jh : Jvm.JvmHeap Algorithm.JvmVerification.AlgExt} {a arr : Nat} {cls ec : String}
    {l : List (Int32 × Int32)}
    (hc : GolStep.IsColl jh a cls arr ec l) :
    extractGolSetCoords jh (.heapRef a) = some (coordsOfInt32 l) := by
  simp only [extractGolSetCoords, hc.1, hc.2]
  exact mapM_unpack_enc l

private theorem isColl_of_extractGolSetCoords
    {jh : Jvm.JvmHeap Algorithm.JvmVerification.AlgExt} {v : Jvm.JvmVal Algorithm.JvmVerification.AlgExt}
    {cells : List Coord} (hex : extractGolSetCoords jh v = some cells) :
    ∃ a cls arr ec l,
      v = .heapRef a ∧
      GolStep.IsColl jh a cls arr ec l ∧
      coordsOfInt32 l = cells := by
  cases v with
  | heapRef a =>
    unfold extractGolSetCoords at hex
    dsimp only at hex
    cases hg : jh.get? a with
    | none => rw [hg] at hex; cases hex
    | some obj =>
      rw [hg] at hex
      cases obj with
      | «instance» cls fields =>
        cases fields with
        | nil => simp only at hex; cases hex
        | cons f0 restF =>
          cases f0 with
          | mk fn fv =>
            cases restF with
            | cons _ _ => simp only at hex; cases hex
            | nil =>
              by_cases hfn : fn = "arr"
              · subst hfn
                cases fv with
                | heapRef arrAddr =>
                  simp only at hex
                  cases harr : jh.get? arrAddr with
                  | none => rw [harr] at hex; cases hex
                  | some aobj =>
                    rw [harr] at hex
                    cases aobj with
                    | objArray ec elems =>
                      simp only at hex
                      have hrec : ∀ (es : List (Jvm.JvmVal Algorithm.JvmVerification.AlgExt)) (cs : List Coord),
                          es.mapM (fun | .ext (.intOffset p) => some (unpackCoord p) | _ => none) = some cs →
                          ∃ l : List (Int32 × Int32), GolStep.enc l = es ∧ coordsOfInt32 l = cs := by
                        intro es
                        induction es with
                        | nil =>
                          intro cs h
                          simp only [List.mapM_nil, pure, Option.some.injEq] at h
                          exact ⟨[], rfl, h⟩
                        | cons e rest ih =>
                          intro cs h
                          cases e with
                          | ext ev =>
                            cases ev with
                            | intOffset p =>
                              simp only [List.mapM_cons, bind] at h
                              cases hrest : rest.mapM (fun | .ext (.intOffset p) => some (unpackCoord p) | _ => none) with
                              | none => rw [hrest] at h; cases h
                              | some cs' =>
                                rw [hrest] at h
                                simp only [Option.bind_some, pure, Option.some.injEq] at h
                                obtain ⟨l', hl', hc'⟩ := ih cs' hrest
                                refine ⟨unpackCoord32 p :: l', ?_, ?_⟩
                                · change GolStep.encV (unpackCoord32 p) :: GolStep.enc l' = _
                                  rw [hl']
                                  exact congrArg (· :: rest)
                                    (congrArg (fun x => Jvm.JvmVal.ext (Algorithm.JvmVerification.AlgExt.intOffset x))
                                      (packCoord32_unpackCoord32 p))
                                · change ((unpackCoord32 p).1.toInt, (unpackCoord32 p).2.toInt) :: coordsOfInt32 l' = cs
                                  rw [hc', ← h]
                                  rfl
                            | _ => simp [List.mapM_cons] at h
                          | _ => simp [List.mapM_cons] at h
                      obtain ⟨l, hlEnc, hlCoords⟩ := hrec elems.toList cells hex
                      have harr' : jh.get? arrAddr = some (.objArray ec (GolStep.enc l).toArray) := by
                        rw [hlEnc, Array.toArray_toList]; exact harr
                      exact ⟨a, cls, arrAddr, ec, l, rfl, ⟨hg, harr'⟩, hlCoords⟩
                    | _ => simp only at hex; cases hex
                | _ => simp only at hex; cases hex
              · simp [hfn] at hex
      | _ => simp only at hex; cases hex
  | _ => cases hex

/-- Domain for `GameOfLifeStepKt.stepGenerations` with population bound `P`. -/
def stepGenerationsDomain (P : Nat) (cells : List Coord) (n : Nat) : Prop :=
  cells.Nodup ∧
  n < 2 ^ 31 ∧
  (∀ c ∈ cells, InInt32Margin n c) ∧
  (∀ j < n, (stepGenerationsLoop j (cells.map fun c => (Int32.ofInt c.1, Int32.ofInt c.2))).length ≤ P)

/-- Cross-module contract discharge: the compiled JVM bytecode `GameOfLifeStepKt.stepGenerations`
satisfies `ComposeLife.Algorithm.Contract.StepCellStateContract`. -/
theorem stepGenerations_satisfies_contract
    (resolveProg : String → Option (List Algorithm.JvmVerification.JvmInstr))
    (hr : resolveProg GolStep.stepGenerationTag = some GameOfLifeStepKt_stepGeneration_prog)
    (d P : Nat) (h9 : 9 * P < 2 ^ 32) :
    StepCellStateContract
      golSetsValid
      extractGolSetCoords
      (fun csVal n jh hp =>
        (Jvm.runJvmRes
          (Algorithm.JvmVerification.mkAlgKotlinHooks resolveProg (d + 1) (2000 * (P + 1)))
          (14 * n + 8)
          GameOfLifeStepKt_stepGenerations_prog
          (Jvm.initJvmState [(0, csVal), (1, .i32 (Int32.ofInt (n : Int)).toUInt32)] (.i32 0) hp jh)).map
          fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (stepGenerationsDomain P) := by
  intro csVal cells n jh hp hinv hex hdom
  obtain ⟨a, cls, arr, ec, l, rfl, hcoll, hcoords⟩ := isColl_of_extractGolSetCoords hex
  have hcls : cls = "java/util/Set" ∨ cls = "java/util/LinkedHashSet" := hinv a cls arr hcoll.1
  rcases hdom with ⟨hndCells, hn31, hmarginCells, hP⟩
  have hndL : l.Nodup := by
    rw [← hcoords] at hndCells
    exact nodup_of_map _ hndCells
  have hmarginL : ∀ p ∈ l, InInt32Margin n (p.1.toInt, p.2.toInt) := by
    intro p hp
    exact hmarginCells (p.1.toInt, p.2.toInt) (hcoords ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hround : cells.map (fun c => (Int32.ofInt c.1, Int32.ofInt c.2)) = l := by
    rw [← hcoords]
    unfold coordsOfInt32
    rw [List.map_map]
    have hfun : ((fun c : Coord => (Int32.ofInt c.1, Int32.ofInt c.2)) ∘
        fun p : Int32 × Int32 => (p.1.toInt, p.2.toInt)) = id := by
      funext p
      rcases p with ⟨x, y⟩
      simp [Int32.ofInt_toInt]
    rw [hfun, List.map_id]
  rw [hround] at hP
  let step32 : Int32 := Int32.ofInt (n : Int)
  have hstepToInt : step32.toInt = (n : Int) := int32_ofInt_toInt_of_range (by omega) (by omega)
  have hstepToNat : step32.toInt.toNat = n := by rw [hstepToInt]; exact Int.toNat_natCast n
  have hP' : ∀ j < step32.toInt.toNat, (stepGenerationsLoop j l).length ≤ P := by
    rw [hstepToNat]; exact hP
  obtain ⟨r, rcls, ra, rec, endSt, hrun, hcr, _, _⟩ :=
    stepGenerations_equiv resolveProg hr d (2000 * (P + 1)) (14 * n + 8) l step32 hndL P hP' h9
      (Nat.le_refl _) (by rw [hstepToNat]; exact Nat.le_refl _) jh hp a arr cls ec hcoll hcls
  have hstepModel : stepGenerationsModel l step32 = stepGenerationsLoop n l := by
    unfold stepGenerationsModel
    rw [hstepToInt]
    by_cases h0 : n = 0
    · subst h0; rfl
    · have hnot : ¬ ((n : Int) ≤ 0) := by omega
      simp only [hnot, ↓reduceIte, Int.toNat_natCast]
  rw [hstepModel] at hcr
  refine ⟨.heapRef r, endSt.jvmHeap, endSt.heap, coordsOfInt32 (stepGenerationsLoop n l), ?_, ?_, ?_⟩
  · dsimp only
    rw [hrun]
    rfl
  · exact extractGolSetCoords_of_isColl hcr
  · rw [← hcoords]
    exact stepGenerationsLoop_eq_conwayIterate n l hmarginL

/-- Extract `List Coord` from `NaiveExt.cellState` in `NaiveGameOfLifeAlgorithm`'s verification harness. -/
def extractNaiveCellStateCoords (_jh : Jvm.JvmHeap NaiveExt) : NaiveVal → Option (List Coord)
  | .ext (.cellState cells) => some (unpackCells cells)
  | _ => none

/-- Domain for `NaiveGameOfLifeAlgorithm.computeGenerationWithStep`: distinct cells within `Int32` margin `n`
and step count `n < 2 ^ 32`. -/
def naiveStepDomain (cells : List Coord) (n : Nat) : Prop :=
  cells.Nodup ∧ n < 2 ^ 32 ∧ ∀ c ∈ cells, InInt32Margin n c

/-- Cross-module contract discharge: the compiled JVM bytecode `NaiveGameOfLifeAlgorithm.computeGenerationWithStep`
(whose single-step `computeNextGeneration` is independently verified by `naiveAlgo_computeNextGeneration_equiv`)
satisfies `ComposeLife.Algorithm.Contract.StepCellStateContract`. -/
theorem naiveAlgo_computeGenerationWithStep_satisfies_contract (d cont : Nat) :
    StepCellStateContract
      (fun (_ : Jvm.JvmHeap NaiveExt) (hp : NaiveHeap) =>
        hp.nextGenFn = naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel)
      extractNaiveCellStateCoords
      (fun csVal n _jh hp =>
        let (selfAddr, jh0) := ({} : Jvm.JvmHeap NaiveExt).alloc
          (.instance "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
            [("dispatchers", .ext (.dispatchers d))])
        (Jvm.runJvm (naiveWithContextHooks (20 * n + 15)) 20
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
          (initNaiveState
            [(0, .heapRef selfAddr), (1, csVal), (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation cont))]
            hp jh0)).map
          fun ret => (ret, jh0, hp))
      naiveStepDomain := by
  intro csVal cells n _jh hp hnext hex hdom
  cases csVal with
  | ext ev =>
    cases ev with
    | cellState packed =>
      simp only [extractNaiveCellStateCoords, Option.some.injEq] at hex
      subst hex
      rcases hdom with ⟨hndUnpack, hn32, hmargin⟩
      have hndPacked : packed.Nodup := nodup_of_map unpackCoord hndUnpack
      have hstepToNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' hn32
      let jh0 := (({} : Jvm.JvmHeap NaiveExt).alloc
        (.instance "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
          [("dispatchers", .ext (.dispatchers d))])).2
      have heval := naiveAlgo_computeGenerationWithStep_equiv d packed (UInt32.ofNat n) cont hp
      dsimp only at heval ⊢
      rw [hstepToNat, hnext] at heval
      refine ⟨.ext (.cellState (naiveStepN (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel) n packed)),
        jh0, hp,
        unpackCells (naiveStepN (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel) n packed),
        ?_, rfl, ?_⟩
      · exact congrArg (Option.map fun ret => (ret, jh0, hp)) heval
      · exact naiveStepN_nextGen_eq_conwayIterate n packed hndPacked hmargin
    | _ => simp [extractNaiveCellStateCoords] at hex
  | _ => simp [extractNaiveCellStateCoords] at hex

/-- Cross-module contract discharge: the compiled JVM bytecode `NaiveGameOfLifeAlgorithm.computeNextGeneration`
satisfies single-step `ComposeLife.Algorithm.Contract.StepCellStateContract` (for `generationsPerStep = 1`). -/
theorem naiveAlgo_computeNextGeneration_satisfies_contract :
    StepCellStateContract
      (fun (_ : Jvm.JvmHeap NaiveExt) (_ : NaiveHeap) => True)
      extractNaiveCellStateCoords
      (fun csVal _n _jh hp =>
        match csVal with
        | .ext (.cellState packed) =>
          let moore := Geometry.KotlinModel.getMooreNeighborsModel
          let cands := dedupU64 (dedupU64 (packed.flatMap moore) ++ packed)
          (Jvm.runJvm naiveLoopHooks (21 * packed.length + 44 * cands.length + 70)
            NaiveGameOfLifeAlgorithm_computeNextGeneration_prog
            (initNaiveState [(0, .heapRef 0), (1, .ext (.cellState packed))] { mooreFn := moore } {})).map
            fun ret => (ret, {}, hp)
        | _ => none)
      (fun cells n => n = 1 ∧ cells.Nodup ∧ cells.length < 4294967296 ∧ ∀ c ∈ cells, InInt32Margin 1 c) := by
  intro csVal cells n _jh hp _ hex hdom
  cases csVal with
  | ext ev =>
    cases ev with
    | cellState packed =>
      simp only [extractNaiveCellStateCoords, Option.some.injEq] at hex
      subst hex
      rcases hdom with ⟨rfl, hndUnpack, hlenUnpack, hmargin⟩
      have hndPacked : packed.Nodup := nodup_of_map unpackCoord hndUnpack
      have hlenPacked : packed.length < 4294967296 := by simpa [unpackCells] using hlenUnpack
      have heval := naiveAlgo_computeNextGeneration_equiv
        Geometry.KotlinModel.getMooreNeighborsModel packed hndPacked hlenPacked
      dsimp only at heval ⊢
      refine ⟨.ext (.cellState (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel packed)),
        {}, hp,
        unpackCells (naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel packed),
        ?_, rfl, ?_⟩
      · simp [heval]
      · rw [conwayIterate_one]
        exact naiveNextGenerationModel_eq_conwayNextGen packed hndPacked hmargin
    | _ => simp [extractNaiveCellStateCoords] at hex
  | _ => simp [extractNaiveCellStateCoords] at hex

-- =========================================================================
-- Part 5: JVM Bytecode Discharge of `CellStateOpsContract`
-- =========================================================================

/-- Extract packed `List UInt64` from a `CellStateImpl` instance on `CellState`'s JVM heap. -/
def extractCsPackedCells (jh : Jvm.JvmHeap CellStateExt) : CsVal → Option (List UInt64)
  | .heapRef addr =>
    match csGetField? jh addr "com/alexvanyo/composelife/model/CellStateImpl" "aliveCells" with
    | some (.heapRef setAddr) =>
      match getCsCol? jh setAddr with
      | some elems =>
        elems.toList.mapM fun
          | .ext (.boxedIntOffset p) => some p
          | _ => none
      | none => none
    | _ => none
  | _ => none

/-- Extract `List Coord` from a `CellStateImpl` instance on `CellState`'s JVM heap. -/
def extractCsCoords (jh : Jvm.JvmHeap CellStateExt) (v : CsVal) : Option (List Coord) :=
  (extractCsPackedCells jh v).map unpackCells

/-- Extract `(left, top, right, bottom)` from an `IntRect` instance on `CellState`'s JVM heap. -/
def extractCsIntRect (jh : Jvm.JvmHeap CellStateExt) : CsVal → Option (Int × Int × Int × Int)
  | .heapRef addr =>
    match csGetField? jh addr "androidx/compose/ui/unit/IntRect" "left",
          csGetField? jh addr "androidx/compose/ui/unit/IntRect" "top",
          csGetField? jh addr "androidx/compose/ui/unit/IntRect" "right",
          csGetField? jh addr "androidx/compose/ui/unit/IntRect" "bottom" with
    | some (.i32 l), some (.i32 t), some (.i32 r), some (.i32 b) =>
      some (l.toInt32.toInt, t.toInt32.toInt, r.toInt32.toInt, b.toInt32.toInt)
    | _, _, _, _ => none
  | _ => none

private theorem mapM_unbox_csBox (ps : List UInt64) :
    (ps.map csBoxIntOffset).mapM (fun | .ext (.boxedIntOffset p) => some p | _ => none) = some ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih => simp [csBoxIntOffset, ih]

private theorem unpackCells_contains (ps : List UInt64) (p : UInt64) :
    (unpackCells ps).contains (unpackCoord p) = ps.contains p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, unpackCells, List.mem_map]
  exact ⟨fun ⟨q, hq, heq⟩ => unpackCoord_inj heq ▸ hq, fun h => ⟨p, h, rfl⟩⟩

private theorem unpackCells_withCellModel (ps : List UInt64) (p : UInt64) (isAlive : Bool) :
    unpackCells (withCellModel ps p isAlive) = withCell (unpackCells ps) (unpackCoord p) isAlive := by
  unfold withCellModel withCell
  cases isAlive
  · simp only [Bool.false_eq_true, ↓reduceIte, unpackCells]
    induction ps with
    | nil => rfl
    | cons x rest ih =>
      simp only [List.filter_cons, List.map_cons]
      have hne : (x != p) = (unpackCoord x != unpackCoord p) := by
        apply Bool.eq_iff_iff.mpr
        simp only [bne_iff_ne, ne_eq]
        exact ⟨fun h heq => h (unpackCoord_inj heq), fun h heq => h (heq ▸ rfl)⟩
      rw [hne]
      cases (unpackCoord x != unpackCoord p) <;> simp [ih]
  · simp only [↓reduceIte, unpackCells_contains]
    cases ps.contains p <;> simp [unpackCells]

private theorem unpackCells_union_foldl (b a : List UInt64) :
    unpackCells (b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a) =
      unionCells (unpackCells a) (unpackCells b) := by
  unfold unionCells
  induction b generalizing a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, unpackCells, List.map_cons]
    have hc : (List.map unpackCoord a).contains (unpackCoord x) = a.contains x :=
      unpackCells_contains a x
    rw [hc]
    cases a.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have happ : List.map unpackCoord a ++ [unpackCoord x] = unpackCells (a ++ [x]) := by
        simp [unpackCells]
      rw [happ]
      exact ih (a ++ [x])
    · simp only [↓reduceIte]
      exact ih a

private theorem unpackCells_subtract (a b : List UInt64) :
    unpackCells (a.filter fun x => !b.contains x) =
      subtractCells (unpackCells a) (unpackCells b) := by
  unfold subtractCells unpackCells
  induction a with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.filter_cons, List.map_cons]
    have hc : (List.map unpackCoord b).contains (unpackCoord x) = b.contains x :=
      unpackCells_contains b x
    rw [hc]
    cases b.contains x
    · simp only [Bool.not_false, ↓reduceIte, List.map_cons, ih]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ih]

private theorem foldl_min_toInt (f : UInt64 → Int32) (cs : List UInt64) (init : Int32) :
    (cs.foldl (fun m p => if f p < m then f p else m) init).toInt =
      cs.foldl (fun m p => if (f p).toInt < m then (f p).toInt else m) init.toInt := by
  induction cs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hlt : (f x < init) ↔ ((f x).toInt < init.toInt) := Int32.lt_iff_toInt_lt
    by_cases h : f x < init
    · have h' : (f x).toInt < init.toInt := hlt.mp h
      simp [h, h', ih]
    · have h' : ¬ (f x).toInt < init.toInt := fun hlt' => h (hlt.mpr hlt')
      simp [h, h', ih]

private theorem foldl_max_toInt (f : UInt64 → Int32) (cs : List UInt64) (init : Int32) :
    (cs.foldl (fun m p => if m < f p then f p else m) init).toInt =
      cs.foldl (fun m p => if m < (f p).toInt then (f p).toInt else m) init.toInt := by
  induction cs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hlt : (init < f x) ↔ (init.toInt < (f x).toInt) := Int32.lt_iff_toInt_lt
    by_cases h : init < f x
    · have h' : init.toInt < (f x).toInt := hlt.mp h
      simp [h, h', ih]
    · have h' : ¬ init.toInt < (f x).toInt := fun hlt' => h (hlt.mpr hlt')
      simp [h, h', ih]

private theorem foldl_max_lt_bound (f : UInt64 → Int32) (cs : List UInt64) (init : Int32) (B : Int)
    (hinit : init.toInt < B) (hcs : ∀ p ∈ cs, (f p).toInt < B) :
    (cs.foldl (fun m p => if m < f p then f p else m) init).toInt < B := by
  induction cs generalizing init with
  | nil => exact hinit
  | cons x rest ih =>
    simp only [List.foldl_cons]
    have hx : (f x).toInt < B := hcs x (by simp)
    have hrest : ∀ p ∈ rest, (f p).toInt < B := fun p hp => hcs p (by simp [hp])
    split
    · exact ih (f x) hx hrest
    · exact ih init hinit hrest

private theorem int32_add_one_toInt_of_lt {x : Int32} (hlt : x.toInt < 2147483647) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : Int32).toInt = 1 := by decide
  have hr := int32_toInt_range x
  rw [Int32.toInt_add, h1]
  have := int32_ofInt_toInt_of_range (z := x.toInt + 1) (by omega) (by omega)
  rw [Int32.toInt_ofInt] at this
  simpa [Int.bmod] using this

private theorem boundingBoxModel_eq_boundingBoxCells
    (cells : List UInt64)
    (hlt : ∀ c ∈ unpackCells cells, c.1 < 2147483647 ∧ c.2 < 2147483647) :
    let bb := boundingBoxModel cells
    (bb.1.toInt, bb.2.1.toInt, bb.2.2.1.toInt, bb.2.2.2.toInt) =
      boundingBoxCells (unpackCells cells) := by
  cases cells with
  | nil => rfl
  | cons c cs =>
    dsimp only [boundingBoxModel, boundingBoxCells, unpackCells, List.map_cons]
    have hminX : (cs.foldl (fun m p => if cellOffsetX p < m then cellOffsetX p else m) (cellOffsetX c)).toInt =
        (cs.map unpackCoord).foldl (fun m p => if p.1 < m then p.1 else m) (unpackCoord c).1 := by
      rw [foldl_min_toInt, List.foldl_map]; rfl
    have hminY : (cs.foldl (fun m p => if cellOffsetY p < m then cellOffsetY p else m) (cellOffsetY c)).toInt =
        (cs.map unpackCoord).foldl (fun m p => if p.2 < m then p.2 else m) (unpackCoord c).2 := by
      rw [foldl_min_toInt, List.foldl_map]; rfl
    have hmaxXBase : (cs.foldl (fun m p => if m < cellOffsetX p then cellOffsetX p else m) (cellOffsetX c)).toInt =
        (cs.map unpackCoord).foldl (fun m p => if m < p.1 then p.1 else m) (unpackCoord c).1 := by
      rw [foldl_max_toInt, List.foldl_map]; rfl
    have hmaxYBase : (cs.foldl (fun m p => if m < cellOffsetY p then cellOffsetY p else m) (cellOffsetY c)).toInt =
        (cs.map unpackCoord).foldl (fun m p => if m < p.2 then p.2 else m) (unpackCoord c).2 := by
      rw [foldl_max_toInt, List.foldl_map]; rfl
    have hcMem : unpackCoord c ∈ unpackCells (c :: cs) := List.mem_cons_self
    have hcsMem : ∀ p ∈ cs, unpackCoord p ∈ unpackCells (c :: cs) := fun p hp =>
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hmaxXLt : (cs.foldl (fun m p => if m < cellOffsetX p then cellOffsetX p else m) (cellOffsetX c)).toInt < 2147483647 :=
      foldl_max_lt_bound cellOffsetX cs (cellOffsetX c) 2147483647
        (hlt _ hcMem).1 (fun p hp => (hlt _ (hcsMem p hp)).1)
    have hmaxYLt : (cs.foldl (fun m p => if m < cellOffsetY p then cellOffsetY p else m) (cellOffsetY c)).toInt < 2147483647 :=
      foldl_max_lt_bound cellOffsetY cs (cellOffsetY c) 2147483647
        (hlt _ hcMem).2 (fun p hp => (hlt _ (hcsMem p hp)).2)
    rw [int32_add_one_toInt_of_lt hmaxXLt, int32_add_one_toInt_of_lt hmaxYLt,
        hminX, hminY, hmaxXBase, hmaxYBase]
    rfl

/-- Bounding-box domain for `CellState.getBoundingBox`: fewer than `2 ^ 32` cells and coordinates
strictly below `Int32.maxValue` so `max + 1` does not overflow signed 32-bit integers. -/
def cellStateBoundingBoxDomain (cells : List Coord) : Prop :=
  cells.length < 2 ^ 32 ∧ ∀ c ∈ cells, c.1 < 2147483647 ∧ c.2 < 2147483647

/-- Cross-module contract discharge: the compiled JVM bytecode of `CellState.withCell`, `CellState.union`,
`CellState.subtract`, and `CellState.getBoundingBox` satisfies `ComposeLife.Algorithm.Contract.CellStateOpsContract`. -/
theorem cellState_ops_satisfies_contract :
    CellStateOpsContract
      (fun (_ : Jvm.JvmHeap CellStateExt) (_ : Unit) => True)
      extractCsCoords
      extractCsIntRect
      (fun csVal p isAlive jh _ =>
        match extractCsPackedCells jh csVal with
        | some cells =>
          let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
          let (c1, h1) := h0.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
          (Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog
            (Jvm.initJvmState [(0, .heapRef c1), (1, .i64 p), (3, .i32 (if isAlive then 1 else 0))] (.i32 0) () h1)).map
            fun (v, st') => (v, st'.jvmHeap, ())
        | none => none)
      (fun csA csB jh _ =>
        match extractCsPackedCells jh csA, extractCsPackedCells jh csB with
        | some a, some b =>
          let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
          let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
          let (c1, h2) := h1.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
          let (c2, h3) := h2.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s2)])
          (Jvm.runJvmRes cellStateHooks 30 CellState_union_prog
            (Jvm.initJvmState [(0, .heapRef c1), (1, .heapRef c2)] (.i32 0) () h3)).map
            fun (v, st') => (v, st'.jvmHeap, ())
        | _, _ => none)
      (fun csA csB jh _ =>
        match extractCsPackedCells jh csA, extractCsPackedCells jh csB with
        | some a, some b =>
          let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
          let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
          let (c1, h2) := h1.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
          let (c2, h3) := h2.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s2)])
          (Jvm.runJvmRes cellStateHooks 30 CellState_subtract_prog
            (Jvm.initJvmState [(0, .heapRef c1), (1, .heapRef c2)] (.i32 0) () h3)).map
            fun (v, st') => (v, st'.jvmHeap, ())
        | _, _ => none)
      (fun csVal jh _ =>
        match extractCsPackedCells jh csVal with
        | some cells =>
          let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
          let (c1, h1) := h0.alloc (.instance "com/alexvanyo/composelife/model/CellStateImpl" [("aliveCells", .heapRef s1)])
          let fuel := match cells with | [] => 40 | _ :: rest => 76 * rest.length + 140
          (Jvm.runJvmRes cellStateHooks fuel CellState_getBoundingBox_prog
            (Jvm.initJvmState [(0, .heapRef c1)] (.i32 0) () h1)).map
            fun (v, st') => (v, st'.jvmHeap, ())
        | none => none)
      cellStateBoundingBoxDomain where
  withCell_ok := by
    intro csVal cells p isAlive jh _ _ hex
    unfold extractCsCoords at hex
    cases hp : extractCsPackedCells jh csVal with
    | none => rw [hp] at hex; cases hex
    | some packed =>
      rw [hp] at hex
      simp only [Option.map_some, Option.some.injEq] at hex
      subst hex
      obtain ⟨csAddr, resSet, endSt, hrun, hfield, hcol⟩ := cellState_withCell_equiv packed p isAlive
      have hfield' : csGetField? endSt.jvmHeap csAddr "com/alexvanyo/composelife/model/CellStateImpl" "aliveCells" =
          some (.heapRef resSet) := hfield
      refine ⟨.heapRef csAddr, endSt.jvmHeap, (), unpackCells (withCellModel packed p isAlive), ?_, ?_, ?_⟩
      · exact congrArg (Option.map fun (v, st') => (v, st'.jvmHeap, ())) hrun
      · unfold extractCsCoords extractCsPackedCells
        dsimp only
        rw [hfield']; dsimp only; rw [hcol]; dsimp only; rw [mapM_unbox_csBox]; rfl
      · rw [unpackCells_withCellModel]
  union_ok := by
    intro csA csB a b jh _ _ hexA hexB
    unfold extractCsCoords at hexA hexB
    cases hpA : extractCsPackedCells jh csA with
    | none => rw [hpA] at hexA; cases hexA
    | some pa =>
      cases hpB : extractCsPackedCells jh csB with
      | none => rw [hpB] at hexB; cases hexB
      | some pb =>
        rw [hpA] at hexA; rw [hpB] at hexB
        simp only [Option.map_some, Option.some.injEq] at hexA hexB
        subst hexA; subst hexB
        obtain ⟨csAddr, resSet, endSt, hrun, hfield, hcol⟩ := cellState_union_equiv pa pb
        have hfield' : csGetField? endSt.jvmHeap csAddr "com/alexvanyo/composelife/model/CellStateImpl" "aliveCells" =
            some (.heapRef resSet) := hfield
        let resPacked := pb.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) pa
        refine ⟨.heapRef csAddr, endSt.jvmHeap, (), unpackCells resPacked, ?_, ?_, ?_⟩
        · exact congrArg (Option.map fun (v, st') => (v, st'.jvmHeap, ())) hrun
        · unfold extractCsCoords extractCsPackedCells
          dsimp only
          rw [hfield']; dsimp only; rw [hcol]; dsimp only; rw [mapM_unbox_csBox]; rfl
        · rw [unpackCells_union_foldl]
  subtract_ok := by
    intro csA csB a b jh _ _ hexA hexB
    unfold extractCsCoords at hexA hexB
    cases hpA : extractCsPackedCells jh csA with
    | none => rw [hpA] at hexA; cases hexA
    | some pa =>
      cases hpB : extractCsPackedCells jh csB with
      | none => rw [hpB] at hexB; cases hexB
      | some pb =>
        rw [hpA] at hexA; rw [hpB] at hexB
        simp only [Option.map_some, Option.some.injEq] at hexA hexB
        subst hexA; subst hexB
        obtain ⟨csAddr, resSet, endSt, hrun, hfield, hcol⟩ := cellState_subtract_equiv pa pb
        have hfield' : csGetField? endSt.jvmHeap csAddr "com/alexvanyo/composelife/model/CellStateImpl" "aliveCells" =
            some (.heapRef resSet) := hfield
        let resPacked := pa.filter fun x => !pb.contains x
        refine ⟨.heapRef csAddr, endSt.jvmHeap, (), unpackCells resPacked, ?_, ?_, ?_⟩
        · exact congrArg (Option.map fun (v, st') => (v, st'.jvmHeap, ())) hrun
        · unfold extractCsCoords extractCsPackedCells
          dsimp only
          rw [hfield']; dsimp only; rw [hcol]; dsimp only; rw [mapM_unbox_csBox]; rfl
        · rw [unpackCells_subtract]
  boundingBox_ok := by
    intro csVal cells jh _ _ hex hdom
    unfold extractCsCoords at hex
    cases hp : extractCsPackedCells jh csVal with
    | none => rw [hp] at hex; cases hex
    | some packed =>
      rw [hp] at hex
      simp only [Option.map_some, Option.some.injEq] at hex
      subst hex
      cases packed with
      | nil =>
        obtain ⟨rectAddr, endSt, hrun, hL, hT, hR, hB⟩ := cellState_getBoundingBox_empty_equiv
        have hL' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "left" = some (.i32 0) := hL
        have hT' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "top" = some (.i32 0) := hT
        have hR' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "right" = some (.i32 0) := hR
        have hB' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "bottom" = some (.i32 0) := hB
        refine ⟨.heapRef rectAddr, endSt.jvmHeap, (), ?_, ?_⟩
        · exact congrArg (Option.map fun (v, st') => (v, st'.jvmHeap, ())) hrun
        · unfold extractCsIntRect
          dsimp only
          rw [hL', hT', hR', hB']; rfl
      | cons p0 rest =>
        have hlen : (p0 :: rest).length < 2 ^ 32 := by simpa [unpackCells] using hdom.1
        obtain ⟨rectAddr, endSt, hrun, hL, hT, hR, hB⟩ := cellState_getBoundingBox_nonEmpty_equiv p0 rest hlen
        let bb := boundingBoxModel (p0 :: rest)
        have hL' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "left" = some (.i32 bb.1.toUInt32) := hL
        have hT' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "top" = some (.i32 bb.2.1.toUInt32) := hT
        have hR' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "right" = some (.i32 bb.2.2.1.toUInt32) := hR
        have hB' : csGetField? endSt.jvmHeap rectAddr "androidx/compose/ui/unit/IntRect" "bottom" = some (.i32 bb.2.2.2.toUInt32) := hB
        refine ⟨.heapRef rectAddr, endSt.jvmHeap, (), ?_, ?_⟩
        · exact congrArg (Option.map fun (v, st') => (v, st'.jvmHeap, ())) hrun
        · unfold extractCsIntRect
          dsimp only
          rw [hL', hT', hR', hB']
          dsimp only
          have hbb := boundingBoxModel_eq_boundingBoxCells (p0 :: rest) hdom.2
          have hrt : ∀ z : Int32, z.toUInt32.toInt32 = z := fun z => by cases z; rfl
          rw [hrt bb.1, hrt bb.2.1, hrt bb.2.2.1, hrt bb.2.2.2]
          exact congrArg some hbb

-- =========================================================================
-- Part 6: JVM Bytecode Discharge of `RleRoundTripContract`
-- =========================================================================

private def mapLeanRLEWarning : Algorithm.RLEWarning → RLEWarningVal
  | .emptyFile => .emptyFile
  | .duplicateOffset _ x y => .duplicateOffset x.toUInt32 y.toUInt32
  | .unexpectedChar li ci cp => .unexpectedChar cp li ci
  | .unexpectedInput li ci inp => .unexpectedInput inp li ci
  | .charAfterEnd li ci cp => .charAfterEnd cp li ci

private def mapLeanRLEStatus : Algorithm.RLEStatus → RLEStatusVal
  | .ok => .ok
  | .emptyFile => .emptyFile
  | .invalidHeader line => .invalidHeader line
  | .ruleNotSupported => .ruleNotSupported
  | .unexpectedInput inp li ci => .unexpectedInput inp li ci

/-- `SerBridgeEnv` wired directly to the formally verified Lean-compiled `Algorithm.serializeRLECells`
and `Algorithm.deserializeRLE` implementations. -/
def verifiedRleBridgeEnv : SerBridgeEnv :=
  { serializeRLECells := fun ks => (Algorithm.serializeRLECells ks.toArray).toList
    deserializeRLE := fun ls =>
      let r := Algorithm.deserializeRLE ls.toArray
      { warnings := r.warnings.toList.map mapLeanRLEWarning
        status := mapLeanRLEStatus r.status
        cells := r.cells.toList } }

private def rleSerHeap : Jvm.JvmHeap SerBridgeExt :=
  { objects := #[.instance "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer" []] }

/-- Extract `List Coord` from a `SerBridgeExt.cellState` value. -/
def extractSbCellStateCoords (_jh : Jvm.JvmHeap SerBridgeExt) : SBVal → Option (List Coord)
  | .ext (.cellState cells) => some (unpackCells cells)
  | _ => none

/-- Extract the serialized RLE lines from `RunLengthEncodedCellStateSerializer.serializeToString`'s
returned `Sequence<String>` value. -/
def extractSbMappedLines (_jh : Jvm.JvmHeap SerBridgeExt) : SBVal → Option (List String)
  | .ext (.mappedSeq elems _) => elems.mapM id
  | _ => none

/-- Extract `List Coord` from a `DeserializationResult.Successful` heap object returned by
`RunLengthEncodedCellStateSerializer.deserializeToCellState`. -/
def extractSbDeserCoords (jh : Jvm.JvmHeap SerBridgeExt) : SBVal → Option (List Coord)
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance _ fields) =>
      match (fields.find? (fun (f, _) => f == "cellState")).map Prod.snd with
      | some (.ext (.cellState cells)) => some (unpackCells cells)
      | _ => none
    | _ => none
  | _ => none

private theorem mapM_id_map_some (lines : List String) :
    (lines.map some).mapM id = some lines := by
  induction lines with
  | nil => rfl
  | cons l ls ih => simp [ih]

private theorem leanCellKeyFromOffset_eq_cellBits (p : UInt64) :
    leanCellKeyFromOffset p = Algorithm.cellBits (unpackCoord32 p) := by
  unfold leanCellKeyFromOffset Algorithm.cellBits Algorithm.cellKey unpackCoord32
    unpackIntOffsetX unpackIntOffsetY
  cases p with | ofBitVec pb =>
  apply UInt64.eq_of_toBitVec_eq
  let hi64 : BitVec 64 := (pb.ushiftRight 32).setWidth 32 |>.setWidth 64
  let lo64 : BitVec 64 := (pb.setWidth 32).setWidth 64
  show (hi64 <<< (32 : Nat)) ||| lo64 = (hi64 <<< (32 : Nat)) + (lo64 &&& 0xFFFFFFFF#64)
  have hloMask : lo64 &&& 0xFFFFFFFF#64 = lo64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : lo64.toNat < 2 ^ 32 := by
      dsimp only [lo64]
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      have : pb.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
      omega
    have hmod : lo64.toNat % 2 ^ 32 = lo64.toNat := Nat.mod_eq_of_lt hlt
    rw [BitVec.toNat_and]
    have hland : lo64.toNat &&& (0xFFFFFFFF#64).toNat = lo64.toNat % 2 ^ 32 := by
      change lo64.toNat &&& (2 ^ 32 - 1) = lo64.toNat % 2 ^ 32
      exact Nat.and_two_pow_sub_one_eq_mod lo64.toNat 32
    rw [hland, hmod]
  rw [hloMask]
  have hdisj : (hi64 <<< (32 : Nat)) &&& lo64 = 0#64 := by
    ext j hj
    by_cases h32 : j < 32
    · simp [BitVec.getElem_and, BitVec.getElem_shiftLeft, h32]
    · simp [lo64, BitVec.getElem_and, BitVec.getElem_setWidth, h32]
  exact (BitVec.add_eq_or_of_and_eq_zero _ _ hdisj).symm

private theorem sbHashSetAcc_mem (ks acc : List UInt64) (p : UInt64) :
    p ∈ sbHashSetAcc acc ks ↔ p ∈ acc ∨ ∃ k ∈ ks, offsetFromLeanCellKey k = p := by
  induction ks generalizing acc with
  | nil => simp [sbHashSetAcc]
  | cons k rest ih =>
    simp only [sbHashSetAcc, List.mem_cons]
    rw [ih]
    by_cases hc : acc.contains (offsetFromLeanCellKey k)
    · simp only [hc, ↓reduceIte]
      constructor
      · rintro (h | ⟨k', hk', heq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k', Or.inr hk', heq⟩
      · rintro (h | ⟨k', rfl | hk', heq⟩)
        · exact Or.inl h
        · rw [← heq]; exact Or.inl (List.contains_iff_mem.mp hc)
        · exact Or.inr ⟨k', hk', heq⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
      constructor
      · rintro ((h | heq) | ⟨k', hk', heq⟩)
        · exact Or.inl h
        · exact Or.inr ⟨k, Or.inl rfl, heq.symm⟩
        · exact Or.inr ⟨k', Or.inr hk', heq⟩
      · rintro (h | ⟨k', rfl | hk', heq⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr heq.symm)
        · exact Or.inr ⟨k', hk', heq⟩

private theorem rle_deserialize_ok_emptyWarnings_equiv
    (env : SerBridgeEnv) (lines : List String) (keys : List UInt64)
    (hres : env.deserializeRLE lines = { warnings := [], status := .ok, cells := keys }) :
    ∃ addr endSt,
      Jvm.runJvmRes (sbHooks env) 200 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} rleSerHeap) =
        some (.heapRef addr, endSt) ∧
      extractSbDeserCoords endSt.jvmHeap (.heapRef addr) = some (unpackCells (sbHashSetAcc [] keys)) := by
  have stepDeser :
      Jvm.runJvmRes (sbHooks env) 200 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} rleSerHeap) =
      Jvm.runJvmRes (sbHooks env) 183 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
        { initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} rleSerHeap with
          pc := 17
          stack := [.ext (.rleResult (env.deserializeRLE lines))]
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} rleSerHeap).locals
            3 (.ext (.lineList lines))) 4 (.i32 0)) 5 (.ext (.lineList lines))
          jvmHeap := { objects := #[.instance "com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer" [],
                                    .objArray "java/lang/String" #[]] } } := rfl
  rw [stepDeser, hres]
  exact ⟨4, _, rfl, rfl⟩

private theorem rle_empty_roundTrip :
    Algorithm.deserializeRLE (Algorithm.serializeRLECells #[]) = ⟨.ok, #[], #[]⟩ := by
  decide +kernel

/-- Domain for RLE serialization round-trip: finite patterns with `< 2 ^ 31` live cells whose
bounding box has fewer than `2 ^ 25` cells (matching `Algorithm.rle_round_trip_cells`). -/
def rleRoundTripDomain (cells : List Coord) : Prop :=
  cells.length < 2 ^ 31 ∧
  (∀ c ∈ cells, ∀ d ∈ cells, ∀ e ∈ cells, ∀ f ∈ cells,
    64 * ((c.1 - d.1 + 1) * (e.2 - f.2 + 1)) < 2 ^ 31)

/-- Cross-module contract discharge: the compiled JVM bytecode of
`RunLengthEncodedCellStateSerializer.serializeToString` followed by
`RunLengthEncodedCellStateSerializer.deserializeToCellState` (wired to the formally verified
`Algorithm.serializeRLECells` and `Algorithm.deserializeRLE`) satisfies
`ComposeLife.Algorithm.Contract.RleRoundTripContract`. -/
theorem rleSerializer_satisfies_roundTrip_contract :
    RleRoundTripContract
      (fun (_ : Jvm.JvmHeap SerBridgeExt) (_ : SerBridgeHeap) => True)
      extractSbCellStateCoords
      extractSbMappedLines
      extractSbDeserCoords
      (fun csVal _jh hp =>
        (Jvm.runJvm (sbHooks verifiedRleBridgeEnv) 30 RunLengthEncodedCellStateSerializer_serializeToString_prog
          (initSBState [(0, .heapRef 0), (1, csVal)] {} rleSerHeap)).map
          fun ret => (ret, rleSerHeap, hp))
      (fun lines _jh _hp =>
        (Jvm.runJvmRes (sbHooks verifiedRleBridgeEnv) 200 RunLengthEncodedCellStateSerializer_deserializeToCellState_prog
          (initSBState [(0, .heapRef 0), (1, .ext (.lineSeq lines))] {} rleSerHeap)).map
          fun (v, st') => (v, st'.jvmHeap, st'.heap))
      rleRoundTripDomain := by
  intro csVal cells _jh hp _ hex hdom
  cases csVal with
  | ext ev =>
    cases ev with
    | cellState packed =>
      simp only [extractSbCellStateCoords, Option.some.injEq] at hex
      subst hex
      let serLines : List String := (Algorithm.serializeRLECells (packed.map leanCellKeyFromOffset).toArray).toList
      have hser := (serializer_rle_equiv verifiedRleBridgeEnv "" "" "" "" [] packed [] 0 0 0 0).2.2.1
      have hserRun :
          Jvm.runJvm (sbHooks verifiedRleBridgeEnv) 30 RunLengthEncodedCellStateSerializer_serializeToString_prog
            (initSBState [(0, .heapRef 0), (1, .ext (.cellState packed))] {} rleSerHeap) =
          some (.ext (.mappedSeq (serLines.map some)
            "REF_invokeStatic com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;")) :=
        hser
      cases packed with
      | nil =>
        have hdeserEnv : verifiedRleBridgeEnv.deserializeRLE serLines =
            { warnings := [], status := .ok, cells := [] } := by
          change ({ warnings := (Algorithm.deserializeRLE serLines.toArray).warnings.toList.map mapLeanRLEWarning
                    status := mapLeanRLEStatus (Algorithm.deserializeRLE serLines.toArray).status
                    cells := (Algorithm.deserializeRLE serLines.toArray).cells.toList } : RLEResultVal) = _
          have hserArr : serLines.toArray = Algorithm.serializeRLECells #[] := rfl
          rw [hserArr, rle_empty_roundTrip]
          rfl
        obtain ⟨addr, endSt, hdeserRun, hdeserExt⟩ :=
          rle_deserialize_ok_emptyWarnings_equiv verifiedRleBridgeEnv serLines [] hdeserEnv
        refine ⟨.ext (.mappedSeq (serLines.map some)
            "REF_invokeStatic com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;"),
          rleSerHeap, hp, serLines, .heapRef addr, endSt.jvmHeap, endSt.heap,
          unpackCells (sbHashSetAcc [] []), ?_, ?_, ?_, hdeserExt, ?_⟩
        · dsimp only; rw [hserRun]; rfl
        · exact mapM_id_map_some serLines
        · dsimp only; rw [hdeserRun]; rfl
        · exact cellSetEquivModOffset_refl []
      | cons p0 rest =>
        have hkeysEq : ((p0 :: rest).map leanCellKeyFromOffset).toArray =
            ((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits := by
          apply Array.ext'
          simp only [Array.toList_map, List.map_map]
          apply List.map_congr_left
          intro p _
          exact leanCellKeyFromOffset_eq_cellBits p
        have hne : ((p0 :: rest).map unpackCoord32).toArray.size ≠ 0 := by simp
        have hcs : ((p0 :: rest).map unpackCoord32).toArray.size < 2 ^ 31 := by
          simpa [unpackCells] using hdom.1
        have hsize : ∀ c ∈ ((p0 :: rest).map unpackCoord32).toArray,
            ∀ d ∈ ((p0 :: rest).map unpackCoord32).toArray,
            ∀ e ∈ ((p0 :: rest).map unpackCoord32).toArray,
            ∀ f ∈ ((p0 :: rest).map unpackCoord32).toArray,
            64 * ((c.1.toInt - d.1.toInt + 1) * (e.2.toInt - f.2.toInt + 1)) < 2 ^ 31 := by
          intro c hc d hd e he f hf
          have hmemU : ∀ q ∈ ((p0 :: rest).map unpackCoord32).toArray,
              (q.1.toInt, q.2.toInt) ∈ unpackCells (p0 :: rest) := by
            intro q hq
            have hq' : q ∈ (p0 :: rest).map unpackCoord32 := by simpa using hq
            rcases List.mem_map.mp hq' with ⟨p, hpMem, rfl⟩
            exact List.mem_map.mpr ⟨p, hpMem, rfl⟩
          exact hdom.2 (c.1.toInt, c.2.toInt) (hmemU c hc)
            (d.1.toInt, d.2.toInt) (hmemU d hd)
            (e.1.toInt, e.2.toInt) (hmemU e he)
            (f.1.toInt, f.2.toInt) (hmemU f hf)
        obtain ⟨hstat, hwarn, hrtCells⟩ :=
          Algorithm.rle_round_trip_cells ((p0 :: rest).map unpackCoord32).toArray hne hcs hsize
        have hdeserEnv : verifiedRleBridgeEnv.deserializeRLE serLines =
            { warnings := [], status := .ok,
              cells := (Algorithm.deserializeRLE (Algorithm.serializeRLECells (((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits))).cells.toList } := by
          have hserArr : serLines.toArray =
              Algorithm.serializeRLECells (((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits) := by
            show (Algorithm.serializeRLECells ((p0 :: rest).map leanCellKeyFromOffset).toArray).toList.toArray = _
            rw [Array.toArray_toList, hkeysEq]
          change ({ warnings := (Algorithm.deserializeRLE serLines.toArray).warnings.toList.map mapLeanRLEWarning
                    status := mapLeanRLEStatus (Algorithm.deserializeRLE serLines.toArray).status
                    cells := (Algorithm.deserializeRLE serLines.toArray).cells.toList } : RLEResultVal) = _
          rw [hserArr, hstat, hwarn]
          rfl
        obtain ⟨addr, endSt, hdeserRun, hdeserExt⟩ :=
          rle_deserialize_ok_emptyWarnings_equiv verifiedRleBridgeEnv serLines _ hdeserEnv
        refine ⟨.ext (.mappedSeq (serLines.map some)
            "REF_invokeStatic com/alexvanyo/composelife/model/RunLengthEncodedCellStateSerializer.serializeToString$lambda$0:(Ljava/lang/Object;)Ljava/lang/String;"),
          rleSerHeap, hp, serLines, .heapRef addr, endSt.jvmHeap, endSt.heap,
          unpackCells (sbHashSetAcc [] _), ?_, ?_, ?_, hdeserExt, ?_⟩
        · dsimp only; rw [hserRun]; rfl
        · exact mapM_id_map_some serLines
        · dsimp only; rw [hdeserRun]; rfl
        · apply cellSetEquivModOffset_of_gridEq
          intro coord
          unfold gridOfCells unpackCells
          apply Bool.eq_iff_iff.mpr
          simp only [List.contains_iff_mem, List.mem_map]
          constructor
          · rintro ⟨p, hpMem, hpCoord⟩
            rw [sbHashSetAcc_mem] at hpMem
            rcases hpMem with hnil | ⟨k, hkMem, hkEq⟩
            · cases hnil
            · have hkInArr : k ∈ (Algorithm.deserializeRLE (Algorithm.serializeRLECells (((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits))).cells :=
                Array.mem_def.mpr hkMem
              have hkBits : Algorithm.cellBits (unpackCoord32 p) = k := by
                rw [← hkEq, ← leanCellKeyFromOffset_eq_cellBits, leanCellKeyFromOffset_roundtrip]
              have hqIn : unpackCoord32 p ∈ ((p0 :: rest).map unpackCoord32).toArray :=
                (hrtCells (unpackCoord32 p)).mp (hkBits ▸ hkInArr)
              have hqList : unpackCoord32 p ∈ (p0 :: rest).map unpackCoord32 := by simpa using hqIn
              rcases List.mem_map.mp hqList with ⟨p', hp'In, hp'Eq⟩
              have hpEq : p' = p := by
                rw [← packCoord32_unpackCoord32 p', ← packCoord32_unpackCoord32 p, hp'Eq]
              exact ⟨p', hp'In, hpEq ▸ hpCoord⟩
          · rintro ⟨p, hpMem, hpCoord⟩
            have hqIn : unpackCoord32 p ∈ ((p0 :: rest).map unpackCoord32).toArray := by
              simp only [List.mem_toArray, List.mem_map]
              exact ⟨p, hpMem, rfl⟩
            have hkIn : Algorithm.cellBits (unpackCoord32 p) ∈
                (Algorithm.deserializeRLE (Algorithm.serializeRLECells (((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits))).cells :=
              (hrtCells (unpackCoord32 p)).mpr hqIn
            have hkList : Algorithm.cellBits (unpackCoord32 p) ∈
                (Algorithm.deserializeRLE (Algorithm.serializeRLECells (((p0 :: rest).map unpackCoord32).toArray.map Algorithm.cellBits))).cells.toList :=
              Array.mem_def.mp hkIn
            have hoffEq : offsetFromLeanCellKey (Algorithm.cellBits (unpackCoord32 p)) = p := by
              rw [← leanCellKeyFromOffset_eq_cellBits, offsetFromLeanCellKey_roundtrip]
            have hpAcc : p ∈ sbHashSetAcc [] _ :=
              (sbHashSetAcc_mem _ [] p).mpr (Or.inr ⟨_, hkList, hoffEq⟩)
            exact ⟨p, hpAcc, hpCoord⟩
    | _ => simp [extractSbCellStateCoords] at hex
  | _ => simp [extractSbCellStateCoords] at hex

end Algorithm.KotlinJvmVerification

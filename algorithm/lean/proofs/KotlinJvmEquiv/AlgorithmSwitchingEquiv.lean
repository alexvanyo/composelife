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
import ComposeLife.Preferences.Model
import AlgorithmDefs
import theorems.HashLifeEquivalenceTheorems
import theorems.MacroCellEngineTheorems
import theorems.FlatHashLifeTheorems
import proofs.GridEquivalenceProofs
import proofs.SemanticModelProofs
import proofs.KotlinJvmEquiv.AlgorithmContracts
import proofs.KotlinJvmEquiv.BridgeHookUtil
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# Algorithm-Switching Observational Equivalence Over Real Lifted JVM Bytecode

Composes the real lifted JVM bytecode of `ConfigurableGameOfLifeAlgorithm` with all four concrete
`GameOfLifeAlgorithm` implementations (`NaiveGameOfLifeAlgorithm`, `HashLifeAlgorithm`,
`LeanHashLifeAlgorithm`, `FlatLeanHashLifeAlgorithm`), the `Preferences.Model.LoadedPreferencesModel`
algorithm-selection model, and the canonical mathematical Conway B3/S23 specification
`ComposeLife.Algorithm.Model.conwayIterate`:

1. **`algorithmChoice_allFour_observational_equiv`**: Universal 4-way observational equivalence
   across all `AlgorithmChoice` pairs for $2^k$ (and arbitrary `step`) generations.
2. **`algorithmSwitch_midSimulation_equiv`**: Mid-simulation live switching along any finite
   sequence of algorithm choices and step exponents `[k₁, ..., kₙ]` produces the exact same
   final `CellState` grid (`conwayIterate (∑ 2^{kᵢ})`) as any single fixed algorithm.
3. **`flatLean_arenaOverflow_fallback_observational_equiv`**: When `FlatLeanHashLifeAlgorithm`
   throws `FlatHashLifeArenaException` at maximum arena capacity, the real exception handler table
   `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers` catches it, falls back to
   `HashLifeAlgorithm`, and still produces the exact same `conwayIterate (2^k)` grid.
4. **`preferences_algorithmSwitch_preserves_simulation_semantics`**: Updating `algorithmChoice` via
   `Preferences.Model.setAlgorithmChoice` switches the active backing algorithm returned by real
   lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` without altering simulation output.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode
open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract
open Preferences.Model

set_option maxRecDepth 8000

/-! ### Part 1: Mathematical Bridges to `ComposeLife.Algorithm.Model.conwayIterate` -/

private theorem algSw_gridOfCells_eq_iff_mem (a b : List Coord) :
    gridOfCells a = gridOfCells b ↔ (∀ c, c ∈ a ↔ c ∈ b) := by
  constructor
  · intro h c
    have hc := congrFun h c
    unfold gridOfCells at hc
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, hc]
  · intro h
    funext c
    unfold gridOfCells
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    exact h c

theorem algSw_cellsEqual_iff_gridOfCells_eq (a b : List Coord) :
    Algorithm.cellsEqual a b = true ↔ gridOfCells a = gridOfCells b := by
  rw [Algorithm.cellsEqual_iff_mem, algSw_gridOfCells_eq_iff_mem]

theorem algSw_stepGrid_eq_conwayNextGen (cells : List Coord) :
    gridOfCells (Algorithm.stepGrid cells) = conwayNextGen (gridOfCells cells) := by
  funext c
  unfold gridOfCells
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  have hmem := Algorithm.mem_stepGrid_iff_nextGenAt cells (fun x y => gridOfCells cells (x, y))
    (fun p => by simp [gridOfCells]) c
  rw [hmem, algorithm_nextGenAt_eq_conwayNextGen]
  rfl

theorem algSw_stepN_eq_conwayIterate (n : Nat) (cells : List Coord) :
    gridOfCells (Algorithm.stepN n cells) = conwayIterate n (gridOfCells cells) := by
  induction n with
  | zero =>
    rw [conwayIterate_zero]
    exact (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c =>
      Algorithm.mem_deduplicate_iff_Impl c cells
  | succ k ih =>
    change gridOfCells (Algorithm.stepGrid (Algorithm.stepN k cells)) = _
    rw [algSw_stepGrid_eq_conwayNextGen, ih, conwayIterate_succ_right]

theorem algSw_hashLifeStepN_eq_conwayIterate (n : Nat) (st : Algorithm.HashLifeCellState)
    (hwf : Algorithm.isWellFormed st.macroCell) (hd : st.macroCell.depth + n ≤ 30) :
    gridOfCells (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n st)) =
      conwayIterate n (gridOfCells (Algorithm.hashLifeToGrid st)) := by
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp
    (Algorithm.hashlife_n_step_equivalence n st hwf hd)
  rw [heq, algSw_stepN_eq_conwayIterate]

theorem algSw_leanComputeGenerationStep_eq_conwayIterate
    (n : UInt32) (st : Algorithm.HashLifeStepState)
    (computedGenerations : UInt64) (macroKeep leafKeep : UInt32)
    (hwf : Algorithm.isWellFormed st.macroCell) (hok : Algorithm.HashOK st.macroCell)
    (hd : st.macroCell.depth + n.toNat ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).1 ∧
      (Algorithm.windowCenter st.toCellState).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).2 ∧
      (Algorithm.windowCenter st.toCellState).2 ≤ 2 ^ 30) :
    let res := Algorithm.computeGenerationStep n st computedGenerations macroKeep leafKeep
      (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
    gridOfCells (Algorithm.hashLifeToGrid res.finalState.toCellState) =
      conwayIterate n.toNat (gridOfCells (Algorithm.hashLifeToGrid st.toCellState)) := by
  have hcorr := Algorithm.computeGenerationStep_correct Algorithm.hashLifeStep
    (fun _ _ _ _ _ _ => rfl) n st computedGenerations macroKeep leafKeep hwf hok hd hcx hcy
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp hcorr.2
  dsimp only
  rw [heq, algSw_stepN_eq_conwayIterate]

theorem algSw_flatStepOneGenerationN_eq_conwayIterate
    (n : Nat) {a : Algorithm.FlatHashLifeArena} (hwf : Algorithm.ArenaWF a)
    (ox oy : Int32) (root : UInt32) (hid : root < a.cellCount)
    (hd : (Algorithm.flatState a ox oy root).macroCell.depth + n ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a ox oy root)).2 ≤ 2 ^ 30)
    (hov : (a.stepOneGenerationN n ox oy root).2.overflow = 0) :
    let r := a.stepOneGenerationN n ox oy root
    Algorithm.ArenaWF r.2 ∧
    r.1.2.2 ≠ Algorithm.UNCOMPUTED ∧
    r.1.2.2 < r.2.cellCount ∧
    gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState r.2 r.1.1 r.1.2.1 r.1.2.2)) =
      conwayIterate n (gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a ox oy root))) := by
  have hcorr := Algorithm.flat_stepOneGenerationN_correct n hwf ox oy root hid
  have hne : (a.stepOneGenerationN n ox oy root).1.2.2 ≠ Algorithm.UNCOMPUTED :=
    hcorr.2.2.2 hd hcx hcy hov
  have hok := hcorr.2.2.1 hne
  refine ⟨hcorr.1, hne, hok.1, ?_⟩
  have heq := (algSw_cellsEqual_iff_gridOfCells_eq _ _).mp hok.2.2
  rw [heq, algSw_stepN_eq_conwayIterate]

/-! ### Part 2: Box-Margin Invariant, Constructive `HashLifeStepState`, and Packed Coords -/

/-- Coordinate `c` stays at least `margin` cells inside the centered `2^D × 2^D` square
`[-2^(D-1), 2^(D-1)) × [-2^(D-1), 2^(D-1))`, guaranteeing `margin` generations of Conway's
Game of Life stay inside the same centered box and well inside `Int32` bounds. -/
def AlgSwInBoxMargin (D margin : Nat) (c : Coord) : Prop :=
  -(2 ^ (D - 1) : Int) + (margin : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) - (margin : Int) ∧
  -(2 ^ (D - 1) : Int) + (margin : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) - (margin : Int)

private theorem algSw_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) h

theorem algSwInBoxMargin_implies_inInt32Margin {D margin : Nat} {c : Coord}
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hc : AlgSwInBoxMargin D margin c) :
    InInt32Margin margin c := by
  rcases hc with ⟨hx1, hx2, hy1, hy2⟩
  have hpow : (2 : Int) ^ (D - 1) ≤ (2 : Int) ^ 27 := algSw_pow2_le_of_le (by omega)
  have h27 : (2 : Int) ^ 27 = 134217728 := by decide
  rw [h27] at hpow
  unfold InInt32Margin
  omega

theorem algSwInBoxMargin_stepGrid {D m : Nat} {cells : List Coord}
    (h : ∀ c ∈ cells, AlgSwInBoxMargin D (m + 1) c) :
    ∀ c ∈ Algorithm.stepGrid cells, AlgSwInBoxMargin D m c := by
  intro c hc
  obtain ⟨p, hp, hdist⟩ := Algorithm.stepGrid_speed_of_light_Impl cells c hc
  have hdx : (c.1 - p.1).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hdist
  have hdy : (c.2 - p.2).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) hdist
  rcases h p hp with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem algSwInBoxMargin_stepN {D s r : Nat} {cells : List Coord}
    (h : ∀ c ∈ cells, AlgSwInBoxMargin D (s + r) c) :
    ∀ c ∈ Algorithm.stepN s cells, AlgSwInBoxMargin D r c := by
  induction s generalizing r with
  | zero =>
    intro c hc
    have hmem : c ∈ cells := (Algorithm.mem_deduplicate_iff_Impl c cells).mp hc
    simpa using h c hmem
  | succ k ih =>
    intro c hc
    have hprev : ∀ p ∈ Algorithm.stepN k cells, AlgSwInBoxMargin D (r + 1) p := by
      apply ih
      intro p hp
      have hp' := h p hp
      have heq : k + (r + 1) = k + 1 + r := by omega
      rw [heq]
      exact hp'
    exact algSwInBoxMargin_stepGrid hprev c hc

theorem algSwInBoxMargin_of_gridEq {D m : Nat} {a b : List Coord}
    (heq : gridOfCells a = gridOfCells b)
    (ha : ∀ c ∈ a, AlgSwInBoxMargin D m c) :
    ∀ c ∈ b, AlgSwInBoxMargin D m c := by
  intro c hc
  exact ha c (((algSw_gridOfCells_eq_iff_mem a b).mp heq c).mpr hc)

private theorem algSw_int32_ofInt_toInt {x : Int}
    (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

/-- Constructive conversion of a finite coordinate list inside `[-2^(D-1), 2^(D-1))^2` into a
verified, hash-consistent `HashLifeStepState` centered at `(0, 0)` of exact depth `D`. -/
def algSwToHashLifeStepState (D : Nat) (cells : List Coord) : Algorithm.HashLifeStepState :=
  let half : Int := (2 : Int) ^ (D - 1)
  let mc := cells.foldl
    (fun m c => Algorithm.macroCellWithCell m
      (Int32.ofInt (c.1 + half)) (Int32.ofInt (c.2 + half)) true)
    (Algorithm.emptyNode D)
  { offsetX := Int32.ofInt (-half)
    offsetY := Int32.ofInt (-half)
    macroCell := mc }

private theorem algSw_emptyNode_WFd (D : Nat) (hD4 : 4 ≤ D) :
    Algorithm.WFd (Algorithm.emptyNode D) D := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 4 := ⟨D - 4, by omega⟩
  clear hD4
  induction k with
  | zero => rfl
  | succ m ih =>
    change Algorithm.WFd (Algorithm.makeCellNode (Algorithm.emptyNode (m + 4))
      (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4))) (m + 5)
    exact Algorithm.WFd_makeCellNode ih ih ih ih

private theorem algSw_emptyNode_HashOK (D : Nat) (hD4 : 4 ≤ D) :
    Algorithm.HashOK (Algorithm.emptyNode D) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 4 := ⟨D - 4, by omega⟩
  clear hD4
  induction k with
  | zero => rfl
  | succ m ih =>
    change Algorithm.HashOK (Algorithm.makeCellNode (Algorithm.emptyNode (m + 4))
      (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)))
    exact ⟨rfl, ih, ih, ih, ih⟩

private theorem algSw_cellAt_emptyNode (D : Nat) (hD4 : 4 ≤ D) (x y : Int) :
    Algorithm.cellAt (Algorithm.emptyNode D) x y = false := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 4 := ⟨D - 4, by omega⟩
  clear hD4
  induction k generalizing x y with
  | zero =>
    show Algorithm.quadSel (Algorithm.leafAt 0) (Algorithm.leafAt 0) (Algorithm.leafAt 0)
      (Algorithm.leafAt 0) 8 x y = false
    unfold Algorithm.quadSel
    simp [Algorithm.leafAt_zero]
  | succ m ih =>
    change Algorithm.cellAt (Algorithm.makeCellNode (Algorithm.emptyNode (m + 4))
      (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4))) x y = false
    rw [Algorithm.cellAt_makeCellNode]
    unfold Algorithm.quadSel
    simp [ih]

private theorem algSw_foldl_macroCellWithCell {D : Nat} (hD4 : 4 ≤ D) (hD28 : D ≤ 28) :
    ∀ (xs : List Coord) (m : Algorithm.MacroCell),
      Algorithm.WFd m D → Algorithm.HashOK m →
      (∀ c ∈ xs, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                 -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int)) →
      let half : Int := (2 : Int) ^ (D - 1)
      let res := xs.foldl
        (fun acc c => Algorithm.macroCellWithCell acc
          (Int32.ofInt (c.1 + half)) (Int32.ofInt (c.2 + half)) true) m
      Algorithm.WFd res D ∧ Algorithm.HashOK res ∧
      ∀ x y : Int, Algorithm.cellAt res x y =
        (Algorithm.cellAt m x y || xs.contains (x - half, y - half)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm hok _
    refine ⟨hm, hok, fun x y => ?_⟩
    simp
  | cons c rest ih =>
    intro m hm hok hbounds
    simp only [List.foldl_cons]
    have hc := hbounds c (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, -(2 ^ (D - 1) : Int) ≤ p.1 ∧ p.1 < (2 ^ (D - 1) : Int) ∧
                             -(2 ^ (D - 1) : Int) ≤ p.2 ∧ p.2 < (2 ^ (D - 1) : Int) :=
      fun p hp => hbounds p (List.mem_cons_of_mem c hp)
    let half : Int := (2 : Int) ^ (D - 1)
    have hpow2 : (2 : Int) ^ D = 2 * (2 : Int) ^ (D - 1) := by
      have h1 : D = (D - 1) + 1 := by omega
      have h2 : (2 : Int) ^ ((D - 1) + 1) = (2 : Int) ^ (D - 1) * 2 := Int.pow_succ 2 (D - 1)
      rw [← h1] at h2
      omega
    have hhalfNonneg : 0 ≤ half := Int.pow_nonneg (by omega)
    have hhalfLe : half ≤ (2 : Int) ^ 27 := algSw_pow2_le_of_le (by omega)
    have h27 : (2 : Int) ^ 27 = 134217728 := by decide
    have hcx : (Int32.ofInt (c.1 + half)).toInt = c.1 + half :=
      algSw_int32_ofInt_toInt (by omega) (by omega)
    have hcy : (Int32.ofInt (c.2 + half)).toInt = c.2 + half :=
      algSw_int32_ofInt_toInt (by omega) (by omega)
    have hstep := Algorithm.macroCellWithCell_correct hm (by omega) hok
      (Int32.ofInt (c.1 + half)) (Int32.ofInt (c.2 + half)) true
    obtain ⟨hwf', hok', hcell'⟩ := ih _ hstep.1 hstep.2.1 hrest
    refine ⟨hwf', hok', fun x y => ?_⟩
    have hin : 0 ≤ (Int32.ofInt (c.1 + half)).toInt ∧
        (Int32.ofInt (c.1 + half)).toInt < 2 ^ D ∧
        0 ≤ (Int32.ofInt (c.2 + half)).toInt ∧
        (Int32.ofInt (c.2 + half)).toInt < 2 ^ D := by
      rw [hcx, hcy, hpow2]; omega
    have hcellStep :
        Algorithm.cellAt
          (Algorithm.macroCellWithCell m (Int32.ofInt (c.1 + half)) (Int32.ofInt (c.2 + half)) true) x y =
        if x = c.1 + half ∧ y = c.2 + half then true else Algorithm.cellAt m x y := by
      rw [hstep.2.2 x y]
      split
      · simp only [hcx, hcy]
      · exact absurd hin ‹_›
    rw [hcell' x y, hcellStep, List.contains_cons]
    by_cases hxy : x = c.1 + half ∧ y = c.2 + half
    · have hpair : (x - (2 : Int) ^ (D - 1), y - (2 : Int) ^ (D - 1)) = c := by
        rcases c with ⟨cx, cy⟩
        rcases hxy with ⟨rfl, rfl⟩
        ext <;> omega
      rw [hpair]
      simp [hxy]
    · have hpair : (x - (2 : Int) ^ (D - 1), y - (2 : Int) ^ (D - 1)) ≠ c := by
        intro heq
        apply hxy
        have h1 : x - (2 : Int) ^ (D - 1) = c.1 := congrArg Prod.fst heq
        have h2 : y - (2 : Int) ^ (D - 1) = c.2 := congrArg Prod.snd heq
        exact ⟨by omega, by omega⟩
      rw [beq_false_of_ne hpair]
      simp [hxy]

theorem algSwToHashLifeStepState_correct {D : Nat} (hD4 : 4 ≤ D) (hD28 : D ≤ 28)
    (cells : List Coord)
    (hbounds : ∀ c ∈ cells, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                            -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int)) :
    let st := algSwToHashLifeStepState D cells
    Algorithm.WFd st.macroCell D ∧
    Algorithm.isWellFormed st.macroCell ∧
    st.macroCell.depth = D ∧
    Algorithm.HashOK st.macroCell ∧
    Algorithm.windowCenter st.toCellState = (0, 0) ∧
    gridOfCells (Algorithm.hashLifeToGrid st.toCellState) = gridOfCells cells := by
  have hfold := algSw_foldl_macroCellWithCell hD4 hD28 cells (Algorithm.emptyNode D)
    (algSw_emptyNode_WFd D hD4) (algSw_emptyNode_HashOK D hD4) hbounds
  rcases hfold with ⟨hwfD, hok, hcell⟩
  have hwf : Algorithm.isWellFormed (algSwToHashLifeStepState D cells).macroCell :=
    Algorithm.isWellFormed_of_WFd hwfD
  have hdep : (algSwToHashLifeStepState D cells).macroCell.depth = D :=
    Algorithm.WFd_depth hwfD
  let half : Int := (2 : Int) ^ (D - 1)
  have hhalfNonneg : 0 ≤ half := Int.pow_nonneg (by omega)
  have hhalfLe : half ≤ (2 : Int) ^ 27 := algSw_pow2_le_of_le (by omega)
  have h27 : (2 : Int) ^ 27 = 134217728 := by decide
  have hoff : (Int32.ofInt (-half)).toInt = -half :=
    algSw_int32_ofInt_toInt (by omega) (by omega)
  refine ⟨hwfD, hwf, hdep, hok, ?_, ?_⟩
  · unfold Algorithm.windowCenter Algorithm.HashLifeStepState.toCellState
    rw [hdep]
    change ((Int32.ofInt (-half)).toInt + half, (Int32.ofInt (-half)).toInt + half) = (0, 0)
    rw [hoff]
    ext <;> omega
  · apply (algSw_gridOfCells_eq_iff_mem _ _).mpr
    intro ⟨x, y⟩
    unfold Algorithm.hashLifeToGrid Algorithm.HashLifeStepState.toCellState algSwToHashLifeStepState
    dsimp only
    rw [hoff]
    rw [Algorithm.mem_macroCellToGrid_iff hwfD (by omega) (-half) (-half) (x, y)]
    have hsub1 : x - -half = x + half := by omega
    have hsub2 : y - -half = y + half := by omega
    rw [hsub1, hsub2, hcell (x + half) (y + half), algSw_cellAt_emptyNode D hD4]
    have hcancel1 : x + half - half = x := by omega
    have hcancel2 : y + half - half = y := by omega
    rw [hcancel1, hcancel2]
    simp

private theorem algSw_nodup_of_map {α β : Type} (f : α → β) {xs : List α}
    (hnd : (xs.map f).Nodup) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (List.mem_map.mpr ⟨x, hm, rfl⟩), ih hnd.2⟩

/-- Pack a deduplicated finite list of `Int32`-bounded coordinates into Compose `IntOffset`s. -/
def algSwPackCells (cells : List Coord) : List UInt64 :=
  (Algorithm.deduplicate cells).map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)

theorem algSwPackCells_correct (cells : List Coord)
    (hbounds : ∀ c ∈ cells, -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧
                            -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647) :
    (algSwPackCells cells).Nodup ∧
    gridOfCells (unpackCells (algSwPackCells cells)) = gridOfCells cells := by
  have hunpack : unpackCells (algSwPackCells cells) = Algorithm.deduplicate cells := by
    unfold unpackCells algSwPackCells
    rw [List.map_map]
    have hcongr : ∀ c ∈ Algorithm.deduplicate cells,
        (unpackCoord ∘ fun c : Coord => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)) c = c := by
      intro c hc
      have hmem := (Algorithm.mem_deduplicate_iff_Impl c cells).mp hc
      rcases hbounds c hmem with ⟨hx1, hx2, hy1, hy2⟩
      simp only [Function.comp_apply, unpackCoord_packCoord32]
      rw [algSw_int32_ofInt_toInt hx1 hx2, algSw_int32_ofInt_toInt hy1 hy2]
    rw [List.map_congr_left hcongr, List.map_id']
  have hndDedup : (Algorithm.deduplicate cells).Nodup := Algorithm.nodup_deduplicate cells
  have hndPack : (algSwPackCells cells).Nodup := by
    have hndUnpack : (unpackCells (algSwPackCells cells)).Nodup := by
      rw [hunpack]; exact hndDedup
    unfold unpackCells at hndUnpack
    exact algSw_nodup_of_map unpackCoord hndUnpack
  refine ⟨hndPack, ?_⟩
  rw [hunpack]
  exact (algSw_gridOfCells_eq_iff_mem _ _).mpr fun c =>
    Algorithm.mem_deduplicate_iff_Impl c cells

/-! ### Part 3: Preferences `AlgorithmTypeModel` ↔ Contract `AlgorithmChoice` Bijection -/

/-- Map `Preferences.Model.AlgorithmTypeModel` to `ComposeLife.Algorithm.Contract.AlgorithmChoice`. -/
def algSwChoiceOfPref : AlgorithmTypeModel → AlgorithmChoice
  | .naive => .naive
  | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife

/-- Map `ComposeLife.Algorithm.Contract.AlgorithmChoice` to `Preferences.Model.AlgorithmTypeModel`. -/
def algSwPrefOfChoice : AlgorithmChoice → AlgorithmTypeModel
  | .naive => .naive
  | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife

theorem algSwChoiceOfPref_prefOfChoice (ch : AlgorithmChoice) :
    algSwChoiceOfPref (algSwPrefOfChoice ch) = ch := by
  cases ch <;> rfl

theorem algSwPrefOfChoice_choiceOfPref (a : AlgorithmTypeModel) :
    algSwPrefOfChoice (algSwChoiceOfPref a) = a := by
  cases a <;> rfl

/-! ### Part 4: Unified JVM State, Heap Layout, and 2-Level Hooks for All 5 Classes -/

/-- Unified semantic representation of any runtime `CellState` across all 4 algorithms. -/
inductive AlgSwCellStateRep where
  | packed (cells : List UInt64)
  | hashLife (st : Algorithm.HashLifeCellState)
  | flat (arena : Algorithm.FlatHashLifeArena) (ox oy : Int32) (rootId : UInt32)

/-- Live coordinate list denoted by an `AlgSwCellStateRep`. -/
def algSwRepCells : AlgSwCellStateRep → List Coord
  | .packed cells => unpackCells cells
  | .hashLife st => Algorithm.hashLifeToGrid st
  | .flat arena ox oy rootId => Algorithm.hashLifeToGrid (Algorithm.flatState arena ox oy rootId)

/-- Witness that a `FlatHashLifeArena` is well-formed, represents `cells`, and can execute `n`
generations without compaction or overflow. -/
structure AlgSwFlatArenaState (cells : List Coord) (n : Nat) where
  arena : Algorithm.FlatHashLifeArena
  ox : Int32
  oy : Int32
  rootId : UInt32
  hwf : Algorithm.ArenaWF arena
  hid : rootId < arena.cellCount
  hgrid : gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState arena ox oy rootId)) =
    gridOfCells cells
  hdepth : (Algorithm.flatState arena ox oy rootId).macroCell.depth + n ≤ 29
  hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).1 ∧
        (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).1 ≤ 2 ^ 30
  hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).2 ∧
        (Algorithm.windowCenter (Algorithm.flatState arena ox oy rootId)).2 ≤ 2 ^ 30
  hnoOverflow : (arena.stepOneGenerationN n ox oy rootId).2.overflow = 0
  hnoCompact : ∀ j < n, (arena.stepOneGenerationN j ox oy rootId).2.isNearCapacity = false

/-- Unified extension values for composing `ConfigurableGameOfLifeAlgorithm` with all 4 concrete
algorithms (`Naive`, `HashLife`, `LeanHashLife`, `FlatLeanHashLife`). -/
private inductive AlgSwExt where
  | unitObj
  | suspended
  | resourceLoading
  | preferences (id : Nat)
  | dispatchers (id : Nat)
  | tracer (id : Nat)
  | mutex (id : Nat)
  | coroutineCtx (id : Nat)
  | continuation (id : Nat)
  | eventMetadata
  | propagationToken
  | autoCloseable (id : Nat)
  | algType (ch : AlgorithmChoice)
  | cellState (rep : AlgSwCellStateRep)
  | macroCell (mc : Algorithm.MacroCell)
  | stepBatchResult (res : Algorithm.StepBatchResult)
  | pruneThresholds (thr : Algorithm.PruneThresholds)
  | flatArena (arena : Algorithm.FlatHashLifeArena)
  | flatCellLevelArr (arenaAddr : Nat)
  | boxedIntOffset (packed : UInt64)
  | fn0Snapshot (cfgAddr : Nat)
  | flow (tag : String) (cfgAddr : Nat)
  | leanStepOneGenLambda (lhaAddr : Nat)
  | cache (name : String)
  deriving Inhabited

/-- Auxiliary heap state for unified algorithm-switching verification. -/
private structure AlgSwHeap where
  /-- Live preferences model driving `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm`. -/
  prefs : LoadedPreferencesModel := {}
  /-- Centered box depth `D` used by `toHashLifeCellState` conversion. -/
  boxDepth : Nat := 10
  /-- Resolved `(ox, oy, rootId, arena)` for `FlatLeanHashLifeAlgorithm`, or `none` to simulate
  arena capacity exhaustion at maximum capacity (`FlatHashLifeArenaException`). -/
  flatResolveRes : Option (Int32 × Int32 × UInt32 × Algorithm.FlatHashLifeArena) := none
  /-- Result of `FlatHashLifeCellState.fitsInIntRange()`. -/
  flatFitsInInt : Bool := true
  /-- Recorded side effects. -/
  mutexLocks : Nat := 0
  mutexUnlocks : Nat := 0
  closedTraceCount : Nat := 0
  prunedCaches : List (String × UInt64) := []
  deriving Inhabited

private abbrev AlgSwVal := Jvm.JvmVal AlgSwExt
private abbrev AlgSwState := Jvm.JvmState AlgSwExt AlgSwHeap

private def algSwInitState (slots : List (Nat × AlgSwVal))
    (hp : AlgSwHeap := {}) (jh : Jvm.JvmHeap AlgSwExt := {}) : AlgSwState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev algSwClsCfg :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm"
private abbrev algSwClsCfgStep1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsNaive :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
private abbrev algSwClsNaiveStep2 :=
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2"
private abbrev algSwClsHashLife :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
private abbrev algSwClsHashLifeStep1 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsHashLifeStep21 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsLeanHl :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm"
private abbrev algSwClsLeanHlStep1 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsLeanHlStep21 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsFlat :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
private abbrev algSwClsFlatStep1 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev algSwClsFlatStep21 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev algSwClsHlCellState :=
  "com/alexvanyo/composelife/model/HashLifeCellState"
private abbrev algSwClsHlStepState :=
  "com/alexvanyo/composelife/model/HashLifeStepState"
private abbrev algSwClsFlatCellState :=
  "com/alexvanyo/composelife/model/FlatHashLifeCellState"
private abbrev algSwClsArena :=
  "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
private abbrev algSwClsFlatEx :=
  "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
private abbrev algSwClsResSuccess :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev algSwClsResFailure :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private abbrev algSwClsResLoading :=
  "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private abbrev algSwClsEventMetaCloseable :=
  "androidx/tracing/EventMetadataCloseable"

/-- Reify any runtime `CellState` JVM value (`CellStateImpl`, `HashLifeCellState`, or
`FlatHashLifeCellState`) into its exact `AlgSwCellStateRep`. -/
def algSwReifyCellState (jh : Jvm.JvmHeap AlgSwExt) : AlgSwVal → Option AlgSwCellStateRep
  | .ext (.cellState rep) => some rep
  | .heapRef addr =>
    match jh.get? addr with
    | some (.instance cls _) =>
      if cls == algSwClsHlCellState then
        match jh.readField? (.heapRef addr) "offset", jh.readField? (.heapRef addr) "macroCell" with
        | some (.i64 off), some (.ext (.macroCell mc)) =>
          some (.hashLife { offset := unpackCoord off, macroCell := mc })
        | _, _ => none
      else if cls == algSwClsFlatCellState then
        match jh.readField? (.heapRef addr) "offset",
              jh.readField? (.heapRef addr) "rootNodeId",
              jh.readField? (.heapRef addr) "arena" with
        | some (.i64 off), some (.i32 rootId), some (.heapRef arenaAddr) =>
          match jh.readField? (.heapRef arenaAddr) "__arena" with
          | some (.ext (.flatArena a)) =>
            let (ox, oy) := unpackCoord32 off
            some (.flat a ox oy rootId)
          | _ => none
        | _, _, _ => none
      else none
    | _ => none
  | _ => none

/-- Extract the live coordinate list from any runtime `CellState` JVM value. -/
def algSwExtractCells (jh : Jvm.JvmHeap AlgSwExt) (v : AlgSwVal) : Option (List Coord) :=
  (algSwReifyCellState jh v).map algSwRepCells

private def algSwIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/RuntimeException"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Exception"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def algSwCheckExtType (c : String) (ext : AlgSwExt) : Bool :=
  match c, ext with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .preferences _ => true
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
  | "androidx/tracing/Tracer", .tracer _ => true
  | "kotlinx/coroutines/sync/Mutex", .mutex _ => true
  | "kotlin/coroutines/CoroutineContext", .coroutineCtx _ => true
  | "kotlin/coroutines/Continuation", .continuation _ => true
  | "androidx/tracing/EventMetadata", .eventMetadata => true
  | "androidx/tracing/PropagationToken", .propagationToken => true
  | "java/lang/AutoCloseable", .autoCloseable _ => true
  | "com/alexvanyo/composelife/preferences/AlgorithmType", .algType _ => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState", .resourceLoading => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", .resourceLoading => true
  | "com/alexvanyo/composelife/model/CellState", .cellState _ => true
  | "com/alexvanyo/composelife/model/MacroCell", .macroCell _ => true
  | "com/alexvanyo/composelife/model/StepBatchResult", .stepBatchResult _ => true
  | "com/alexvanyo/composelife/model/PruneThresholds", .pruneThresholds _ => true
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena", .flatArena _ => true
  | "androidx/compose/ui/unit/IntOffset", .boxedIntOffset _ => true
  | "kotlin/jvm/functions/Function0", .fn0Snapshot _ => true
  | "kotlinx/coroutines/flow/Flow", .flow _ _ => true
  | "kotlin/jvm/functions/Function1", .leanStepOneGenLambda _ => true
  | "com/alexvanyo/composelife/algorithm/Cache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache", .cache _ => true
  | "com/alexvanyo/composelife/algorithm/LongIntCache", .cache _ => true
  | _, _ => false

private def algSwCheckInstanceOf (cls : String) (v : AlgSwVal) : Bool :=
  Jvm.defaultCheckInstanceOf algSwCheckExtType cls v

private def algSwCheckCast (cls : String) (v : AlgSwVal) : Option AlgSwVal :=
  Jvm.defaultCheckCast (fun c ext => if algSwCheckExtType c ext then some (.ext ext) else none) cls v

private def algSwBeqRefExt : AlgSwExt → AlgSwExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | .resourceLoading, .resourceLoading => some true
  | .resourceLoading, _ => some false
  | _, .resourceLoading => some false
  | .algType a, .algType b => some (a == b)
  | _, _ => none

/-- Canonical static fields for the 5-algorithm system heap. -/
private def algSwBaseHeap : Jvm.JvmHeap AlgSwExt :=
  let h0 : Jvm.JvmHeap AlgSwExt := {}
  let h1 := h0.setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)
  let h2 := h1.setStatic algSwClsResLoading "INSTANCE" (.ext .resourceLoading)
  let h3 := h2.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm"
    "INSTANCE" (.ext (.algType .naive))
  let h4 := h3.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .hashLife))
  let h5 := h4.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .leanHashLife))
  h5.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .flatLeanHashLife))

/-- Fixed heap addresses of the 5 real algorithm instances in `algSwMkSystemHeap`. -/
def algSwAddrNaive : Nat := 0
def algSwAddrHashLife : Nat := 1
def algSwAddrLeanHashLife : Nat := 2
def algSwAddrFlatLeanHashLife : Nat := 3
def algSwAddrConfigurable : Nat := 4

/-- Heap address of the concrete backing `GameOfLifeAlgorithm` for `choice`. -/
def algSwAddrOfChoice : AlgorithmChoice → Nat
  | .naive => algSwAddrNaive
  | .hashLife => algSwAddrHashLife
  | .leanHashLife => algSwAddrLeanHashLife
  | .flatLeanHashLife => algSwAddrFlatLeanHashLife

/-- Allocates all 5 real algorithm instances (`Naive`, `HashLife`, `LeanHashLife`,
`FlatLeanHashLife`, and `ConfigurableGameOfLifeAlgorithm`) at fixed addresses `0..4`,
followed by an arbitrary `tail` of additional heap objects. -/
def algSwHeapWithTail (pId dId tId : Nat) (hlGens : UInt64 := 0) (flatCurPow2 : UInt32 := 14)
    (flatMainArena : AlgSwVal := .null) (tail : List (Jvm.HeapObj AlgSwExt) := []) :
    Jvm.JvmHeap AlgSwExt :=
  { objects := Array.mk
      ([.instance algSwClsNaive [("dispatchers", .ext (.dispatchers dId))],
        .instance algSwClsHashLife
          [("computedGenerations", .i64 hlGens),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))],
        .instance algSwClsLeanHl
          [("computedGenerations", .i64 0),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 2)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))],
        .instance algSwClsFlat
          [("currentCapacityPow2", .i32 flatCurPow2),
           ("mainArena", flatMainArena),
           ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 3)),
           ("initialCapacityPow2", .i32 14),
           ("maxCapacityPow2", .i32 18)],
        .instance algSwClsCfg
          [("preferences", .ext (.preferences pId)),
           ("naiveGameOfLifeAlgorithm", .heapRef algSwAddrNaive),
           ("hashLifeAlgorithm", .heapRef algSwAddrHashLife),
           ("leanHashLifeAlgorithm", .heapRef algSwAddrLeanHashLife),
           ("flatLeanHashLifeAlgorithm", .heapRef algSwAddrFlatLeanHashLife)]] ++ tail)
    statics := algSwBaseHeap.statics }

/-- Canonical initial 5-algorithm system heap (`tail = []`). -/
def algSwMkSystemHeap (pId dId tId : Nat) (flatCurPow2 : UInt32 := 14) : Jvm.JvmHeap AlgSwExt :=
  algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []

/-- Empty `FlatHashLifeArena` placeholder for uninitialized arenas (0 cellCount, 0 l4Count, 0 overflow). -/
private def algSwEmptyArena : Algorithm.FlatHashLifeArena :=
  { l4Nw := #[], l4Ne := #[], l4Sw := #[], l4Se := #[], l4StepRes := #[], l4HasRes := #[],
    l4Next := #[], l4Buckets := #[], l4Count := 0, l4Mask := 0,
    cellNw := #[], cellNe := #[], cellSw := #[], cellSe := #[], cellLevel := #[], cellPop := #[],
    cellStepRes := #[], cellNext := #[], cellBuckets := #[], cellCount := 0, cellMask := 0,
    remapL4 := #[], remapCell := #[], overflow := 0 }

/-- Layer-0 `invokespecial` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "completion" cont
      let h2 := h1.writeField addr "label" (.i32 0)
      let h3 := h2.writeField addr "result" (.ext .unitObj)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      let h3 := h2.writeField addr "label" (.i32 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", val :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" val
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Throwable;)V", thr :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "throwable" thr
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance algSwClsFlatEx [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "kotlin/KotlinNothingValueException" [])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: mc :: .i64 off :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offset" (.i64 off)
      let h2 := h1.writeField addr "macroCell" mc
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "<init>", "(IILcom/alexvanyo/composelife/model/MacroCell;)V",
        mc :: .i32 oy :: .i32 ox :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offsetX" (.i32 ox)
      let h2 := h1.writeField addr "offsetY" (.i32 oy)
      let h3 := h2.writeField addr "macroCell" mc
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: arenaVal :: .i32 rootId :: .i64 off :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "offset" (.i64 off)
      let h2 := h1.writeField addr "rootNodeId" (.i32 rootId)
      let h3 := h2.writeField addr "arena" arenaVal
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;",
        csVal :: _ :: rest =>
      match algSwExtractCells st.jvmHeap csVal with
      | some cells =>
        let packed := algSwPackCells cells
        let nextPacked :=
          Algorithm.KotlinModel.naiveNextGenerationModel Geometry.KotlinModel.getMooreNeighborsModel packed
        .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState (.packed nextPacked)) :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef csAddr :: _ :: rest =>
      match st.jvmHeap.readField? (.heapRef csAddr) "offset",
            st.jvmHeap.readField? (.heapRef csAddr) "macroCell" with
      | some (.i64 off), some (.ext (.macroCell mc)) =>
        let hlSt : Algorithm.HashLifeCellState := { offset := unpackCoord off, macroCell := mc }
        let nextSt := Algorithm.hashLifeNextGeneration hlSt
        let nextOff := packCoord32 (Int32.ofInt nextSt.offset.1) (Int32.ofInt nextSt.offset.2)
        let (resAddr, h') := st.jvmHeap.allocFast
          (.instance algSwClsHlCellState
            [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextSt.macroCell))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokestatic` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
      let eq := match a, b with
        | .ext ea, .ext eb =>
          match algSwBeqRefExt ea eb with
          | some r => r
          | none => false
        | _, _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
    match method, desc, st.stack with
    | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | _, _, _ => .inr none
  | "kotlin/ResultKt" =>
    match method, desc, st.stack with
    | "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SpillingKt" =>
    match method, desc, st.stack with
    | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
    match method, desc, st.stack with
    | "wrapContinuation",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
    | _, _, _ => .inr none
  | "java/lang/Integer" =>
    match method, desc, st.stack with
    | "valueOf", "(I)Ljava/lang/Integer;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
    | "compareUnsigned", "(II)I", .i32 b :: .i32 a :: rest =>
      let r : UInt32 := if a == b then 0 else if a < b then 4294967295 else 1
      .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
    | _, _, _ => .inr none
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)I", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "box-impl", "(I)Lkotlin/UInt;", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedUInt v :: rest })
    | _, _, _ => .inr none
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/UByteArray" =>
    match method, desc, st.stack with
    | "get-w2LRezQ", "([BI)B", .i32 idx :: .ext (.flatCellLevelArr arenaAddr) :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (a.cellLevel[idx.toNat]!).toUInt32 :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/TuplesKt" =>
    match method, desc, st.stack with
    | "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "getX-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
    | "getY-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
    | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadataCloseableKt" =>
    match method, desc, st.stack with
    | "getEmptyEventMetadataCloseable", "()Landroidx/tracing/EventMetadataCloseable;", rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsEventMetaCloseable
          [("metadata", .ext .eventMetadata),
           ("closeable", .ext (.autoCloseable 0)),
           ("propagationToken", .ext .propagationToken)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/JobKt" =>
    match method, desc, st.stack with
    | "ensureActive", "(Lkotlin/coroutines/CoroutineContext;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
    match method, desc, st.stack with
    | "getAlgorithmChoiceState",
        "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;)Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        _ :: rest =>
      let ch := algSwChoiceOfPref st.heap.prefs.algorithmChoice
      let (addr, h') := st.jvmHeap.allocFast (.instance algSwClsResSuccess [("value", .ext (.algType ch))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/SnapshotStateKt" =>
    match method, desc, st.stack with
    | "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.fn0Snapshot cfgAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "snapshot" cfgAddr) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "toHashLifeCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        csVal :: rest =>
      match algSwExtractCells st.jvmHeap csVal with
      | some cells =>
        let stepSt := algSwToHashLifeStepState st.heap.boxDepth cells
        let off := packCoord32 stepSt.offsetX stepSt.offsetY
        let (addr, h') := st.jvmHeap.allocFast
          (.instance algSwClsHlCellState
            [("offset", .i64 off), ("macroCell", .ext (.macroCell stepSt.macroCell))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCellLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_computeGenerationStep-KM9mx74",
        "(ILcom/alexvanyo/composelife/model/HashLifeStepState;JIILkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/StepBatchResult;",
        _ :: .i32 leafKeep :: .i32 macroKeep :: .i64 compGens :: .heapRef stAddr :: .i32 step :: rest =>
      match st.jvmHeap.readField? (.heapRef stAddr) "offsetX",
            st.jvmHeap.readField? (.heapRef stAddr) "offsetY",
            st.jvmHeap.readField? (.heapRef stAddr) "macroCell" with
      | some (.i32 ox), some (.i32 oy), some (.ext (.macroCell mc)) =>
        let initStepSt : Algorithm.HashLifeStepState :=
          { offsetX := ox.toInt32, offsetY := oy.toInt32, macroCell := mc }
        let batchRes := Algorithm.computeGenerationStep step initStepSt compGens macroKeep leafKeep
          (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
        .inl (some { st with pc := st.pc + 1, stack := .ext (.stepBatchResult batchRes) :: rest })
      | _, _, _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "createFlatArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        .i32 capPow2 :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsArena
          [("capacityPow2", .i32 capPow2), ("__arena", .ext (.flatArena algSwEmptyArena))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "buildQuadtreeBottomUp",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        .heapRef arenaAddr :: _ :: rest =>
      match st.heap.flatResolveRes with
      | some (ox, oy, rootId, arena) =>
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena arena))
        .inl (some { st with
          pc := st.pc + 1,
          stack := .pair (.ext (.boxedIntOffset (packCoord32 ox oy))) (.boxedUInt rootId) :: rest,
          jvmHeap := h' })
      | none =>
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "internMacroCellDag",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        .heapRef arenaAddr :: _ :: rest =>
      match st.heap.flatResolveRes with
      | some (ox, oy, rootId, arena) =>
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena arena))
        .inl (some { st with
          pc := st.pc + 1,
          stack := .pair (.ext (.boxedIntOffset (packCoord32 ox oy))) (.boxedUInt rootId) :: rest,
          jvmHeap := h' })
      | none =>
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z",
        .i32 rootId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let res : UInt32 := if a.needToExpandCell rootId then 1 else 0
        .inl (some { st with pc := st.pc + 1, stack := .i32 res :: rest })
      | _ => .inr none
    | "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 rootId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let (newId, a') := a.expandCentered rootId
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
        .inl (some { st with pc := st.pc + 1, stack := .i32 newId :: rest, jvmHeap := h' })
      | _ => .inr none
    | "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 prepId :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let (nextId, a') := a.stepCellSerial prepId
        let h' := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a'))
        .inl (some { st with pc := st.pc + 1, stack := .i32 nextId :: rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokevirtual` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeVirtual (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "getThrowable", "()Ljava/lang/Throwable;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "throwable" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, desc, st.stack with
    | "dispatchToTraceSink", "()V", .ext .eventMetadata :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
    match method, desc, st.stack with
    | "prune", "(J)V", .i64 thr :: .ext (.cache name) :: rest =>
      let hp' := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(name, thr)] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "getOffset-nOcc-ac", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "getOffsetX", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetX" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffsetY", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetY" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/StepBatchResult" =>
    match method, desc, st.stack with
    | "getFinalState", "()Lcom/alexvanyo/composelife/model/HashLifeStepState;",
        .ext (.stepBatchResult res) :: rest =>
      let (addr, h') := st.jvmHeap.allocFast
        (.instance algSwClsHlStepState
          [("offsetX", .i32 res.finalState.offsetX.toUInt32),
           ("offsetY", .i32 res.finalState.offsetY.toUInt32),
           ("macroCell", .ext (.macroCell res.finalState.macroCell))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "getThresholds", "()Lcom/alexvanyo/composelife/model/PruneThresholds;",
        .ext (.stepBatchResult res) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.pruneThresholds res.thresholds) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/PruneThresholds" =>
    match method, desc, st.stack with
    | "getOldestMacroToKeep-s-VKNKU", "()J", .ext (.pruneThresholds thr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 thr.oldestMacroToKeep :: rest })
    | "getOldestLeafToKeep-s-VKNKU", "()J", .ext (.pruneThresholds thr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 thr.oldestLeafToKeep :: rest })
    | _, _, _ => .inr none
  | "kotlin/Pair" =>
    match method, desc, st.stack with
    | "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "getFirst", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "getSecond", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "unbox-impl", "()I", .boxedUInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" =>
    match method, desc, st.stack with
    | "getOverflow-w2LRezQ", "()B", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.overflow.toUInt32 :: rest })
      | _ => .inr none
    | "setOverflow-7apg3OU", "(B)V", .i32 v :: .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        let h' := st.jvmHeap.writeField arenaAddr "__arena"
          (.ext (.flatArena { a with overflow := v.toUInt8 }))
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | "getCellCount-pVg5ArA", "()I", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.cellCount :: rest })
      | _ => .inr none
    | "getL4Count-pVg5ArA", "()I", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 a.l4Count :: rest })
      | _ => .inr none
    | "getCellLevel-TcUX1vc", "()[B", .heapRef arenaAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flatCellLevelArr arenaAddr) :: rest })
    | "isNearCapacity", "()Z", .heapRef arenaAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
      | some (.ext (.flatArena a)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.isNearCapacity then 1 else 0) :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "fitsInIntRange$ComposeLife_algorithm", "()Z", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.flatFitsInInt then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokeinterface` dispatcher (2-level `match cls with`). -/
private def algSwBaseStepInvokeInterface (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getDefault", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.mutex _) :: rest =>
      let hp' := { st.heap with mutexLocks := st.heap.mutexLocks + 1 }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unitObj :: rest, heap := hp' })
    | "unlock", "(Ljava/lang/Object;)V", _ :: .ext (.mutex _) :: rest =>
      let hp' := { st.heap with mutexUnlocks := st.heap.mutexUnlocks + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "androidx/tracing/PropagationToken" =>
    match method, desc, st.stack with
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext .propagationToken :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | _, _, _ => .inr none
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", "()V", .ext (.autoCloseable _) :: rest =>
      let hp' := { st.heap with closedTraceCount := st.heap.closedTraceCount + 1 }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx 0) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def algSwBaseStepInvokeDynamic (st : AlgSwState) (bsmKind bsmArg desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match bsmKind, desc, st.stack with
  | "LambdaMetafactory",
      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lkotlin/jvm/functions/Function0;",
      .heapRef cfgAddr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0Snapshot cfgAddr) :: rest })
  | "LambdaMetafactory",
      "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
      .heapRef lhaAddr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.leanStepOneGenLambda lhaAddr) :: rest })
  | "makeConcatWithConstants", "(I)Ljava/lang/String;", .i32 v :: rest =>
    let msg :=
      if bsmArg == "Failed to fit pattern into FlatHashLifeArena at maximum capacity (\x01)" then
        "Failed to fit pattern into FlatHashLifeArena at maximum capacity (" ++ Jvm.i32ToDecimalString v ++ ")"
      else
        "FlatHashLifeArena exceeded maximum capacity (" ++ Jvm.i32ToDecimalString v ++ ") during generation step"
    .inl (some { st with pc := st.pc + 1, stack := .str msg :: rest })
  | "makeConcatWithConstants", "(Ljava/lang/String;)Ljava/lang/String;", .str s :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .str (s ++ ".exception") :: rest })
  | _, _, _ => .inr none

private def algSwBaseHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap where
  isSubtypeOf := algSwIsSubtypeOf
  checkInstanceOf := algSwCheckInstanceOf
  checkCast := algSwCheckCast
  beqRefExt := algSwBeqRefExt
  extDisjointFromHeap := fun
    | .suspended => true
    | .unitObj => true
    | .resourceLoading => true
    | _ => false
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := algSwBaseStepInvokeSpecial
  stepInvokeStatic := algSwBaseStepInvokeStatic
  stepInvokeVirtual := algSwBaseStepInvokeVirtual
  stepInvokeInterface := algSwBaseStepInvokeInterface
  stepInvokeDynamic := algSwBaseStepInvokeDynamic

/-- Layer-1 `invokespecial`: real lifted bytecode for `<init>`, `getCurrentAlgorithm`,
`computeGenerationWithStepImpl`, and `FlatLeanHashLifeAlgorithm` private helpers. -/
private def algSwLayer1StepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getCurrentAlgorithm", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$computeGenerationWithStep$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 HashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 HashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks (30 * step.toNat + 60)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .i32 step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 120
          LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 20 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 25 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (algSwInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "createArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        .i32 capPow2 :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 15 FlatLeanHashLifeAlgorithm_createArena_prog
          (algSwInitState [(0, self), (1, .i32 capPow2)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveGenericCellStateInArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 15
          FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwBaseStepInvokeSpecial st cls method desc
  | _ => algSwBaseStepInvokeSpecial st cls method desc

private def algSwLayer1Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwBaseHooks with stepInvokeSpecial := algSwLayer1StepInvokeSpecial }

/-- Layer-1b `invokespecial` for `FlatLeanHashLifeAlgorithm.getOrCreateMainArena` &
`tryResolveInCurrentArena` (which call `createArena` / `tryResolveGenericCellStateInArena`). -/
private def algSwLayer1bStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getOrCreateMainArena", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 25 FlatLeanHashLifeAlgorithm_getOrCreateMainArena_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveInCurrentArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 70 FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
          (algSwInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => algSwLayer1StepInvokeSpecial st cls method desc
  | _ => algSwLayer1StepInvokeSpecial st cls method desc

private def algSwLayer1bHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1Hooks with stepInvokeSpecial := algSwLayer1bStepInvokeSpecial }

/-- Layer-1c `invokespecial` adding `FlatLeanHashLifeAlgorithm.resolveCellStateInArena`. -/
private def algSwLayer1cStepInvokeSpecial (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "resolveCellStateInArena", "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;",
        cs :: self :: rest =>
      match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => algSwLayer1bStepInvokeSpecial st cls method desc
  | _ => algSwLayer1bStepInvokeSpecial st cls method desc

private def algSwLayer1cHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1bHooks with stepInvokeSpecial := algSwLayer1cStepInvokeSpecial }

/-- Layer-2 `invokestatic`: synthetic `access$*` bridges and `ResourceStateKt.firstSuccess`
(executing real lifted `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_lambda_0_prog`
→ `ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog`). -/
private def algSwLayer2StepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt" =>
    match method, desc, st.stack with
    | "firstSuccess", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.flow "snapshot" cfgAddr) :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_lambda_0_prog
          (algSwInitState [(0, .heapRef cfgAddr)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 HashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 HashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 LeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 LeanHashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1Hooks 15
          LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMutex_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getOrCreateMainArena",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        self :: rest =>
      match Jvm.runJvmRes algSwLayer1bHooks 15
          FlatLeanHashLifeAlgorithm_access_getOrCreateMainArena_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$resolveCellStateInArena",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;",
        cs :: self :: rest =>
      match Jvm.runJvmRes algSwLayer1cHooks 15
          FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setMainArena$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V",
        arena :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setMainArena_p_prog
          (algSwInitState [(0, self), (1, arena)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$getInitialCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getInitialCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setCurrentCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;I)V",
        v :: self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setCurrentCapacityPow2_p_prog
          (algSwInitState [(0, self), (1, v)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$getCurrentCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getCurrentCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMaxCapacityPow2$p",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;)I",
        self :: rest =>
      match Jvm.runJvmRes algSwBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMaxCapacityPow2_p_prog
          (algSwInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeStatic st cls method desc

private def algSwLayer2Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer1cHooks with stepInvokeStatic := algSwLayer2StepInvokeStatic }

/-- Throw hook for `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`:
propagates real `FlatHashLifeArenaException` thrown by `FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog`. -/
private def algSwFlatStep21ThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokestatic "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
      "access$resolveCellStateInArena" _ =>
    match st.stack with
    | cs :: self :: _ =>
      match Jvm.runJvmResWithHandlers algSwLayer1bHooks [] (fun _ _ => none) 120
          FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (algSwInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | _ => none

/-- Layer-3 `invokestatic`: `BuildersKt.withContext` executing the REAL lifted coroutine body
(`$2.invokeSuspend` / `$2$1.invokeSuspend`) of each of the 4 concrete algorithms. -/
private def algSwLayer3StepInvokeStatic (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .heapRef lamAddr :: _ :: rest =>
      match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | _ => .inr none
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwLayer2StepInvokeStatic st cls method desc

private def algSwLayer3Hooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer2Hooks with stepInvokeStatic := algSwLayer3StepInvokeStatic }

/-- Throw hook for `FlatLeanHashLifeAlgorithm.computeGenerationWithStep`:
1. Propagates `FlatHashLifeArenaException` thrown by `$2$1.invokeSuspend` out of `BuildersKt.withContext`.
2. Implements `Throwables.recordExceptionAndThrow`, which rethrows the recorded `Throwable`. -/
private def algSwFlatStepThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokestatic "kotlinx/coroutines/BuildersKt" "withContext" _ =>
    match st.stack with
    | _ :: .heapRef lamAddr :: _ =>
      match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
          | _ => none
        else none
      | _ => none
    | _ => none
  | .invokestatic "androidx/tracing/Throwables" "recordExceptionAndThrow" _ =>
    match st.stack with
    | exVal :: _ :: _ :: _ :: _ => some (exVal, st.jvmHeap, st.heap)
    | _ => none
  | _ => none

/-- Helper executing the real lifted `computeGenerationWithStep` bytecode of any of the 4 concrete
algorithms (`Naive`, `HashLife`, `LeanHashLife`, `FlatLeanHashLife`). -/
private def algSwRunConcreteAlg (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) :
    Option (Jvm.JvmExecOutcome AlgSwExt × AlgSwState) :=
  match st.jvmHeap.get? algAddr with
  | some (.instance algCls _) =>
    if algCls == algSwClsNaive then
      (Jvm.runJvmRes algSwLayer3Hooks 60 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)).map
        fun (rv, endSt) => (.returned rv, endSt)
    else if algCls == algSwClsHashLife then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else if algCls == algSwClsLeanHl then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        LeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else if algCls == algSwClsFlat then
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState [(0, .heapRef algAddr), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap)
    else none
  | _ => none

/-- Top-level `invokeinterface` dispatcher for `ConfigurableGameOfLifeAlgorithm`: delegates
`GameOfLifeAlgorithm.computeGenerationWithStep` to the selected concrete algorithm's real lifted bytecode. -/
private def algSwTopStepInvokeInterface (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: .heapRef algAddr :: rest =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeInterface st cls method desc

/-- Top-level `invokevirtual` dispatcher for `ConfigurableGameOfLifeAlgorithm`: delegates the
exception-handler fallback `HashLifeAlgorithm.computeGenerationWithStep` to real lifted
`HashLifeAlgorithm_computeGenerationWithStep_prog`. -/
private def algSwTopStepInvokeVirtual (st : AlgSwState) (cls method desc : String) :
    Sum (Option AlgSwState) (Option AlgSwVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: .heapRef algAddr :: rest =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => algSwBaseStepInvokeVirtual st cls method desc

/-- Unified top-level hooks composing `ConfigurableGameOfLifeAlgorithm` with all 4 concrete
algorithms' real lifted JVM bytecode. -/
def algSwTopHooks : Jvm.JvmHooks AlgSwExt AlgSwHeap :=
  { algSwLayer3Hooks with
    stepInvokeInterface := algSwTopStepInvokeInterface
    stepInvokeVirtual := algSwTopStepInvokeVirtual }

/-- Unified top-level throw hook propagating real exceptions (such as `FlatHashLifeArenaException`
from `FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog`) into
`ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers`. -/
def algSwTopThrowHook : Jvm.JvmThrowHook AlgSwExt AlgSwHeap := fun st instr =>
  match instr with
  | .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep" _ =>
    match st.stack with
    | cont :: step :: cs :: .heapRef algAddr :: _ =>
      match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _ => none
  | _ => none

local instance : Jvm.HasDefaultIsZero algSwBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1bHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer1cHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero algSwTopHooks := ⟨rfl⟩

/-! ### Part 5: Real-Bytecode Equivalence Lemmas Across All 5 Classes -/

/-- Real lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` dispatches any
`Preferences.Model.LoadedPreferencesModel` to the exact backing `GameOfLifeAlgorithm` heap address. -/
theorem algSw_getCurrentAlgorithm_equiv (pId dId tId : Nat) (flatCurPow2 : UInt32)
    (prefs : LoadedPreferencesModel) (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) :
    let ch := algSwChoiceOfPref prefs.algorithmChoice
    ∃ resVal endSt,
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hp
          (algSwMkSystemHeap pId dId tId flatCurPow2)) = some (resVal, endSt) ∧
      endSt.jvmHeap.readField? resVal "value" = some (.heapRef (algSwAddrOfChoice ch)) := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hprefs
  subst hprefs
  rcases hpPrefs with ⟨algCh, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  cases algCh <;>
    (dsimp only [algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
       algSwAddrConfigurable, algSwAddrOfChoice, algSwChoiceOfPref,
       algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
     refine ⟨.heapRef 6, ?_⟩
     jvm_prove)

/-! #### 5.0 Reusable Zero-Unfolding Symbolic Stepper Lemmas -/

private theorem algSw_runJvmRes_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokespecial cls method desc))
    (hstep : Jvm.stepInvokeSpecialGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokestatic cls method desc))
    (hstep : Jvm.stepInvokeStaticGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hstep : Jvm.stepInvokeVirtualGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmRes_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokeinterface cls method desc))
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes, hget]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokestatic cls method desc))
    (hnoThrow : throwHook st (.invokestatic cls method desc) = none)
    (hstep : Jvm.stepInvokeStaticGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokeinterface cls method desc))
    (hnoThrow : throwHook st (.invokeinterface cls method desc) = none)
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_runJvmResWithHandlers_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (st st' : Jvm.JvmState Ext Heap) (cls method desc : String)
    (hget : prog[st.pc]? = some (.invokevirtual cls method desc))
    (hnoThrow : throwHook st (.invokevirtual cls method desc) = none)
    (hstep : Jvm.stepInvokeVirtualGeneric hooks st cls method desc = .inl (some st')) :
    Jvm.runJvmResWithHandlers hooks handlers throwHook (fuel + 1) prog st =
      Jvm.runJvmResWithHandlers hooks handlers throwHook fuel prog st' := by
  rw [Jvm.runJvmResWithHandlers, hget]
  dsimp only
  simp only [Jvm.canThrowInstr, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]

private theorem algSw_stepInvokeSpecial_naiveNextGen
    (st : AlgSwState) (csVal self : AlgSwVal) (rest : List AlgSwVal) (cells : List Coord)
    (hstk : st.stack = csVal :: self :: rest)
    (hex : algSwExtractCells st.jvmHeap csVal = some cells) :
    algSwBaseHooks.stepInvokeSpecial st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeNextGeneration"
      "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;" =
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.cellState (.packed
        (Algorithm.KotlinModel.naiveNextGenerationModel
          Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells cells)))) :: rest }) := by
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeSpecial
  rw [hstk]
  change (match algSwExtractCells st.jvmHeap csVal with
    | some cs => Sum.inl (some { st with
        pc := st.pc + 1
        stack := Jvm.JvmVal.ext (AlgSwExt.cellState (AlgSwCellStateRep.packed
          (Algorithm.KotlinModel.naiveNextGenerationModel
            Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells cs)))) :: rest })
    | none => Sum.inr none) = _
  rw [hex]

/-! #### 5.1 `NaiveGameOfLifeAlgorithm` Real Lifted Bytecode -/

private theorem algSw_u32_ofNat_succ_ne_zero {n : Nat} (hlt : n + 1 < 4294967296) :
    (UInt32.ofNat (n + 1) == 0) = false := by
  apply beq_false_of_ne
  intro heq
  have h1 : (UInt32.ofNat (n + 1)).toNat = (0 : UInt32).toNat := congrArg UInt32.toNat heq
  rw [UInt32.toNat_ofNat_of_lt' hlt] at h1
  change n + 1 = 0 at h1
  omega

private theorem algSw_u32_ofNat_succ_sub_one {n : Nat} (hlt : n + 1 < 4294967296) :
    UInt32.ofNat (n + 1) - 1 = UInt32.ofNat n := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_sub_of_le]
  · rw [UInt32.toNat_ofNat_of_lt' hlt, UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)]; rfl
  · change 1 ≤ (UInt32.ofNat (n + 1)).toNat
    rw [UInt32.toNat_ofNat_of_lt' hlt]; omega

private theorem algSw_naive_stepImpl_loop_packed :
    ∀ (n extra : Nat), n < 4294967296 →
      ∀ (self : AlgSwVal) (packed : List UInt64) (locs : Nat → AlgSwVal)
        (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt),
        locs 1 = .ext (.cellState (.packed packed)) →
        locs 2 = .i32 (UInt32.ofNat n) →
        locs 3 = self →
        ∃ outPacked endSt,
          Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + extra)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          some (.ext (.cellState (.packed outPacked)), endSt) ∧
          endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
          (∀ (D : Nat), 5 ≤ D → D ≤ 28 →
            (∀ c ∈ unpackCells packed, AlgSwInBoxMargin D n c) →
            gridOfCells (unpackCells outPacked) = conwayIterate n (gridOfCells (unpackCells packed)))
  | 0, extra, _, self, packed, locs, hp, jh, h1, h2, _ => by
    refine ⟨packed,
      { pc := 23, stack := [.ext (.cellState (.packed packed))],
        locals := locs, jvmHeap := jh, heap := hp },
      ?_, rfl, rfl, fun _ _ _ _ => rfl⟩
    have hf0 : 20 * 0 + 10 + extra = (extra + 6) + 4 := by omega
    rw [hf0]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h2]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ, algSwBaseHooks, Jvm.JvmVal.asI32?, Option.map]
    rw [Jvm.runJvmRes]
    dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog, Jvm.stepInstr,
      List.getElem?_cons_zero, List.getElem?_cons_succ]
    rw [h1]
    rfl
  | n + 1, extra, hlt, self, packed, locs, hp, jh, h1, h2, h3 => by
    have hnz := algSw_u32_ofNat_succ_ne_zero hlt
    have hsub := algSw_u32_ofNat_succ_sub_one hlt
    let nextP := Algorithm.KotlinModel.naiveNextGenerationModel
      Geometry.KotlinModel.getMooreNeighborsModel (algSwPackCells (unpackCells packed))
    let locs' : Nat → AlgSwVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))))
        6 (.i32 (UInt32.ofNat n)))
        3 self) 1 (.ext (.cellState (.packed nextP))))
        2 (.i32 (UInt32.ofNat n))
    have hfuel : 20 * (n + 1) + 10 + extra = (20 * n + 10 + (extra + 1)) + 19 := by omega
    rw [hfuel]
    have hstep1 :
        Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 19)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs', jvmHeap := jh, heap := hp } := by
      have hpc3 :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 19)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (n + 1))], locals := locs, jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 3, stack := [locs 2], locals := locs, jvmHeap := jh, heap := hp } = _
        rw [h2]
      have hifne :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (n + 1))], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp } := by
        change (match Option.map (fun x => x == 0) (some (UInt32.ofNat (n + 1))) with
          | some true => _
          | some false => Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp }
          | none => none) = _
        simp only [Option.map, hnz]
      have hload :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [.ext (.cellState (.packed packed)), self],
              locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [Jvm.setLocal locs 4 (locs 3) 1, Jvm.setLocal locs 4 (locs 3) 3],
            locals := Jvm.setLocal locs 4 (locs 3), jvmHeap := jh, heap := hp } = _
        simp only [Jvm.setLocal, h1, h3]
        rfl
      have hmid :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [.ext (.cellState (.packed packed)), self],
              locals := Jvm.setLocal locs 4 self, jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 11)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 12, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } := rfl
      have hload2 :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 11)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 12, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } := by
        change Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 13, stack := [Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))) 2],
            locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
            jvmHeap := jh, heap := hp } = _
        simp only [Jvm.setLocal, h2]
        rfl
      have htail :
          Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
              locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs', jvmHeap := jh, heap := hp } := by
        have htail0 :
            Jvm.runJvmRes algSwBaseHooks ((20 * n + 10 + (extra + 1)) + 10)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 13, stack := [.i32 (UInt32.ofNat (n + 1))],
                locals := Jvm.setLocal (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmRes algSwBaseHooks (20 * n + 10 + (extra + 1))
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal locs 4 self) 5 (.ext (.cellState (.packed nextP))))
                  6 (.i32 (UInt32.ofNat (n + 1) - 1)))
                  3 self) 1 (.ext (.cellState (.packed nextP))))
                  2 (.i32 (UInt32.ofNat (n + 1) - 1)),
                jvmHeap := jh, heap := hp } := rfl
        rw [htail0, hsub]
      exact hpc3.trans (hifne.trans (hload.trans (hmid.trans (hload2.trans htail))))
    obtain ⟨outPacked, endSt, hrun, hjh', hhp', hsem⟩ :=
      algSw_naive_stepImpl_loop_packed n (extra + 1) (by omega) self nextP locs' hp jh rfl rfl rfl
    refine ⟨outPacked, endSt, hstep1.trans hrun, hjh', hhp', ?_⟩
    intro D hD5 hD28 hbox
    have hbounds : ∀ c ∈ unpackCells packed,
        -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧ -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647 := by
      intro c hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hc)
      unfold InInt32Margin at hm; omega
    obtain ⟨hndPack, hgridPack⟩ := algSwPackCells_correct (unpackCells packed) hbounds
    have hmarginPack : ∀ c ∈ unpackCells (algSwPackCells (unpackCells packed)), InInt32Margin 1 c := by
      intro c hc
      have hmemOrig : c ∈ unpackCells packed :=
        ((algSw_gridOfCells_eq_iff_mem _ _).mp hgridPack c).mp hc
      have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hmemOrig)
      unfold InInt32Margin at hm ⊢; omega
    have hnextGrid : gridOfCells (unpackCells nextP) =
        conwayNextGen (gridOfCells (unpackCells packed)) := by
      rw [← hgridPack]
      exact naiveNextGenerationModel_eq_conwayNextGen (algSwPackCells (unpackCells packed)) hndPack hmarginPack
    have hnextBox : ∀ c ∈ unpackCells nextP, AlgSwInBoxMargin D n c := by
      have hstepEq : gridOfCells (Algorithm.stepGrid (unpackCells packed)) =
          gridOfCells (unpackCells nextP) := by
        rw [algSw_stepGrid_eq_conwayNextGen, hnextGrid]
      exact algSwInBoxMargin_of_gridEq hstepEq (algSwInBoxMargin_stepGrid hbox)
    rw [hsem D hD5 hD28 hnextBox, hnextGrid, conwayIterate_succ_left]

theorem algSw_naive_stepImpl_equiv (n : Nat) (hlt : n < 4294967296)
    (self csVal : AlgSwVal) (cells : List Coord)
    (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt)
    (hex : algSwExtractCells jh csVal = some cells) :
    ∃ retVal endSt,
      Jvm.runJvmRes algSwBaseHooks (20 * n + 15)
        NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
      some (retVal, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
      (∀ (D : Nat), 5 ≤ D → D ≤ 28 → (∀ c ∈ cells, AlgSwInBoxMargin D n c) →
        ∃ outCells, algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
          gridOfCells outCells = conwayIterate n (gridOfCells cells)) := by
  cases n with
  | zero =>
    refine ⟨csVal,
      { pc := 23, stack := [csVal],
        locals := Jvm.setLocal
          (algSwInitState [(0, self), (1, csVal), (2, .i32 0)] hp jh).locals 3 self,
        jvmHeap := jh, heap := hp },
      rfl, rfl, rfl, ?_⟩
    intro _ _ _ _
    exact ⟨cells, hex, rfl⟩
  | succ k =>
    have hnz := algSw_u32_ofNat_succ_ne_zero hlt
    have hsub := algSw_u32_ofNat_succ_sub_one hlt
    let initPacked := algSwPackCells cells
    let nextP := Algorithm.KotlinModel.naiveNextGenerationModel
      Geometry.KotlinModel.getMooreNeighborsModel initPacked
    let locs1 : Nat → AlgSwVal :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal
          (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
          3 self) 4 self) 5 (.ext (.cellState (.packed nextP))))
        6 (.i32 (UInt32.ofNat k))) 3 self) 1 (.ext (.cellState (.packed nextP))))
        2 (.i32 (UInt32.ofNat k))
    have hfuel : 20 * (k + 1) + 15 = (20 * k + 10 + 4) + 21 := by omega
    have hstep0 :
        Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 21)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh) =
        Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 2, stack := [], locals := locs1, jvmHeap := jh, heap := hp } := by
      have hpc2 :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 21)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh) =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } := rfl
      have hifne :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 18)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } := by
        change (match Option.map (fun x => x == 0) (some (UInt32.ofNat (k + 1))) with
          | some true => _
          | some false => Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 6, stack := [],
                locals := Jvm.setLocal
                  (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                  3 self,
                jvmHeap := jh, heap := hp }
          | none => none) = _
        simp only [Option.map, hnz]
      have hpc10 :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 17)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 6, stack := [],
              locals := Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [csVal, self],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } := rfl
      have hcall :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 13)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 10, stack := [csVal, self],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 11, stack := [.ext (.cellState (.packed nextP))],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } := by
        exact algSw_runJvmRes_invokespecial algSwBaseHooks ((20 * k + 10 + 4) + 12)
          NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
          { pc := 10, stack := [csVal, self],
            locals := Jvm.setLocal (Jvm.setLocal
              (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
              3 self) 4 self,
            jvmHeap := jh, heap := hp }
          { pc := 11, stack := [.ext (.cellState (.packed nextP))],
            locals := Jvm.setLocal (Jvm.setLocal
              (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
              3 self) 4 self,
            jvmHeap := jh, heap := hp }
          "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
          "computeNextGeneration"
          "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/CellState;"
          rfl (algSw_stepInvokeSpecial_naiveNextGen _ csVal self [] cells rfl hex)
      have hpc2' :
          Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 11, stack := [.ext (.cellState (.packed nextP))],
              locals := Jvm.setLocal (Jvm.setLocal
                (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                3 self) 4 self,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
            NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
            { pc := 2, stack := [], locals := locs1, jvmHeap := jh, heap := hp } := by
        have hpc2'' :
            Jvm.runJvmRes algSwBaseHooks ((20 * k + 10 + 4) + 12)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 11, stack := [.ext (.cellState (.packed nextP))],
                locals := Jvm.setLocal (Jvm.setLocal
                  (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                  3 self) 4 self,
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmRes algSwBaseHooks (20 * k + 10 + 4)
              NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal
                    (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat (k + 1)))] hp jh).locals
                    3 self) 4 self) 5 (.ext (.cellState (.packed nextP))))
                  6 (.i32 (UInt32.ofNat (k + 1) - 1))) 3 self) 1 (.ext (.cellState (.packed nextP))))
                  2 (.i32 (UInt32.ofNat (k + 1) - 1)),
                jvmHeap := jh, heap := hp } := rfl
        rw [hpc2'', hsub]
      exact hpc2.trans (hifne.trans (hpc10.trans (hcall.trans hpc2')))
    obtain ⟨outPacked, endSt, hrun, hjh', hhp', hsem⟩ :=
      algSw_naive_stepImpl_loop_packed k 4 (by omega) self nextP locs1 hp jh rfl rfl rfl
    refine ⟨.ext (.cellState (.packed outPacked)), endSt, ?_, hjh', hhp', ?_⟩
    · rw [hfuel, hstep0]; exact hrun
    · intro D hD5 hD28 hbox
      refine ⟨unpackCells outPacked, rfl, ?_⟩
      have hbounds : ∀ c ∈ cells,
          -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧ -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647 := by
        intro c hc
        have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hc)
        unfold InInt32Margin at hm; omega
      obtain ⟨hndPack, hgridPack⟩ := algSwPackCells_correct cells hbounds
      have hmarginPack : ∀ c ∈ unpackCells initPacked, InInt32Margin 1 c := by
        intro c hc
        have hmemOrig : c ∈ cells :=
          ((algSw_gridOfCells_eq_iff_mem _ _).mp hgridPack c).mp hc
        have hm := algSwInBoxMargin_implies_inInt32Margin hD5 hD28 (hbox c hmemOrig)
        unfold InInt32Margin at hm ⊢; omega
      have hnextGrid : gridOfCells (unpackCells nextP) = conwayNextGen (gridOfCells cells) := by
        rw [← hgridPack]
        exact naiveNextGenerationModel_eq_conwayNextGen initPacked hndPack hmarginPack
      have hnextBox : ∀ c ∈ unpackCells nextP, AlgSwInBoxMargin D k c := by
        have hstepEq : gridOfCells (Algorithm.stepGrid cells) = gridOfCells (unpackCells nextP) := by
          rw [algSw_stepGrid_eq_conwayNextGen, hnextGrid]
        exact algSwInBoxMargin_of_gridEq hstepEq (algSwInBoxMargin_stepGrid hbox)
      rw [hsem D hD5 hD28 hnextBox, hnextGrid, conwayIterate_succ_left]

/-! #### 5.2 Full `Configurable + Naive`, `Configurable + LeanHashLife`, and `HashLife` Loop -/

/-- Exact heap-preservation lemma for `algSwHeapWithTail` on `allocFast`. -/
private theorem algSwHeapWithTail_allocFast (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (obj : Jvm.HeapObj AlgSwExt) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).allocFast obj =
      (5 + tail.length,
       algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [obj])) := by
  unfold algSwHeapWithTail Jvm.JvmHeap.allocFast
  simp
  omega

private theorem algSw_readField_of_get (h : Jvm.JvmHeap AlgSwExt) (addr : Nat)
    (cls : String) (fs : List (String × AlgSwVal)) (fname : String)
    (hg : h.get? addr = some (.instance cls fs)) :
    h.readField? (.heapRef addr) fname = (fs.find? (fun (f, _) => f == fname)).map Prod.snd := by
  cases h with | mk objs statics =>
  cases objs with | mk l =>
  unfold Jvm.JvmHeap.get? at hg
  unfold Jvm.JvmHeap.readField?
  simp only [List.getElem?_toArray] at hg
  dsimp only
  rw [hg]

private theorem algSw_packCoord32_hi (ox oy : Int32) :
    ((packCoord32 ox oy) >>> 32).toUInt32.toInt32 = ox := by
  have h := congrArg Prod.fst (unpackCoord_packCoord32 ox oy)
  unfold unpackCoord at h
  exact Int32.toInt_inj.mp h

private theorem algSw_packCoord32_lo (ox oy : Int32) :
    (packCoord32 ox oy).toUInt32.toInt32 = oy := by
  have h := congrArg Prod.snd (unpackCoord_packCoord32 ox oy)
  unfold unpackCoord at h
  exact Int32.toInt_inj.mp h

private theorem algSwHeapWithTail_get_tail_end (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (obj : Jvm.HeapObj AlgSwExt) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [obj])).get?
      (5 + tail.length) = some obj := by
  unfold algSwHeapWithTail Jvm.JvmHeap.get?
  dsimp only
  have h5 : 5 + tail.length = tail.length + 5 := by omega
  rw [h5]
  simp

private theorem algSwHeapWithTail_readField_tail_end (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt))
    (cls : String) (fs : List (String × AlgSwVal)) (fname : String) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena
        (tail ++ [.instance cls fs])).readField? (.heapRef (5 + tail.length)) fname =
      (fs.find? (fun (f, _) => f == fname)).map Prod.snd :=
  algSw_readField_of_get _ _ cls fs fname
    (algSwHeapWithTail_get_tail_end pId dId tId hlGens flatCurPow2 flatMainArena tail
      (.instance cls fs))

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `LeanHashLifeAlgorithm`**:
executes `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog` →
`LeanHashLifeAlgorithm_computeGenerationWithStep_prog` →
`LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog` →
`LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog` (calling Lean's compiled
`Algorithm.computeGenerationStep`) in ONE end-to-end symbolic bytecode proof for ANY `step : UInt32`! -/
theorem algSw_configurable_leanHashLife_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .leanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hboxD : hp.boxDepth = D)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hprefs hboxD
  subst hpPrefs boxDepth
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let stepSt := algSwToHashLifeStepState D (algSwRepCells rep)
  let off0 := packCoord32 stepSt.offsetX stepSt.offsetY
  let stepSt' : Algorithm.HashLifeStepState :=
    { offsetX := (off0 >>> 32).toUInt32.toInt32,
      offsetY := off0.toUInt32.toInt32,
      macroCell := stepSt.macroCell }
  let batchRes' := Algorithm.computeGenerationStep (UInt32.ofNat n) stepSt' 0 256 1024
    (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep)
  have hrun :
      ∃ endSt,
        Jvm.runJvmResWithHandlers algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook 220
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
          (algSwInitState
            [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
             (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
            { prefs := ⟨.leanHashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
              boxDepth := D, flatResolveRes := flatResolveRes, flatFitsInInt := flatFitsInInt,
              mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
            (algSwMkSystemHeap pId dId tId flatCurPow2)) =
          some (.returned (.heapRef 14), endSt) ∧
        endSt.jvmHeap.get? 14 = some (.instance algSwClsHlCellState
          [("macroCell", .ext (.macroCell batchRes'.finalState.macroCell)),
           ("offset", .i64
             ((UInt64.ofBitVec (batchRes'.finalState.offsetX.toUInt32.toBitVec.signExtend 64) <<< 32) |||
              (UInt64.ofBitVec (batchRes'.finalState.offsetY.toUInt32.toBitVec.signExtend 64) &&& 4294967295)))]) := by
    dsimp only [batchRes', stepSt', off0, stepSt, algSwMkSystemHeap, algSwHeapWithTail,
      algSwBaseHeap, algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife,
      algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
    jvm_prove
  obtain ⟨endSt, hExec, hObj⟩ := hrun
  have hstEq : stepSt' = stepSt := by
    dsimp only [stepSt', off0]
    cases stepSt with | mk ox oy mc =>
    dsimp only
    rw [algSw_packCoord32_hi, algSw_packCoord32_lo]
  have hBatchEq : batchRes' = Algorithm.computeGenerationStep (UInt32.ofNat n) stepSt 0 256 1024
      (fun s => Algorithm.stepHashLifeStateWith s Algorithm.hashLifeStep) := by
    dsimp only [batchRes']
    rw [hstEq]
  have hPackEq :
      ((UInt64.ofBitVec (batchRes'.finalState.offsetX.toUInt32.toBitVec.signExtend 64) <<< 32) |||
       (UInt64.ofBitVec (batchRes'.finalState.offsetY.toUInt32.toBitVec.signExtend 64) &&& 4294967295)) =
      packCoord32 batchRes'.finalState.offsetX batchRes'.finalState.offsetY := by
    rw [i2l_shl32, i2l_and_low32]
    rfl
  have hReadOff := algSw_readField_of_get endSt.jvmHeap 14 _ _ "offset" hObj
  have hReadMc := algSw_readField_of_get endSt.jvmHeap 14 _ _ "macroCell" hObj
  have hExtract :
      algSwExtractCells endSt.jvmHeap (.heapRef 14) =
        some (Algorithm.hashLifeToGrid batchRes'.finalState.toCellState) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hObj, hReadOff, hReadMc]
    have hmcNeOff : ("macroCell" == "offset") = false := rfl
    simp only [beq_self_eq_true, ↓reduceIte, List.find?, hmcNeOff, Option.map_some, hPackEq,
      unpackCoord_packCoord32]
    rfl
  have hbounds : ∀ c ∈ algSwRepCells rep,
      -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
      -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) := by
    intro c hc
    rcases hbox c hc with ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨_, hwf, hdep, hok, hctr, hgridInit⟩ :=
    algSwToHashLifeStepState_correct (by omega) hD28 (algSwRepCells rep) hbounds
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hStepSem := algSw_leanComputeGenerationStep_eq_conwayIterate
    (UInt32.ofNat n) stepSt 0 256 1024 hwf hok (by rw [hdep, htoNat]; exact hdn)
    (by rw [hctr]; dsimp only; omega) (by rw [hctr]; dsimp only; omega)
  rw [htoNat, hgridInit] at hStepSem
  rw [← hBatchEq] at hStepSem
  exact ⟨.heapRef 14, endSt, Algorithm.hashLifeToGrid batchRes'.finalState.toCellState,
    hExec, hExtract, hStepSem⟩

/-- **Full Real-Lifted-Bytecode Proof for `FlatLeanHashLifeAlgorithm` Arena Overflow**:
when `flatResolveRes = none` and `flatCurPow2 = 18` (`maxCapacityPow2`), running real lifted
`FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog` executes `.athrow` of
`FlatHashLifeArenaException` inside `FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog`,
resets `mainArena = null` and `currentCapacityPow2 = 14`, releases `mutex.unlock`, closes the
trace section, and propagates `.thrown (.heapRef exAddr)` with `FlatHashLifeArenaException`! -/
theorem algSw_flatLean_overflow_throws
    (pId dId tId contId n : Nat) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hnone : hp.flatResolveRes = none)
    (o5 o6 o7 : Jvm.HeapObj AlgSwExt) :
    let jh := algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7]
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp jh) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance algSwClsFlatEx
        [("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")]) ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      endSt.heap.mutexLocks = hp.mutexLocks + 1 ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks + 1 ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount + 1 := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hnone
  subst hnone
  dsimp only [algSwHeapWithTail, algSwBaseHeap, algSwAddrFlatLeanHashLife,
    algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrConfigurable]
  refine ⟨12, ?_⟩
  jvm_prove

/-! #### 5.3 Full `ConfigurableGameOfLifeAlgorithm` → `NaiveGameOfLifeAlgorithm` -/

private theorem algSw_stepFastN_exists {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (n fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instrs : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    {α : Type} (proj : Nat × Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap → α) (expected : α)
    (h : (Jvm.stepFastN hooks n fuel prog pc instrs st).map proj = some expected) :
    ∃ rem nextPc nextInstrs nextSt,
      Jvm.runJvmResFast hooks fuel prog pc instrs st =
        Jvm.runJvmResFast hooks rem prog nextPc nextInstrs nextSt ∧
      proj (rem, nextPc, nextInstrs, nextSt) = expected := by
  cases hs : Jvm.stepFastN hooks n fuel prog pc instrs st with
  | none => rw [hs] at h; cases h
  | some q =>
    rcases q with ⟨rem, nextPc, nextInstrs, nextSt⟩
    rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨rem, nextPc, nextInstrs, nextSt, Jvm.runJvmResFast_of_stepFastN _ _ _ _ _ _ _ _ _ _ _ hs, h⟩

private theorem algSw_stepFastWithHandlersN_exists {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (n fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instrs : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    {α : Type} (proj : Nat × Nat × List Jvm.JvmInstr × Jvm.JvmState Ext Heap → α) (expected : α)
    (h : (Jvm.stepFastWithHandlersN hooks handlers throwHook n fuel prog pc instrs st).map proj =
      some expected) :
    ∃ rem nextPc nextInstrs nextSt,
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog pc instrs st =
        Jvm.runJvmResWithHandlersFast hooks handlers throwHook rem prog nextPc nextInstrs nextSt ∧
      proj (rem, nextPc, nextInstrs, nextSt) = expected := by
  cases hs : Jvm.stepFastWithHandlersN hooks handlers throwHook n fuel prog pc instrs st with
  | none => rw [hs] at h; cases h
  | some q =>
    rcases q with ⟨rem, nextPc, nextInstrs, nextSt⟩
    rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h
    exact ⟨rem, nextPc, nextInstrs, nextSt,
      Jvm.runJvmResWithHandlersFast_of_stepN _ _ _ _ _ _ _ _ _ _ _ _ _ hs, h⟩

private theorem algSw_heap_eq_withTail_of_take5 (jh : Jvm.JvmHeap AlgSwExt)
    (pId dId tId : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (hstat : jh.statics = algSwBaseHeap.statics)
    (htake : jh.objects.toList.take 5 =
      (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena []).objects.toList) :
    jh = algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (jh.objects.toList.drop 5) := by
  cases jh with | mk objs statics =>
  cases objs with | mk l =>
  dsimp only at hstat htake
  have hsplit := (List.take_append_drop 5 l).symm
  rw [htake] at hsplit
  unfold algSwHeapWithTail at hsplit ⊢
  dsimp only at hsplit ⊢
  rw [List.append_nil] at hsplit
  subst hstat
  congr 1
  congr 1

private theorem algSw_list_len3_exists {α : Type} (l : List α) (h : l.length = 3) :
    ∃ a b c, l = [a, b, c] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, rfl⟩

private theorem algSw_fast_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hstep : Jvm.stepInvokeStaticGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_invokestatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokestatic cls method desc) = none)
    (hstep : Jvm.stepInvokeStaticGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokestatic cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokeinterface {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokeinterface cls method desc) = none)
    (hstep : Jvm.stepInvokeInterfaceGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokeinterface cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokevirtual {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokevirtual cls method desc) = none)
    (hstep : Jvm.stepInvokeVirtualGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokevirtual cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, ↓reduceIte]

private theorem algSw_fastH_invokeinterface_throw {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st stCatch : Jvm.JvmState Ext Heap)
    (cls method desc : String) (exVal : Jvm.JvmVal Ext) (jh' : Jvm.JvmHeap Ext) (hp' : Heap)
    (hthrow : throwHook { st with pc := pc } (.invokeinterface cls method desc) = some (exVal, jh', hp'))
    (hdisp : Jvm.dispatchException hooks handlers pc
      { st with pc := pc, jvmHeap := jh', heap := hp' } exVal = some (.inl stCatch)) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
        (.invokeinterface cls method desc :: rest) st =
      Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog stCatch.pc
        (prog.drop stCatch.pc) stCatch := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  simp only [Bool.false_eq_true, ↓reduceIte, hthrow]
  rw [hdisp]

private theorem algSw_stepTop_invokeinterface_ret
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.returned rv, endSt)) :
    Jvm.stepInvokeInterfaceGeneric algSwTopHooks st
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) ∧
    algSwTopThrowHook st
      (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
  constructor
  · change algSwTopHooks.stepInvokeInterface st
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
    dsimp only [algSwTopHooks]
    unfold algSwTopStepInvokeInterface
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
      | _ => Sum.inr none) = _
    rw [hrun]
  · unfold algSwTopThrowHook
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none) = none
    rw [hrun]

private theorem algSw_stepTop_invokeinterface_thrown
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (exVal : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.thrown exVal, endSt)) :
    algSwTopThrowHook st
      (.invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      some (exVal, endSt.jvmHeap, endSt.heap) := by
  unfold algSwTopThrowHook
  rw [hstk]
  change (match algSwRunConcreteAlg st algAddr cs step cont with
    | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
    | _ => none) = _
  rw [hrun]

private theorem algSw_stepTop_invokevirtual_hl_ret
    (st : AlgSwState) (algAddr : Nat) (cs step cont : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: step :: cs :: .heapRef algAddr :: rest)
    (hrun : algSwRunConcreteAlg st algAddr cs step cont = some (.returned rv, endSt)) :
    Jvm.stepInvokeVirtualGeneric algSwTopHooks st
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) ∧
    algSwTopThrowHook st
      (.invokevirtual "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
  constructor
  · change algSwTopHooks.stepInvokeVirtual st
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
      "computeGenerationWithStep"
      "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
    dsimp only [algSwTopHooks]
    unfold algSwTopStepInvokeVirtual
    rw [hstk]
    change (match algSwRunConcreteAlg st algAddr cs step cont with
      | some (.returned rv, endSt) =>
        Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
      | _ => Sum.inr none) = _
    rw [hrun]
  · rfl

private theorem algSw_stepLayer3_withContext_naive
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsNaiveStep2 fs))
    (hrun : Jvm.runJvmRes algSwLayer2Hooks 40
      NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have h1 :
      ((match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | none => Sum.inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) : Sum (Option AlgSwState) (Option AlgSwVal)) =
      Sum.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
    rw [hget]
    simp only [beq_self_eq_true, ↓reduceIte, hrun]
  exact h1

private theorem algSw_stepLayer1_naiveStepImpl
    (st : AlgSwState) (step : UInt32) (cs self : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = .i32 step :: cs :: self :: rest)
    (hrun : Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
      NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer1Hooks.stepInvokeSpecial st
    "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
    "computeGenerationWithStepImpl"
    "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" = _
  dsimp only [algSwLayer1Hooks]
  unfold algSwLayer1StepInvokeSpecial
  rw [hstk]
  change (match Jvm.runJvmRes algSwBaseHooks (20 * step.toNat + 15)
      NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, .i32 step)] st.heap st.jvmHeap) with
    | some (rv, endSt) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
    | none => Sum.inr none) = _
  rw [hrun]

private theorem algSw_stepLayer2_naiveAccessStepImpl
    (st : AlgSwState) (step cs self : AlgSwVal) (rest : List AlgSwVal)
    (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = step :: cs :: self :: rest)
    (hrun : Jvm.runJvmRes algSwLayer1Hooks 15
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) =
      some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "access$computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer2Hooks.stepInvokeStatic st
    "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
    "access$computeGenerationWithStepImpl"
    "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;" = _
  dsimp only [algSwLayer2Hooks]
  unfold algSwLayer2StepInvokeStatic
  rw [hstk]
  change (match Jvm.runJvmRes algSwLayer1Hooks 15
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
      (algSwInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
    | some (rv, endSt) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
    | none => Sum.inr none) = _
  rw [hrun]

private theorem algSw_naive_access_stepImpl_equiv
    (n : Nat) (hn : n < 2 ^ 30) (self csVal : AlgSwVal) (cells : List Coord)
    (hp : AlgSwHeap) (jh : Jvm.JvmHeap AlgSwExt)
    (hex : algSwExtractCells jh csVal = some cells) :
    ∃ retVal endSt,
      Jvm.runJvmRes algSwLayer1Hooks 15
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
        some (retVal, endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp ∧
      (∀ D, 5 ≤ D → D ≤ 28 → (∀ c ∈ cells, AlgSwInBoxMargin D n c) →
        ∃ outCells, algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
          gridOfCells outCells = conwayIterate n (gridOfCells cells)) := by
  obtain ⟨retVal, innerEnd, hinner, hjh, hhp, hsem⟩ :=
    algSw_naive_stepImpl_equiv n (by omega) self csVal cells hp jh hex
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hpc3 :
      Jvm.runJvmRes algSwLayer1Hooks 15
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh) =
      Jvm.runJvmRes algSwLayer1Hooks 12
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } := rfl
  have hcall :
      Jvm.runJvmRes algSwLayer1Hooks 12
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } =
      Jvm.runJvmRes algSwLayer1Hooks 11
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } := by
    apply algSw_runJvmRes_invokespecial algSwLayer1Hooks 11
      NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog _ _
      "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
      "computeGenerationWithStepImpl"
      "(Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;"
      rfl
    have hStep := algSw_stepLayer1_naiveStepImpl
      { pc := 3, stack := [.i32 (UInt32.ofNat n), csVal, self],
        locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
        jvmHeap := jh, heap := hp }
      (UInt32.ofNat n) csVal self [] retVal innerEnd rfl (by rw [htoNat]; exact hinner)
    rw [hjh, hhp] at hStep
    exact hStep
  have hret :
      Jvm.runJvmRes algSwLayer1Hooks 11
        NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp } =
      some (retVal,
        { pc := 4, stack := [retVal],
          locals := (algSwInitState [(0, self), (1, csVal), (2, .i32 (UInt32.ofNat n))] hp jh).locals,
          jvmHeap := jh, heap := hp }) := rfl
  refine ⟨retVal, _, hpc3.trans (hcall.trans hret), rfl, rfl, ?_⟩
  intro D hD5 hD28 hbox
  have ⟨outCells, hexOut, hgridOut⟩ := hsem D hD5 hD28 hbox
  rw [hjh] at hexOut
  exact ⟨outCells, hexOut, hgridOut⟩

private theorem algSw_naive_computeGenerationWithStep_equiv
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hn : n < 2 ^ 30)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep) (contAddr : Nat)
    (hp : AlgSwHeap) (o5 o6 o7 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]
    ∃ retVal endSt outCells,
      Jvm.runJvmRes algSwLayer3Hooks 60
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 0), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef contAddr)]
          hp jh) =
        some (retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  intro jh
  -- Step 1: Step Naive.computeGenerationWithStep for 44 steps (pc 0 → pc 44) in C++ kernel via jvm_rfl!
  let stN0 := algSwInitState
    [(0, .heapRef 0), (1, .ext (.cellState rep)), (2, .i32 (UInt32.ofNat n)), (3, .heapRef contAddr)] hp jh
  have hStep44 := algSw_stepFastN_exists algSwLayer3Hooks 44 60
    NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog stN0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.jvmHeap.get? 8))
    (16, 44, NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 44, 44,
      [.heapRef contAddr, .heapRef 8, .ext (.coroutineCtx dId)], hp,
      some (.instance algSwClsNaiveStep2
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 0)]))
    (by
      dsimp only [stN0, jh, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem44, pc44, instrs44, st44, hTo44, hProj44⟩ := hStep44
  simp only [Prod.mk.injEq] at hProj44
  obtain ⟨rfl, rfl, rfl, hpc44, hstk44, hhp44, hgetLam⟩ := hProj44
  let jhLam := st44.jvmHeap
  -- Step 2: Run Naive$2.invokeSuspend (pc 0 → 13 → 14 → return) using algSw_naive_access_stepImpl_equiv!
  obtain ⟨retVal, accEnd, hAcc, hAccJh, hAccHp, hAccSem⟩ :=
    algSw_naive_access_stepImpl_equiv n hn (.heapRef 0) (.ext (.cellState rep))
      (algSwRepCells rep) hp jhLam rfl
  obtain ⟨outCells, hexOut, hgridOut⟩ := hAccSem D hD5 hD28 hbox
  rw [hAccJh] at hexOut
  have hSuspRun :
      ∃ suspEnd,
        Jvm.runJvmRes algSwLayer2Hooks 40
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          (algSwInitState [(0, .heapRef 8), (1, .ext .unitObj)] hp jhLam) =
          some (retVal, suspEnd) ∧
        suspEnd.jvmHeap = jhLam ∧ suspEnd.heap = hp := by
    let stS0 := algSwInitState [(0, .heapRef 8), (1, .ext .unitObj)] hp jhLam
    have hS13 :
        Jvm.runJvmRes algSwLayer2Hooks 40
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog stS0 =
        Jvm.runJvmRes algSwLayer2Hooks 27
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } := by
      have h05 :
          Jvm.runJvmRes algSwLayer2Hooks 40
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog stS0 =
          Jvm.runJvmRes algSwLayer2Hooks 35
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 5, stack := [.heapRef 8] } := rfl
      have h56 :
          Jvm.runJvmRes algSwLayer2Hooks 35
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 5, stack := [.heapRef 8] } =
          Jvm.runJvmRes algSwLayer2Hooks 34
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 6, stack := [.i32 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h68 :
          Jvm.runJvmRes algSwLayer2Hooks 34
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 6, stack := [.i32 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 32
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 8, stack := [.heapRef 8] } := rfl
      have h89 :
          Jvm.runJvmRes algSwLayer2Hooks 32
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 8, stack := [.heapRef 8] } =
          Jvm.runJvmRes algSwLayer2Hooks 31
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 9, stack := [.heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h910 :
          Jvm.runJvmRes algSwLayer2Hooks 31
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 9, stack := [.heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 30
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 10, stack := [.heapRef 8, .heapRef 0] } := rfl
      have h1011 :
          Jvm.runJvmRes algSwLayer2Hooks 30
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 10, stack := [.heapRef 8, .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 29
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 11, stack := [.ext (.cellState rep), .heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      have h1112 :
          Jvm.runJvmRes algSwLayer2Hooks 29
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 11, stack := [.ext (.cellState rep), .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 28
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 12, stack := [.heapRef 8, .ext (.cellState rep), .heapRef 0] } := rfl
      have h1213 :
          Jvm.runJvmRes algSwLayer2Hooks 28
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 12, stack := [.heapRef 8, .ext (.cellState rep), .heapRef 0] } =
          Jvm.runJvmRes algSwLayer2Hooks 27
            NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
            { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } := by
        rw [Jvm.runJvmRes]; dsimp only [NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Jvm.stepInstr, algSwLayer2Hooks,
          algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, stS0,
          algSwInitState, Jvm.initJvmState, jhLam]
        rw [hgetLam]; rfl
      exact h05.trans (h56.trans (h68.trans (h89.trans (h910.trans (h1011.trans (h1112.trans h1213))))))
    have hS1314 :
        Jvm.runJvmRes algSwLayer2Hooks 27
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] } =
        Jvm.runJvmRes algSwLayer2Hooks 26
          NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
          { stS0 with pc := 14, stack := [retVal] } := by
      have hS := algSw_stepLayer2_naiveAccessStepImpl
        { stS0 with pc := 13, stack := [.i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0] }
        (.i32 (UInt32.ofNat n)) (.ext (.cellState rep)) (.heapRef 0) [] retVal accEnd rfl hAcc
      rw [hAccJh, hAccHp] at hS
      exact algSw_runJvmRes_invokestatic algSwLayer2Hooks 26
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog _ _
        "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lcom/alexvanyo/composelife/model/CellState;"
        rfl hS
    exact ⟨{ stS0 with pc := 14, stack := [retVal] }, hS13.trans (hS1314.trans rfl), rfl, rfl⟩
  obtain ⟨suspEnd, hSuspExec, hSuspJh, hSuspHp⟩ := hSuspRun
  -- Step 3: Step pc 44 (withContext) and pc 45 (areturn) in Naive.computeGenerationWithStep!
  have hDrop44 : NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 44 =
      [.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
       .areturn] := rfl
  have hW := algSw_stepLayer3_withContext_naive { st44 with pc := 44 }
    8 (.ext (.coroutineCtx dId)) (.heapRef contAddr) [] _ retVal suspEnd
    hstk44 hgetLam (by rw [hhp44]; exact hSuspExec)
  rw [hSuspJh, hSuspHp] at hW
  have hExecFast :
      Jvm.runJvmResFast algSwLayer3Hooks 60
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog stN0 =
      some (retVal, { st44 with pc := 45, stack := [retVal], heap := hp, jvmHeap := jhLam }) := by
    rw [hTo44, hDrop44, algSw_fast_invokestatic (hstep := hW) (hpc := rfl)]
    rfl
  exact ⟨retVal, { st44 with pc := 45, stack := [retVal], heap := hp, jvmHeap := jhLam }, outCells,
    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-- Reusable return tail for `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog`:
from pc 85 (right after `invokeinterface GameOfLifeAlgorithm.computeGenerationWithStep`) or
pc 136 (right after fallback `invokevirtual HashLifeAlgorithm.computeGenerationWithStep`),
any valid `CellState` return value (`algSwExtractCells jh retVal = some outCells`) bypasses the
`COROUTINE_SUSPENDED` check, passes `checkcast CellState`, and returns `retVal` at pc 166! -/
private theorem algSw_cfg_pc85_return
    (fuel : Nat) (hfuel : 10 ≤ fuel) (locs : Nat → AlgSwVal) (hloc9 : locs 9 = .ext .suspended)
    (retVal : AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) (outCells : List Coord)
    (hex : algSwExtractCells jh retVal = some outCells) :
    Jvm.runJvmResWithHandlersFast algSwTopHooks
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
      algSwTopThrowHook fuel
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
      (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85)
      { pc := 85, stack := [retVal], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned retVal,
      { pc := 166, stack := [retVal], locals := Jvm.setLocal locs 5 retVal, jvmHeap := jh, heap := hp }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 10 := ⟨fuel - 10, by omega⟩
  have hd85 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 =
      .dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87 := rfl
  have hd87 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87 =
      .if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88 := rfl
  have hd105 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105 =
      .checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108 := rfl
  have hd165 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165 =
      [.aload 5, .areturn, .newClass "java/lang/IllegalStateException", .dup,
       .ldcStr "call to 'resume' before 'invoke' with coroutine",
       .invokespecial "java/lang/IllegalStateException" "<init>" "(Ljava/lang/String;)V", .athrow] := rfl
  cases retVal with
  | ext e =>
    cases e <;> try (simp [algSwExtractCells, algSwReifyCellState] at hex)
    rename_i r
    rw [hd85]
    have h85 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 10)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
          (.dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
          { pc := 85, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 8)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
          { pc := 87, stack := [.ext .suspended, .ext (.cellState r), .ext (.cellState r)],
            locals := locs, jvmHeap := jh, heap := hp } := by
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
        Jvm.JvmVal.isCat2]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
    rw [h85, hd87]
    have h87 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 8)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
          (.if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88)
          { pc := 87, stack := [.ext .suspended, .ext (.cellState r), .ext (.cellState r)],
            locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 7)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105)
          { pc := 105, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } := rfl
    rw [h87, hd105]
    have h105 :
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 7)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
          (.checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
          { pc := 105, stack := [.ext (.cellState r)], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwTopHooks
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
          algSwTopThrowHook (f' + 4)
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 165
          (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165)
          { pc := 165, stack := [], locals := Jvm.setLocal locs 5 (.ext (.cellState r)),
            jvmHeap := jh, heap := hp } := rfl
    rw [h105, hd165]
    rfl
  | heapRef addr =>
    unfold algSwExtractCells algSwReifyCellState at hex
    dsimp only at hex
    cases hg : jh.get? addr with
    | none => rw [hg] at hex; simp at hex
    | some obj =>
      cases obj <;> try (rw [hg] at hex; simp at hex)
      rename_i cls fs
      have hSub : algSwIsSubtypeOf cls "com/alexvanyo/composelife/model/CellState" = true := by
        by_cases h1 : cls = algSwClsHlCellState
        · subst h1; rfl
        · by_cases h2 : cls = algSwClsFlatCellState
          · subst h2; rfl
          · simp [h1, h2] at hex
      rw [hd85]
      have h85 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 10)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 85
            (.dup :: .aload 9 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
            { pc := 85, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 8)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 87)
            { pc := 87, stack := [.ext .suspended, .heapRef addr, .heapRef addr],
              locals := locs, jvmHeap := jh, heap := hp } := by
        dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
          Jvm.JvmVal.isCat2]
        simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
      rw [h85, hd87]
      have h87 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 8)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 87
            (.if_acmpne 105 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 88)
            { pc := 87, stack := [.ext .suspended, .heapRef addr, .heapRef addr],
              locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 7)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 105)
            { pc := 105, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } := rfl
      rw [h87, hd105]
      have h105 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 7)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 105
            (.checkcast "com/alexvanyo/composelife/model/CellState" :: .astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 105, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 6)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 106
            (.astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 106, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } := by
        dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
          algSwTopHooks, algSwLayer3Hooks, algSwLayer2Hooks, algSwLayer1cHooks,
          algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, algSwTopThrowHook]
        simp only [Bool.false_eq_true, ↓reduceIte, Jvm.evalCheckCast, Jvm.JvmHeap.checkCast,
          Jvm.JvmHeap.checkInstanceOf, Jvm.HeapObj.matchesType, hg, hSub, Bool.or_true]
      rw [h105]
      have h106 :
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 6)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 106
            (.astore 5 :: .goto 165 ::
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 108)
            { pc := 106, stack := [.heapRef addr], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwTopHooks
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
            algSwTopThrowHook (f' + 4)
            ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 165
            (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 165)
            { pc := 165, stack := [], locals := Jvm.setLocal locs 5 (.heapRef addr),
              jvmHeap := jh, heap := hp } := rfl
      rw [h106, hd165]
      rfl
  | null | unit | uninit | i32 _ | i64 _ | f32 _ | f64 _ | bool _ | allocRef _
  | str _ | classRef _ | boxedBool _ | boxedByte _ | boxedUByte _ | boxedInt _
  | boxedUInt _ | boxedLong _ | boxedULong _ | pair _ _ | strArr _ =>
    simp [algSwExtractCells, algSwReifyCellState] at hex

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `NaiveGameOfLifeAlgorithm`**:
executes `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog` →
`NaiveGameOfLifeAlgorithm_access_computeGenerationWithStepImpl_prog` →
`NaiveGameOfLifeAlgorithm_computeGenerationWithStepImpl_prog` for ANY `step : Nat`! -/
theorem algSw_configurable_naive_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hn : n < 2 ^ 30)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .naive)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hprefs
  subst hpPrefs
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.naive, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      boxDepth := boxDepth, flatResolveRes := flatResolveRes, flatFitsInInt := flatFitsInInt,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  -- Step 1: Run Configurable for 57 steps (pc 0 → pc 84) in C++ kernel via jvm_rfl!
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 0], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  -- Step 2: Run Naive.computeGenerationWithStep on st84.jvmHeap!
  obtain ⟨retVal, endStNaive, outCells, hNaiveExec, hexOut, hgridOut⟩ :=
    algSw_naive_computeGenerationWithStep_equiv pId dId tId D n hD5 hD28 hn flatCurPow2
      rep 5 hp0 o5 o6 o7 hbox
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 0
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned retVal, endStNaive) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget0 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 0 =
        some (.instance algSwClsNaive [("dispatchers", .ext (.dispatchers dId))]) := rfl
    rw [hget0]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (Jvm.runJvmRes algSwLayer3Hooks 60 NaiveGameOfLifeAlgorithm_computeGenerationWithStep_prog
      (algSwInitState [(0, .heapRef 0), (1, .ext (.cellState rep)),
        (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0
        (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]))).map
      (fun p => (Jvm.JvmExecOutcome.returned p.1, p.2)) = _
    rw [hNaiveExec]
    rfl
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 0
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] retVal endStNaive
    hstk84 hConcrete
  -- Step 3: Step pc 84 (invokeinterface) and finish pc 85..166 (return)!
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned retVal,
        { pc := 166, stack := [retVal], locals := Jvm.setLocal st84.locals 5 retVal,
          jvmHeap := endStNaive.jvmHeap, heap := endStNaive.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 retVal
      endStNaive.jvmHeap endStNaive.heap outCells hexOut
  exact ⟨retVal, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-! #### 5.4 Full `HashLifeAlgorithm` Loop, `Configurable → HashLife`, and `Configurable → FlatLean (Overflow) → HashLife` Fallback -/

private theorem algSw_int32_toInt_ofInt (z : Int)
    (hlo : -2147483648 ≤ z) (hhi : z ≤ 2147483647) :
    (Int32.ofInt z).toInt = z := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

private theorem algSw_hashLife_offset_roundtrip (st : Algorithm.HashLifeCellState)
    (_hwf : Algorithm.isWellFormed st.macroCell) (hd : st.macroCell.depth ≤ 29)
    (hctr : Algorithm.windowCenter st = (0, 0)) :
    unpackCoord (packCoord32 (Int32.ofInt st.offset.1) (Int32.ofInt st.offset.2)) = st.offset := by
  rw [unpackCoord_packCoord32]
  have hhalf : (2 ^ (st.macroCell.depth - 1) : Int) ≤ 2 ^ 28 := by
    have hpow : (2 : Nat) ^ (st.macroCell.depth - 1) ≤ 2 ^ 28 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast hpow
  have hpos : (1 : Int) ≤ (2 ^ (st.macroCell.depth - 1) : Int) := by
    have h1 : 1 ≤ (2 : Nat) ^ (st.macroCell.depth - 1) := Nat.one_le_two_pow
    exact_mod_cast h1
  unfold Algorithm.windowCenter at hctr
  have h1 : st.offset.1 + (2 ^ (st.macroCell.depth - 1) : Int) = 0 := congrArg Prod.fst hctr
  have h2 : st.offset.2 + (2 ^ (st.macroCell.depth - 1) : Int) = 0 := congrArg Prod.snd hctr
  have hx := algSw_int32_toInt_ofInt st.offset.1 (by omega) (by omega)
  have hy := algSw_int32_toInt_ofInt st.offset.2 (by omega) (by omega)
  rw [hx, hy]

private theorem algSw_hashLifeNext_inv (st : Algorithm.HashLifeCellState)
    (hwf : Algorithm.isWellFormed st.macroCell) (hd : st.macroCell.depth ≤ 29)
    (hctr : Algorithm.windowCenter st = (0, 0)) :
    Algorithm.isWellFormed (Algorithm.hashLifeNextGeneration st).macroCell ∧
    (Algorithm.hashLifeNextGeneration st).macroCell.depth ≤ st.macroCell.depth + 1 ∧
    Algorithm.windowCenter (Algorithm.hashLifeNextGeneration st) = (0, 0) := by
  obtain ⟨hw', hd', _⟩ := Algorithm.hashLifeNextGeneration_correct st hwf (by omega)
  have hc' := Algorithm.windowCenter_nextGeneration st hwf (by omega)
  rw [hctr] at hc'
  exact ⟨hw', hd', hc'⟩

private theorem algSw_stepInvokeSpecial_hlNextGen
    (st : AlgSwState) (csAddr : Nat) (self : AlgSwVal) (rest : List AlgSwVal)
    (off : UInt64) (hlSt : Algorithm.HashLifeCellState)
    (hstk : st.stack = .heapRef csAddr :: self :: rest)
    (hget : st.jvmHeap.get? csAddr = some (.instance algSwClsHlCellState
      [("offset", .i64 off), ("macroCell", .ext (.macroCell hlSt.macroCell))]))
    (hoff : unpackCoord off = hlSt.offset) :
    let nextSt := Algorithm.hashLifeNextGeneration hlSt
    let nextOff := packCoord32 (Int32.ofInt nextSt.offset.1) (Int32.ofInt nextSt.offset.2)
    let allocRes := st.jvmHeap.allocFast (.instance algSwClsHlCellState
      [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextSt.macroCell))])
    Jvm.stepInvokeSpecialGeneric algSwBaseHooks st
      "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
      "computeNextGeneration"
      "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
    .inl (some { st with pc := st.pc + 1, stack := .heapRef allocRes.1 :: rest, jvmHeap := allocRes.2 }) := by
  have hReadOff := algSw_readField_of_get st.jvmHeap csAddr _ _ "offset" hget
  have hReadMc := algSw_readField_of_get st.jvmHeap csAddr _ _ "macroCell" hget
  have hoffNeMc : ("offset" == "macroCell") = false := rfl
  simp only [List.find?, beq_self_eq_true, hoffNeMc, Option.map_some] at hReadOff hReadMc
  change algSwBaseHooks.stepInvokeSpecial st
    "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
    "computeNextGeneration"
    "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" = _
  dsimp only [algSwBaseHooks]
  unfold algSwBaseStepInvokeSpecial
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef csAddr) "offset",
                st.jvmHeap.readField? (.heapRef csAddr) "macroCell" with
    | some (.i64 o), some (.ext (.macroCell mc)) =>
      let hlS : Algorithm.HashLifeCellState := { offset := unpackCoord o, macroCell := mc }
      let nSt := Algorithm.hashLifeNextGeneration hlS
      let nOff := packCoord32 (Int32.ofInt nSt.offset.1) (Int32.ofInt nSt.offset.2)
      let p := st.jvmHeap.allocFast (.instance algSwClsHlCellState
        [("offset", .i64 nOff), ("macroCell", .ext (.macroCell nSt.macroCell))])
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .heapRef p.1 :: rest, jvmHeap := p.2 } : AlgSwState))
    | _, _ => Sum.inr none) = _
  rw [hReadOff, hReadMc]
  dsimp only
  have hhlEq : ({ offset := unpackCoord off, macroCell := hlSt.macroCell } : Algorithm.HashLifeCellState) = hlSt := by
    cases hlSt; simp [hoff]
  rw [hhlEq]

private theorem algSwHeapWithTail_get1 (pId dId tId : Nat) (hlGens : UInt64)
    (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal) (tail : List (Jvm.HeapObj AlgSwExt)) :
    (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? 1 =
      some (.instance algSwClsHashLife
        [("computedGenerations", .i64 hlGens),
         ("dispatchers", .ext (.dispatchers dId)),
         ("tracer", .ext (.tracer tId)),
         ("mutex", .ext (.mutex 1)),
         ("generationsToCacheInMacroCellMaps", .i32 256),
         ("generationsToCacheInLeafNodeMap", .i32 1024),
         ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
         ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
         ("cellNodeMap", .ext (.cache "cellNodeMap")),
         ("level4NodeMap", .ext (.cache "level4NodeMap")),
         ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl

private theorem algSw_setLocal_comm (f : Nat → AlgSwVal) (i j : Nat) (vi vj : AlgSwVal) (hij : i ≠ j) :
    Jvm.setLocal (Jvm.setLocal f i vi) j vj = Jvm.setLocal (Jvm.setLocal f j vj) i vi := by
  funext k
  unfold Jvm.setLocal
  by_cases hkj : k = j
  · subst hkj; simp [hij.symm]
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · simp [hkj, hki]

private theorem algSw_fast_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hstep : Jvm.stepInvokeSpecialGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.invokespecial cls method desc :: rest) st =
      Jvm.runJvmResFast hooks fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fast_ifne_taken {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc target : Nat) (rest : List Jvm.JvmInstr) (v : UInt32) (s : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hiz : hooks.isZero? (.i32 v) = some false) :
    Jvm.runJvmResFast hooks (fuel + 1) prog pc (.ifne target :: rest)
      { pc := pc, stack := .i32 v :: s, locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResFast hooks fuel prog target (prog.drop target)
        { pc := target, stack := s, locals := locs, jvmHeap := jh, heap := hp } := by
  dsimp only [Jvm.runJvmResFast, Jvm.isBranchInstr, Jvm.dispatchBranch]
  rw [hiz]
  rfl

private theorem algSw_hashLife_stepImpl_loop :
    ∀ (n extra pId dId tId : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
      (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (off : UInt64)
      (hlSt : Algorithm.HashLifeCellState) (locs0 : Nat → AlgSwVal) (hp : AlgSwHeap),
      Algorithm.isWellFormed hlSt.macroCell →
      hlSt.macroCell.depth + n ≤ 29 →
      Algorithm.windowCenter hlSt = (0, 0) →
      (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
        some (.instance algSwClsHlCellState
          [("offset", .i64 off), ("macroCell", .ext (.macroCell hlSt.macroCell))]) →
      unpackCoord off = hlSt.offset →
      let locs := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 3 (.heapRef 1))
        1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n))
      ∃ resAddr resOff tail' endSt,
        Jvm.runJvmResFast algSwBaseHooks (30 * n + 40 + extra)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs,
            jvmHeap := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail,
            heap := hp } =
          some (.heapRef resAddr, endSt) ∧
        endSt.jvmHeap =
          algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tail' ∧
        endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState
          [("offset", .i64 resOff),
           ("macroCell", .ext (.macroCell (Algorithm.hashLifeStepN n hlSt).macroCell))]) ∧
        unpackCoord resOff = (Algorithm.hashLifeStepN n hlSt).offset ∧
        endSt.heap.mutexLocks = hp.mutexLocks ∧
        endSt.heap.mutexUnlocks = hp.mutexUnlocks ∧
        endSt.heap.closedTraceCount = hp.closedTraceCount := by
  intro n
  induction n with
  | zero =>
    intro extra pId dId tId hlGens flatCurPow2 flatMainArena tail csAddr off hlSt locs0 hp
      hwf hdn hctr hget hoff locs
    let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    have hfuel : 30 * 0 + 40 + extra = (extra + 1) + 39 := by omega
    rw [hfuel]
    have hBase :
        ∀ f : Nat,
        Jvm.runJvmResFast algSwBaseHooks (f + 39)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        some (.heapRef csAddr,
          { pc := 65, stack := [.heapRef csAddr],
            locals := Jvm.setLocal (Jvm.setLocal locs 4 (.i64 (hlGens - 256))) 6 (.i64 (hlGens - 1024)),
            jvmHeap := jh,
            heap := { hp with prunedCaches := hp.prunedCaches ++
              [("canonicalCellNodeMap", hlGens - 256), ("canonicalLevel4NodeMap", hlGens - 256),
               ("cellNodeMap", hlGens - 256), ("level4NodeMap", hlGens - 256),
               ("leafNodeMap", hlGens - 1024)] } }) := by
      intro f
      have hListAppend :
          ((((hp.prunedCaches ++ [("canonicalCellNodeMap", hlGens - 256)]) ++
            [("canonicalLevel4NodeMap", hlGens - 256)]) ++
            [("cellNodeMap", hlGens - 256)]) ++
            [("level4NodeMap", hlGens - 256)]) ++
            [("leafNodeMap", hlGens - 1024)] =
          hp.prunedCaches ++
            [("canonicalCellNodeMap", hlGens - 256), ("canonicalLevel4NodeMap", hlGens - 256),
             ("cellNodeMap", hlGens - 256), ("level4NodeMap", hlGens - 256),
             ("leafNodeMap", hlGens - 1024)] := by simp [List.append_assoc]
      rw [← hListAppend]
      jvm_rfl
    refine ⟨csAddr, off, tail, _, hBase (extra + 1), ?_, hget, hoff, rfl, rfl, rfl⟩
    have h0 : (UInt64.ofNat 0 : UInt64) = 0 := rfl
    rw [h0, UInt64.add_zero]
  | succ k ih =>
    intro extra pId dId tId hlGens flatCurPow2 flatMainArena tail csAddr off hlSt locs0 hp
      hwf hdn hctr hget hoff locs
    let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    let nextSt := Algorithm.hashLifeNextGeneration hlSt
    let nextOff := packCoord32 (Int32.ofInt nextSt.offset.1) (Int32.ofInt nextSt.offset.2)
    let nextObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
      [("offset", .i64 nextOff), ("macroCell", .ext (.macroCell nextSt.macroCell))]
    let nextAddr := 5 + tail.length
    let jhAlloc := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena (tail ++ [nextObj])
    let jhNext := algSwHeapWithTail pId dId tId (hlGens + 1) flatCurPow2 flatMainArena (tail ++ [nextObj])
    have hnz : (UInt32.ofNat (k + 1) == 0) = false :=
      algSw_u32_ofNat_succ_ne_zero (by change k + 1 < 4294967296; omega)
    have hsub : UInt32.ofNat (k + 1) - 1 = UInt32.ofNat k :=
      algSw_u32_ofNat_succ_sub_one (by change k + 1 < 4294967296; omega)
    have hfuel : 30 * (k + 1) + 40 + extra = (30 * k + 40 + (extra + 3)) + 27 := by omega
    let locsBase := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      4 (.heapRef nextAddr)) 5 (.i64 hlGens)) 5 (.heapRef 1)) 6 (.i32 (UInt32.ofNat k))
    let locsNext := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsBase
      3 (.heapRef 1)) 1 (.heapRef nextAddr)) 2 (.i32 (UInt32.ofNat k))
    have hIter :
        Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 27)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResFast algSwBaseHooks (30 * k + 40 + (extra + 3))
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
          { pc := 2, stack := [], locals := locsNext, jvmHeap := jhNext, heap := hp } := by
      have hd2 : HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2 =
          .iload 2 :: .ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4 := rfl
      have hd40 : HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 40 =
          .aload 3 :: .aload 1 ::
          .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
            "computeNextGeneration"
            "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43 := rfl
      have h242 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 27)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
            { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 23)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
            (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
              "computeNextGeneration"
              "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
              jvmHeap := jh, heap := hp } := by
        rw [hd2]
        have hiz : algSwBaseHooks.isZero? (.i32 (UInt32.ofNat (k + 1))) = some false := by
          change Option.map (fun x => x == 0) (some (UInt32.ofNat (k + 1))) = some false
          simp only [Option.map, hnz]
        have h23 :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 1)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
              (.iload 2 :: .ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4)
              { pc := 2, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 3
              (.ifne 40 :: HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 4)
              { pc := 3, stack := [.i32 (UInt32.ofNat (k + 1))], locals := locs,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        have h4042 :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 2)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 40
              (.aload 3 :: .aload 1 ::
                .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
                  "computeNextGeneration"
                  "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
                HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 40, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
              (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
                "computeNextGeneration"
                "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
                HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [h23 ((30 * k + 40 + (extra + 3)) + 26),
            algSw_fast_ifne_taken algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 25)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 3 40 _ _ [] locs jh hp hiz,
            hd40, h4042 ((30 * k + 40 + (extra + 3)) + 23)]
      have h4243 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 23)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
            (.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
              "computeNextGeneration"
              "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs,
              jvmHeap := jh, heap := hp } =
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 43, stack := [.heapRef nextAddr], locals := locs,
              jvmHeap := jhAlloc, heap := hp } := by
        have hcall := algSw_stepInvokeSpecial_hlNextGen
          { pc := 42, stack := [.heapRef csAddr, .heapRef 1], locals := locs, jvmHeap := jh, heap := hp }
          csAddr (.heapRef 1) [] off hlSt rfl hget hoff
        have halloc := algSwHeapWithTail_allocFast pId dId tId hlGens flatCurPow2 flatMainArena tail nextObj
        dsimp only at hcall
        change Jvm.stepInvokeSpecialGeneric algSwBaseHooks _ _ _ _ =
          .inl (some ({ pc := 43, stack := [.heapRef (jh.allocFast nextObj).1], locals := locs, jvmHeap := (jh.allocFast nextObj).2, heap := hp } : AlgSwState)) at hcall
        rw [halloc] at hcall
        exact algSw_fast_invokespecial algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
          HashLifeAlgorithm_computeGenerationWithStepImpl_prog 42
          (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43) _ _ _ _ _ hcall rfl
      have h4365 :
          Jvm.runJvmResFast algSwBaseHooks ((30 * k + 40 + (extra + 3)) + 22)
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
            { pc := 43, stack := [.heapRef nextAddr], locals := locs,
              jvmHeap := jhAlloc, heap := hp } =
          Jvm.runJvmResFast algSwBaseHooks (30 * k + 40 + (extra + 3))
            HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
            (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
            { pc := 2, stack := [], locals := locsNext, jvmHeap := jhNext, heap := hp } := by
        have hraw :
            ∀ f : Nat,
            Jvm.runJvmResFast algSwBaseHooks (f + 22)
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 43
              (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 43)
              { pc := 43, stack := [.heapRef nextAddr], locals := locs,
                jvmHeap := jhAlloc, heap := hp } =
            Jvm.runJvmResFast algSwBaseHooks f
              HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
              (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
              { pc := 2, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                  (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
                    4 (.heapRef nextAddr)) 5 (.i64 hlGens)) 5 (.heapRef 1))
                    6 (.i32 (UInt32.ofNat (k + 1) - 1)))
                  3 (.heapRef 1)) 1 (.heapRef nextAddr)) 2 (.i32 (UInt32.ofNat (k + 1) - 1)),
                jvmHeap := jhNext, heap := hp } := fun _ => by jvm_rfl
        rw [hraw (30 * k + 40 + (extra + 3)), hsub]
      exact h242.trans (h4243.trans h4365)
    obtain ⟨hwfNext, hdNext, hctrNext⟩ := algSw_hashLifeNext_inv hlSt hwf (by omega) hctr
    have hdNext' : nextSt.macroCell.depth ≤ hlSt.macroCell.depth + 1 := hdNext
    have hgetNext : jhNext.get? nextAddr = some nextObj :=
      algSwHeapWithTail_get_tail_end pId dId tId (hlGens + 1) flatCurPow2 flatMainArena tail nextObj
    have hoffNext : unpackCoord nextOff = nextSt.offset :=
      algSw_hashLife_offset_roundtrip nextSt hwfNext (by omega) hctrNext
    obtain ⟨resAddr, resOff, tail', endSt, hih, hjh', hgetRes, hoffRes, hml, hmu, hct⟩ :=
      ih (extra + 3) pId dId tId (hlGens + 1) flatCurPow2 flatMainArena (tail ++ [nextObj])
        nextAddr nextOff nextSt locsBase hp hwfNext (by omega) hctrNext hgetNext hoffNext
    have hStepEq : Algorithm.hashLifeStepN k nextSt = Algorithm.hashLifeStepN (k + 1) hlSt := rfl
    have hGensEq : hlGens + 1 + UInt64.ofNat k = hlGens + UInt64.ofNat (k + 1) := by
      have : (1 : UInt64) + UInt64.ofNat k = UInt64.ofNat (k + 1) := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by change k < 18446744073709551616; omega),
            UInt64.toNat_ofNat_of_lt' (by change k + 1 < 18446744073709551616; omega)]
        change (1 + k) % 18446744073709551616 = k + 1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [UInt64.add_assoc, this]
    rw [hStepEq] at hgetRes hoffRes
    rw [hGensEq] at hjh'
    exact ⟨resAddr, resOff, tail', endSt, by rw [hfuel, hIter]; exact hih,
      hjh', hgetRes, hoffRes, hml, hmu, hct⟩

private theorem algSw_hashLife_access_stepImpl_equiv
    (pId dId tId n : Nat) (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (off : UInt64)
    (hlSt : Algorithm.HashLifeCellState) (hp : AlgSwHeap)
    (hwf : Algorithm.isWellFormed hlSt.macroCell)
    (hdn : hlSt.macroCell.depth + n ≤ 29)
    (hctr : Algorithm.windowCenter hlSt = (0, 0))
    (hget : (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
      some (.instance algSwClsHlCellState
        [("offset", .i64 off), ("macroCell", .ext (.macroCell hlSt.macroCell))]))
    (hoff : unpackCoord off = hlSt.offset) :
    ∃ resAddr resOff tail' endSt,
      Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))]
          hp (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail)) =
        some (.heapRef resAddr, endSt) ∧
      endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tail' ∧
      endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState
        [("offset", .i64 resOff),
         ("macroCell", .ext (.macroCell (Algorithm.hashLifeStepN n hlSt).macroCell))]) ∧
      unpackCoord resOff = (Algorithm.hashLifeStepN n hlSt).offset ∧
      endSt.heap.mutexLocks = hp.mutexLocks ∧
      endSt.heap.mutexUnlocks = hp.mutexUnlocks ∧
      endSt.heap.closedTraceCount = hp.closedTraceCount := by
  let jh := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
  let stInner0 := algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr), (2, .i32 (UInt32.ofNat n))] hp jh
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  have hlocsEq :
      Jvm.setLocal stInner0.locals 3 (.heapRef 1) =
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1))
        3 (.heapRef 1)) 1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n)) := by
    change Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1))
      1 (.heapRef csAddr)) 2 (.i32 (UInt32.ofNat n))) 3 (.heapRef 1) = _
    rw [algSw_setLocal_comm _ 2 3 _ _ (by omega), algSw_setLocal_comm _ 1 3 _ _ (by omega)]
  have hInnerPc2 :
      ∀ f : Nat,
      Jvm.runJvmResFast algSwBaseHooks (f + 2)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 0
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 =
      Jvm.runJvmResFast algSwBaseHooks f
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog 2
        (HashLifeAlgorithm_computeGenerationWithStepImpl_prog.drop 2)
        { stInner0 with pc := 2, locals := Jvm.setLocal stInner0.locals 3 (.heapRef 1) } := fun _ => by jvm_rfl
  obtain ⟨resAddr, resOff, tail', innerEnd, hloop, hjh', hgetRes, hoffRes, hml, hmu, hct⟩ :=
    algSw_hashLife_stepImpl_loop n 18 pId dId tId hlGens flatCurPow2 flatMainArena tail csAddr off
      hlSt (Jvm.setLocal (fun _ => .i32 0) 0 (.heapRef 1)) hp hwf hdn hctr hget hoff
  have hInner :
      Jvm.runJvmRes algSwBaseHooks (30 * (UInt32.ofNat n).toNat + 60)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 =
      some (.heapRef resAddr, innerEnd) := by
    rw [htoNat]
    have hf60 : 30 * n + 60 = (30 * n + 40 + 18) + 2 := by omega
    rw [hf60]
    exact Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (by rw [hInnerPc2 (30 * n + 40 + 18), hlocsEq]; exact hloop)
  have hStepSpec :
      Jvm.stepInvokeSpecialGeneric algSwLayer1Hooks
        { stInner0 with pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1] }
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap }) := by
    change algSwLayer1Hooks.stepInvokeSpecial _ _ _ _ = _
    dsimp only [algSwLayer1Hooks]
    unfold algSwLayer1StepInvokeSpecial
    change (match Jvm.runJvmRes algSwBaseHooks (30 * (UInt32.ofNat n).toNat + 60)
        HashLifeAlgorithm_computeGenerationWithStepImpl_prog stInner0 with
      | some (rv, eSt) =>
        Sum.inl (some ({ stInner0 with pc := 4, stack := [rv], jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hInner]
  have hRunAcc :
      Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog stInner0 =
      some (.heapRef resAddr,
        { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap }) := by
    apply Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl
    have hprog : HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog =
        [.aload 0, .aload 1, .iload 2,
         .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
           "computeGenerationWithStepImpl"
           "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
         .areturn] := rfl
    rw [hprog]
    have h03 :
        ∀ f : Nat,
        Jvm.runJvmResFast algSwLayer1Hooks (f + 3)
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] 0
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] stInner0 =
        Jvm.runJvmResFast algSwLayer1Hooks f
          [.aload 0, .aload 1, .iload 2,
           .invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn] 3
          [.invokespecial "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
             "computeGenerationWithStepImpl"
             "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
           .areturn]
          { stInner0 with pc := 3, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1] } := fun _ => by jvm_rfl
    rw [h03 12, algSw_fast_invokespecial algSwLayer1Hooks 11 _ 3 [.areturn] _ _ _ _ _ hStepSpec rfl]
    rfl
  exact ⟨resAddr, resOff, tail',
    { stInner0 with pc := 4, stack := [.heapRef resAddr], jvmHeap := innerEnd.jvmHeap, heap := innerEnd.heap },
    hRunAcc, hjh', hgetRes, hoffRes, hml, hmu, hct⟩

/-- Reusable return tail for `HashLifeAlgorithm_computeGenerationWithStep_prog` (pc 352 → 428)
after `withContext` returns `.heapRef resAddr`. -/
private theorem algSw_hashLife_pc352_return
    (fuel : Nat) (hfuel : 15 ≤ fuel) (locs : Nat → AlgSwVal)
    (hloc22 : locs 22 = .ext .suspended) (hloc10 : locs 10 = .ext (.autoCloseable 0))
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) :
    Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
      HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) fuel
      HashLifeAlgorithm_computeGenerationWithStep_prog 352
      (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352)
      { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 428, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
        heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 15 := ⟨fuel - 15, by omega⟩
  have hd352 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 =
      .dup :: .aload 22 :: .if_acmpne 405 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 355 := rfl
  have hd405 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 405 =
      .nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
      .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411 := rfl
  have hd428 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428 =
      .areturn :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 429 := rfl
  rw [hd352]
  have h352 :
      ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
        HashLifeAlgorithm_computeGenerationWithStep_prog 352
        (.dup :: .aload 22 :: .if_acmpne 405 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 355)
        { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
        HashLifeAlgorithm_computeGenerationWithStep_prog 405
        (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 405)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc22]
    rfl
  rw [h352 (f' + 12), hd405]
  have h405 :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 12)
        HashLifeAlgorithm_computeGenerationWithStep_prog 405
        (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 6)
        HashLifeAlgorithm_computeGenerationWithStep_prog 428
        (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
    have hloc10' : Jvm.setLocal locs 12 (.heapRef resAddr) 10 = .ext (.autoCloseable 0) := by
      simp [Jvm.setLocal, hloc10]
    have hloc12' : Jvm.setLocal locs 12 (.heapRef resAddr) 12 = .heapRef resAddr := by
      simp [Jvm.setLocal]
    have h405408 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 3)
          HashLifeAlgorithm_computeGenerationWithStep_prog 405
          (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_prog 408
          (.invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
            .aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 408, stack := [.ext (.autoCloseable 0)],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc10']
    rw [h405408 (f' + 9)]
    have hClose :
        Jvm.stepInvokeInterfaceGeneric algSwLayer3Hooks
          { pc := 408, stack := [.ext (.autoCloseable 0)],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp }
          "java/lang/AutoCloseable" "close" "()V" =
        .inl (some ({ pc := 409, stack := [], locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface algSwLayer3Hooks
      HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f' + 8)
      HashLifeAlgorithm_computeGenerationWithStep_prog 408 _ _ _ _ _ _ rfl hClose rfl]
    have h409428 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) (f + 2)
          HashLifeAlgorithm_computeGenerationWithStep_prog 409
          (.aload 12 :: .goto 428 :: HashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
          { pc := 409, stack := [],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
            heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
          HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_prog 428
          (HashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
          { pc := 428, stack := [.heapRef resAddr],
            locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
            heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc12']
      rfl
    exact h409428 (f' + 6)
  rw [h405, hd428]
  rfl

/-- Reusable fallback return tail for `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog`
(pc 137 → 166) after fallback `invokevirtual HashLifeAlgorithm.computeGenerationWithStep` returns
`.heapRef resAddr`. -/
private theorem algSw_cfg_pc137_return
    (fuel : Nat) (hfuel : 10 ≤ fuel) (locs : Nat → AlgSwVal) (hloc9 : locs 9 = .ext .suspended)
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) (cls : String)
    (fs : List (String × AlgSwVal))
    (hget : jh.get? resAddr = some (.instance cls fs))
    (hsub : algSwIsSubtypeOf cls "com/alexvanyo/composelife/model/CellState" = true) :
    Jvm.runJvmResWithHandlersFast algSwTopHooks
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
      algSwTopThrowHook fuel
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 137
      (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137)
      { pc := 137, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 166, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 5 (.heapRef resAddr), jvmHeap := jh, heap := hp }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 10 := ⟨fuel - 10, by omega⟩
  have hd137 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137 =
      .dup :: .aload 9 :: .if_acmpne 160 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 140 := rfl
  have hd160 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 160 =
      .checkcast "com/alexvanyo/composelife/model/CellState" :: .goto 164 ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 162 := rfl
  have hd164 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 164 =
      .astore 5 :: .aload 5 :: .areturn ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 167 := rfl
  rw [hd137]
  have h137 :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 10)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 137
        (.dup :: .aload 9 :: .if_acmpne 160 :: ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 140)
        { pc := 137, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 7)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 160
        (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 160)
        { pc := 160, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc9]
    rfl
  rw [h137, hd160]
  have h160 :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 7)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 160
        (.checkcast "com/alexvanyo/composelife/model/CellState" :: .goto 164 ::
          ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 162)
        { pc := 160, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook (f' + 5)
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 164
        (ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 164)
        { pc := 164, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      algSwTopHooks, algSwLayer3Hooks, algSwLayer2Hooks, algSwLayer1cHooks,
      algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks, algSwTopThrowHook]
    simp only [Bool.false_eq_true, ↓reduceIte, Jvm.evalCheckCast, Jvm.JvmHeap.checkCast,
      Jvm.JvmHeap.checkInstanceOf, Jvm.HeapObj.matchesType, hget, hsub, Bool.or_true]
    rfl
  rw [h160, hd164]
  rfl

/-- Reusable helper running `HashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend` from
pc 77 (`invokestatic access$computeGenerationWithStepImpl`) through `mutex.unlock` to return! -/
private theorem algSw_hashLife_step21_from77
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (hlGens : UInt64) (flatCurPow2 : UInt32) (flatMainArena : AlgSwVal)
    (tail : List (Jvm.HeapObj AlgSwExt)) (csAddr : Nat) (rep : AlgSwCellStateRep)
    (locs : Nat → AlgSwVal) (hloc2 : locs 2 = .ext (.mutex 1)) (hloc3 : locs 3 = .null)
    (hp : AlgSwHeap) (hboxD : hp.boxDepth = D)
    (hgetCs : (algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail).get? csAddr =
      some (.instance algSwClsHlCellState
        [("offset", .i64 (packCoord32 (algSwToHashLifeStepState D (algSwRepCells rep)).offsetX
            (algSwToHashLifeStepState D (algSwRepCells rep)).offsetY)),
         ("macroCell", .ext (.macroCell (algSwToHashLifeStepState D (algSwRepCells rep)).macroCell))]))
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh77 := algSwHeapWithTail pId dId tId hlGens flatCurPow2 flatMainArena tail
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 95
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 77
        (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77)
        { pc := 77,
          stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1],
          locals := locs, jvmHeap := jh77, heap := hp } =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) ∧
      (∃ tailF, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (hlGens + UInt64.ofNat n) flatCurPow2 flatMainArena tailF) := by
  intro jh77
  let stepSt := algSwToHashLifeStepState D (algSwRepCells rep)
  have hbounds : ∀ c ∈ algSwRepCells rep,
      -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
      -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) := by
    intro c hc
    rcases hbox c hc with ⟨h1, h2, h3, h4⟩
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨_, hwf, hdep, _, hctr, hgridInit⟩ :=
    algSwToHashLifeStepState_correct (by omega) hD28 (algSwRepCells rep) hbounds
  have hoffInit : unpackCoord (packCoord32 stepSt.offsetX stepSt.offsetY) = stepSt.toCellState.offset :=
    unpackCoord_packCoord32 stepSt.offsetX stepSt.offsetY
  obtain ⟨resAddr, resOff, tail', accEnd, hAcc, hjh', hgetRes, hoffRes, _, _, _⟩ :=
    algSw_hashLife_access_stepImpl_equiv pId dId tId n hlGens flatCurPow2 flatMainArena
      tail csAddr (packCoord32 stepSt.offsetX stepSt.offsetY)
      stepSt.toCellState hp hwf (by rw [show stepSt.toCellState.macroCell = stepSt.macroCell from rfl, hdep]; exact hdn)
      hctr hgetCs hoffInit
  have hDrop77 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77 =
      .invokestatic "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" ::
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 := rfl
  have hStepAcc :
      Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef csAddr, .heapRef 1],
          locals := locs, jvmHeap := jh77, heap := hp }
        "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "access$computeGenerationWithStepImpl"
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;" =
      .inl (some { pc := 78, stack := [.heapRef resAddr], locals := locs, jvmHeap := accEnd.jvmHeap, heap := accEnd.heap }) := by
    change algSwLayer2Hooks.stepInvokeStatic _ _ _ _ = _
    dsimp only [algSwLayer2Hooks]
    unfold algSwLayer2StepInvokeStatic
    change (match Jvm.runJvmRes algSwLayer1Hooks 15
        HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (algSwInitState [(0, .heapRef 1), (1, .heapRef csAddr),
          (2, .i32 (UInt32.ofNat n))] hp jh77) with
      | some (rv, eSt) =>
        Sum.inl (some ({ pc := 78, stack := [rv], locals := locs, jvmHeap := eSt.jvmHeap, heap := eSt.heap } : AlgSwState))
      | none => Sum.inr none) = _
    rw [hAcc]
  have hd78 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78 =
      .nop :: .astore 9 :: .aload 2 :: .aload 3 ::
      .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
      .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84 := rfl
  have hd90 : HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90 =
      .aload 9 :: .nop :: .areturn ::
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 93 := rfl
  have hAfter78 :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 94
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
        (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 78)
        { pc := 78, stack := [.heapRef resAddr], locals := locs,
          jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } =
      some (.returned (.heapRef resAddr),
        { pc := 92, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 9 (.heapRef resAddr),
          jvmHeap := accEnd.jvmHeap,
          heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } }) := by
    have hloc2' : Jvm.setLocal locs 9 (.heapRef resAddr) 2 = .ext (.mutex 1) := by simp [Jvm.setLocal, hloc2]
    have hloc3' : Jvm.setLocal locs 9 (.heapRef resAddr) 3 = .null := by simp [Jvm.setLocal, hloc3]
    have hloc9' : Jvm.setLocal locs 9 (.heapRef resAddr) 9 = .heapRef resAddr := by simp [Jvm.setLocal]
    rw [hd78]
    have h7882 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 4)
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 78
          (.nop :: .astore 9 :: .aload 2 :: .aload 3 ::
            .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 78, stack := [.heapRef resAddr], locals := locs,
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 82
          (.invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
            .goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 82, stack := [.null, .ext (.mutex 1)],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap } := by
      intro f
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
      simp only [Bool.false_eq_true, ↓reduceIte, hloc2', hloc3']
    rw [h7882 90]
    have hUnlock :
        Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
          { pc := 82, stack := [.null, .ext (.mutex 1)],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap, heap := accEnd.heap }
          "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" =
        .inl (some ({ pc := 83, stack := [], locals := Jvm.setLocal locs 9 (.heapRef resAddr), jvmHeap := accEnd.jvmHeap, heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface algSwLayer2Hooks
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 89
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 82 _ _ _ _ _ _ rfl hUnlock rfl]
    have h8390 :
        ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) (f + 1)
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 83
          (.goto 90 :: HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 84)
          { pc := 83, stack := [],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap,
            heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) f
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 90
          (HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 90)
          { pc := 90, stack := [],
            locals := Jvm.setLocal locs 9 (.heapRef resAddr),
            jvmHeap := accEnd.jvmHeap,
            heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } } := fun _ => by jvm_rfl
    rw [h8390 88, hd90]
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc9']
  have hReadOff := algSw_readField_of_get accEnd.jvmHeap resAddr _ _ "offset" hgetRes
  have hReadMc := algSw_readField_of_get accEnd.jvmHeap resAddr _ _ "macroCell" hgetRes
  have hoffNeMc : ("offset" == "macroCell") = false := rfl
  have hExtract :
      algSwExtractCells accEnd.jvmHeap (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState)) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hgetRes, hReadOff, hReadMc]
    simp only [beq_self_eq_true, ↓reduceIte, List.find?, hoffNeMc, Option.map_some, hoffRes]
    rfl
  have hGrid :
      gridOfCells (Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState)) =
        conwayIterate n (gridOfCells (algSwRepCells rep)) := by
    rw [algSw_hashLifeStepN_eq_conwayIterate n stepSt.toCellState hwf
      (by rw [show stepSt.toCellState.macroCell = stepSt.macroCell from rfl, hdep]; omega), hgridInit]
  refine ⟨resAddr,
    { pc := 92, stack := [.heapRef resAddr], locals := Jvm.setLocal locs 9 (.heapRef resAddr),
      jvmHeap := accEnd.jvmHeap, heap := { accEnd.heap with mutexUnlocks := accEnd.heap.mutexUnlocks + 1 } },
    Algorithm.hashLifeToGrid (Algorithm.hashLifeStepN n stepSt.toCellState), ?_,
    hExtract, hGrid, ⟨_, hgetRes⟩, ⟨tail', hjh'⟩⟩
  rw [hDrop77, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hStepAcc) (hpc := rfl)]
  exact hAfter78

private theorem algSw_stepLayer3_withContext_hl
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsHashLifeStep21 fs))
    (hrun : Jvm.runJvmResWithHandlers algSwLayer2Hooks
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
      HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (.returned rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have hne : (algSwClsHashLifeStep21 == algSwClsNaiveStep2) = false := rfl
  have h1 :
      ((match st.jvmHeap.get? lamAddr with
      | some (.instance lamCls _) =>
        if lamCls == algSwClsNaiveStep2 then
          match Jvm.runJvmRes algSwLayer2Hooks 40
              NaiveGameOfLifeAlgorithm_computeGenerationWithStep_2_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | none => Sum.inr none
        else if lamCls == algSwClsHashLifeStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsLeanHlStep21 then
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              (fun _ _ => none) 150
              LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else if lamCls == algSwClsFlatStep21 then
          let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
            | some (.i32 s) => s.toNat
            | _ => 0
          match Jvm.runJvmResWithHandlers algSwLayer2Hooks
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
              algSwFlatStep21ThrowHook (300 * stepN + 250)
              FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
              (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
          | some (.returned rv, endSt) =>
            Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap } : AlgSwState))
          | _ => Sum.inr none
        else Sum.inr none
      | _ => Sum.inr none) : Sum (Option AlgSwState) (Option AlgSwVal)) =
      Sum.inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
    rw [hget]
    simp only [hne, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hrun]
  exact h1

/-- End-to-end `HashLifeAlgorithm.computeGenerationWithStep` over a 3-object tail `[o5, o6, o7]`
(direct invocation from `ConfigurableGameOfLifeAlgorithm` at pc 84). -/
private theorem algSw_hashLife_computeGenerationWithStep_equiv_tail3
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hboxD : hp.boxDepth = D)
    (o5fs : List (String × AlgSwVal)) (o6 o7 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [.instance algSwClsCfgStep1 o5fs, o6, o7]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 1), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)]
          hp jh) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) := by
  intro jh
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hboxD; subst boxDepth
  let hp0 : AlgSwHeap := ⟨hpPrefs, D, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  let stH0 := algSwInitState
    [(0, .heapRef 1), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh
  -- Step 1: Run HashLife.computeGenerationWithStep for 104 steps (pc 0 → pc 351)!
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 104 250
    HashLifeAlgorithm_computeGenerationWithStep_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_prog stH0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length, q.2.2.2.jvmHeap.get? 10))
    (146, 351, HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11,
      some (.instance algSwClsHashLifeStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 1)]))
    (by
      dsimp only [stH0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, instrs351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hgetLam⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by
    rw [List.length_drop, hlen351]
  -- Extract the 6 tail objects of st351.jvmHeap (o5, o6, o7, $1 at 8, EventMeta at 9, $2$1 at 10)
  have htail6 : ∃ a b c d e f, st351.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨a, b, c, d, e, f, rfl⟩
  obtain ⟨a, b, c, d, e, f, htail6Eq⟩ := htail6
  rw [htail6Eq] at hjh351Eq
  have hfEq : f = .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)] := by
    rw [hjh351Eq] at hgetLam
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e, f]).get? 10 = some f := rfl
    rw [hg] at hgetLam
    exact Option.some.inj hgetLam
  subst hfEq
  -- Step 2: Run HashLife$2$1.invokeSuspend for 55 steps (pc 0 → pc 77)!
  let jhLam := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e,
    .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)]]
  let stS0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jhLam
  let stepSt := algSwToHashLifeStepState D (algSwRepCells rep)
  let csObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
    [("offset", .i64 (packCoord32 stepSt.offsetX stepSt.offsetY)),
     ("macroCell", .ext (.macroCell stepSt.macroCell))]
  have hStep77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.get? 11))
    (95, 77, HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 1],
      { hp0 with mutexLocks := hp0.mutexLocks + 1 },
      .ext (.mutex 1), .null,
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList,
      some csObj)
    (by
      dsimp only [stS0, jhLam, hp0, stepSt, csObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem77, pc77, instrs77, st77, hTo77, hProj77⟩ := hStep77
  simp only [Prod.mk.injEq] at hProj77
  obtain ⟨rfl, rfl, rfl, hpc77, hstk77, hhp77, hloc2, hloc3, hstat77, htake77, hgetCs77⟩ := hProj77
  have hjh77Eq := algSw_heap_eq_withTail_of_take5 st77.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat77 htake77
  rw [hjh77Eq] at hgetCs77
  obtain ⟨resAddr, suspEnd, outCells, hFrom77, hexOut, hgridOut, hResInst, _⟩ :=
    algSw_hashLife_step21_from77 pId dId tId D n hD5 hD28 hdn 0 flatCurPow2 .null
      (st77.jvmHeap.objects.toList.drop 5) 11
      rep st77.locals hloc2 hloc3 { hp0 with mutexLocks := hp0.mutexLocks + 1 } rfl hgetCs77 hbox
  have hSuspRun :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0 =
      some (.returned (.heapRef resAddr), suspEnd) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo77]
    have hst77Eq : st77 =
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 11, .heapRef 1],
          locals := st77.locals,
          jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null (st77.jvmHeap.objects.toList.drop 5),
          heap := { hp0 with mutexLocks := hp0.mutexLocks + 1 } } := by
      cases st77; simp only [Jvm.JvmState.mk.injEq] at hpc77 hstk77 hhp77 hjh77Eq ⊢
      exact ⟨hpc77, hstk77, trivial, hjh77Eq, hhp77⟩
    rw [hst77Eq]
    exact hFrom77
  -- Step 3: Step pc 351 (withContext) and pc 352..428 (close trace + return)!
  have hDrop351 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hW := algSw_stepLayer3_withContext_hl { st351 with pc := 351 }
    10 (.ext (.coroutineCtx dId)) (.heapRef 8) [] _ (.heapRef resAddr) suspEnd
    hstk351 hgetLam (by dsimp only; rw [hjh351Eq, hhp351]; exact hSuspRun)
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog 0
        HashLifeAlgorithm_computeGenerationWithStep_prog stH0 =
      some (.returned (.heapRef resAddr),
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap,
          heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hW) (hpc := rfl)]
    exact algSw_hashLife_pc352_return 145 (by omega) st351.locals hloc22 hloc10 resAddr
      suspEnd.jvmHeap suspEnd.heap
  exact ⟨resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hResInst⟩

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` → `HashLifeAlgorithm`**:
executes `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog` →
`ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog` →
`HashLifeAlgorithm_computeGenerationWithStep_prog` →
`HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog` →
`HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog` →
`HashLifeAlgorithm_computeGenerationWithStepImpl_prog` for ANY `step : Nat`! -/
theorem algSw_configurable_hashLife_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .hashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hboxD : hp.boxDepth = D)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hprefs hboxD
  subst hpPrefs boxDepth
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.hashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      boxDepth := D, flatResolveRes := flatResolveRes, flatFitsInInt := flatFitsInInt,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 1], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem84, pc84, instrs84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  obtain ⟨resAddr, endStHl, outCells, hHlExec, hexOut, hgridOut, _⟩ :=
    algSw_hashLife_computeGenerationWithStep_equiv_tail3 pId dId tId D n hD5 hD28 hdn
      flatCurPow2 rep hp0 rfl o5fs o6 o7 hbox
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 1
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStHl) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget1 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [.instance algSwClsCfgStep1 o5fs, o6, o7]).get? 1 =
        some (.instance algSwClsHashLife
          [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)), ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl
    have hne : (algSwClsHashLife == algSwClsNaive) = false := rfl
    rw [hget1]
    simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hHlExec
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 1
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStHl
    hstk84 hConcrete
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st84.locals 5 (.heapRef resAddr),
          jvmHeap := endStHl.jvmHeap, heap := endStHl.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 (.heapRef resAddr)
      endStHl.jvmHeap endStHl.heap outCells hexOut
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-- End-to-end `HashLifeAlgorithm.computeGenerationWithStep` over an 8-object tail (post-overflow
heap after `FlatLeanHashLifeAlgorithm` throws `FlatHashLifeArenaException` at addr 12). -/
private theorem algSw_hashLife_computeGenerationWithStep_equiv_tail8
    (pId dId tId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (hp : AlgSwHeap) (hboxD : hp.boxDepth = D)
    (o5fs : List (String × AlgSwVal)) (o6 o7 o8 o9 o10 o11 o12 : Jvm.HeapObj AlgSwExt)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    let jh := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7, o8, o9, o10, o11, o12]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef 1), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)]
          hp jh) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsHlCellState fs)) ∧
      (∃ tailF, endSt.jvmHeap =
        algSwHeapWithTail pId dId tId (UInt64.ofNat n) flatCurPow2 .null tailF) := by
  intro jh
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hboxD; subst boxDepth
  let hp0 : AlgSwHeap := ⟨hpPrefs, D, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  let stH0 := algSwInitState
    [(0, .heapRef 1), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 104 250
    HashLifeAlgorithm_computeGenerationWithStep_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_prog stH0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length, q.2.2.2.jvmHeap.get? 15))
    (146, 351, HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 13, .heapRef 15, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0),
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 16,
      some (.instance algSwClsHashLifeStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef 1)]))
    (by
      dsimp only [stH0, jh, hp0, algSwHeapWithTail, algSwBaseHeap, algSwAddrConfigurable,
        algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife, algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem351, pc351, instrs351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hgetLam⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 11 := by
    rw [List.length_drop, hlen351]
  have htail11 : ∃ t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10,
      st351.jvmHeap.objects.toList.drop 5 = [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ | ⟨t7, _ | ⟨t8, _ | ⟨t9, _ | ⟨t10, _ | ⟨t11, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, rfl⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, htail11Eq⟩ := htail11
  rw [htail11Eq] at hjh351Eq
  have ht10Eq : t10 = .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)] := by
    rw [hjh351Eq] at hgetLam
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10]).get? 15 = some t10 := rfl
    rw [hg] at hgetLam
    exact Option.some.inj hgetLam
  subst ht10Eq
  let tail11 : List (Jvm.HeapObj AlgSwExt) := [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9,
    .instance algSwClsHashLifeStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef 1)]]
  let jhLam := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null tail11
  let stS0 := algSwInitState [(0, .heapRef 15), (1, .ext .unitObj)] hp0 jhLam
  let stepSt := algSwToHashLifeStepState D (algSwRepCells rep)
  let csObj : Jvm.HeapObj AlgSwExt := .instance algSwClsHlCellState
    [("offset", .i64 (packCoord32 stepSt.offsetX stepSt.offsetY)),
     ("macroCell", .ext (.macroCell stepSt.macroCell))]
  have hStep77 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 55 150
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 2, q.2.2.2.locals 3,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.get? 16))
    (95, 77, HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 77, 77,
      [.i32 (UInt32.ofNat n), .heapRef 16, .heapRef 1],
      { hp0 with mutexLocks := hp0.mutexLocks + 1 },
      .ext (.mutex 1), .null,
      algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList,
      some csObj)
    (by
      dsimp only [stS0, jhLam, tail11, hp0, stepSt, csObj, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem77, pc77, instrs77, st77, hTo77, hProj77⟩ := hStep77
  simp only [Prod.mk.injEq] at hProj77
  obtain ⟨rfl, rfl, rfl, hpc77, hstk77, hhp77, hloc2, hloc3, hstat77, htake77, hgetCs77⟩ := hProj77
  have hjh77Eq := algSw_heap_eq_withTail_of_take5 st77.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat77 htake77
  rw [hjh77Eq] at hgetCs77
  obtain ⟨resAddr, suspEnd, outCells, hFrom77, hexOut, hgridOut, hResInst, hTailF⟩ :=
    algSw_hashLife_step21_from77 pId dId tId D n hD5 hD28 hdn 0 flatCurPow2 .null
      (st77.jvmHeap.objects.toList.drop 5) 16
      rep st77.locals hloc2 hloc3 { hp0 with mutexLocks := hp0.mutexLocks + 1 } rfl hgetCs77 hbox
  have hSuspRun :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 150
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog stS0 =
      some (.returned (.heapRef resAddr), suspEnd) := by
    apply Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl
    rw [hTo77]
    have hst77Eq : st77 =
        { pc := 77, stack := [.i32 (UInt32.ofNat n), .heapRef 16, .heapRef 1],
          locals := st77.locals,
          jvmHeap := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null (st77.jvmHeap.objects.toList.drop 5),
          heap := { hp0 with mutexLocks := hp0.mutexLocks + 1 } } := by
      cases st77; simp only [Jvm.JvmState.mk.injEq] at hpc77 hstk77 hhp77 hjh77Eq ⊢
      exact ⟨hpc77, hstk77, trivial, hjh77Eq, hhp77⟩
    rw [hst77Eq]
    exact hFrom77
  have hDrop351 : HashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      HashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hW := algSw_stepLayer3_withContext_hl { st351 with pc := 351 }
    15 (.ext (.coroutineCtx dId)) (.heapRef 13) [] _ (.heapRef resAddr) suspEnd
    hstk351 hgetLam (by dsimp only; rw [hjh351Eq, hhp351]; exact hSuspRun)
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        HashLifeAlgorithm_computeGenerationWithStep_handlers (fun _ _ => none) 250
        HashLifeAlgorithm_computeGenerationWithStep_prog 0
        HashLifeAlgorithm_computeGenerationWithStep_prog stH0 =
      some (.returned (.heapRef resAddr),
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal st351.locals 12 (.heapRef resAddr),
          jvmHeap := suspEnd.jvmHeap,
          heap := { suspEnd.heap with closedTraceCount := suspEnd.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hW) (hpc := rfl)]
    exact algSw_hashLife_pc352_return 145 (by omega) st351.locals hloc22 hloc10 resAddr
      suspEnd.jvmHeap suspEnd.heap
  exact ⟨resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut, hResInst,
    by simpa using hTailF⟩

/-- **Full Real-Lifted-Bytecode Proof for `ConfigurableGameOfLifeAlgorithm` Arena-Overflow Fallback**:
when `FlatLeanHashLifeAlgorithm` is selected at maximum capacity (`flatCurPow2 = 18`) and arena
resolution fails (`flatResolveRes = none`), real lifted `FlatLeanHashLifeAlgorithm` throws
`FlatHashLifeArenaException` (via `.athrow`), resets `mainArena = null` and `currentCapacityPow2 = 14`,
unlocks `mutex`, closes the trace; then `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers`
catches `FlatHashLifeArenaException` at pc 108, verifies `algorithm == flatLeanHashLifeAlgorithm`,
falls back to real lifted `HashLifeAlgorithm.computeGenerationWithStep`, and STILL returns the exact
mathematical `conwayIterate n` grid! -/
theorem algSw_configurable_flatLean_overflow_fallback_equiv
    (pId dId tId contId D n : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .flatLeanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hboxD : hp.boxDepth = D)
    (hnone : hp.flatResolveRes = none)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId 18)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) := by
  rcases hp with ⟨hpPrefs, boxDepth, flatResolveRes, flatFitsInInt, ml, mu, ct, pc⟩
  dsimp only at hprefs hboxD hnone
  subst hpPrefs boxDepth flatResolveRes
  rcases prefs with ⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩
  dsimp only at hpref
  subst algCh
  let hp0 : AlgSwHeap :=
    { prefs := ⟨.flatLeanHashLife, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
      boxDepth := D, flatResolveRes := none, flatFitsInInt := flatFitsInInt,
      mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct, prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId 18)
  -- Step 1: Run Configurable from pc 0 → pc 84 (throw) → catch handler pc 108 → pc 136 (HashLife fallback)
  -- in ONE C++ kernel pass of 57 + 1 + 28 = 86 steps!
  have hStep136 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
    algSwTopThrowHook 86 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5,
      q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (134, 136, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 136, 136,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 1],
      { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1, closedTraceCount := ct + 1 },
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 14 .null []).objects.toList, 13,
      some algSwClsCfgStep1)
    (by
      dsimp only [stC0, hp0, algSwMkSystemHeap, algSwHeapWithTail, algSwBaseHeap,
        algSwAddrConfigurable, algSwAddrNaive, algSwAddrHashLife, algSwAddrLeanHashLife,
        algSwAddrFlatLeanHashLife]
      jvm_rfl)
  obtain ⟨rem136, pc136, instrs136, st136, hTo136, hProj136⟩ := hStep136
  simp only [Prod.mk.injEq] at hProj136
  obtain ⟨rfl, rfl, rfl, hpc136, hstk136, hhp136, hloc9, hstat136, htake136, hlen136, hcls5⟩ := hProj136
  have hjh136Eq := algSw_heap_eq_withTail_of_take5 st136.jvmHeap pId dId tId 0 14 .null
    hstat136 htake136
  have hdropLen : (st136.jvmHeap.objects.toList.drop 5).length = 8 := by
    rw [List.length_drop, hlen136]
  have htail8 : ∃ o5 o6 o7 o8 o9 o10 o11 o12,
      st136.jvmHeap.objects.toList.drop 5 = [o5, o6, o7, o8, o9, o10, o11, o12] := by
    generalize st136.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | ⟨o8, _ | ⟨o9, _ | ⟨o10, _ | ⟨o11, _ | ⟨o12, _ | ⟨o13, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨o5, o6, o7, o8, o9, o10, o11, o12, rfl⟩
  obtain ⟨o5, o6, o7, o8, o9, o10, o11, o12, htail8Eq⟩ := htail8
  rw [htail8Eq] at hjh136Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh136Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 14 .null [o5, o6, o7, o8, o9, o10, o11, o12]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  -- Step 2: Run HashLife fallback at pc 136!
  let hpPost : AlgSwHeap := { hp0 with mutexLocks := ml + 1, mutexUnlocks := mu + 1, closedTraceCount := ct + 1 }
  obtain ⟨resAddr, endStHl, outCells, hHlExec, hexOut, hgridOut, ⟨fsRes, hgetRes⟩, ⟨tailF, hjhF⟩⟩ :=
    algSw_hashLife_computeGenerationWithStep_equiv_tail8 pId dId tId D n hD5 hD28 hdn
      14 rep hpPost rfl o5fs o6 o7 o8 o9 o10 o11 o12 hbox
  have hConcrete :
      algSwRunConcreteAlg { st136 with pc := 136 } 1
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStHl) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh136Eq, hhp136]
    have hget1 : (algSwHeapWithTail pId dId tId 0 14 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7, o8, o9, o10, o11, o12]).get? 1 =
        some (.instance algSwClsHashLife
          [("computedGenerations", .i64 0), ("dispatchers", .ext (.dispatchers dId)),
           ("tracer", .ext (.tracer tId)), ("mutex", .ext (.mutex 1)),
           ("generationsToCacheInMacroCellMaps", .i32 256),
           ("generationsToCacheInLeafNodeMap", .i32 1024),
           ("canonicalCellNodeMap", .ext (.cache "canonicalCellNodeMap")),
           ("canonicalLevel4NodeMap", .ext (.cache "canonicalLevel4NodeMap")),
           ("cellNodeMap", .ext (.cache "cellNodeMap")),
           ("level4NodeMap", .ext (.cache "level4NodeMap")),
           ("leafNodeMap", .ext (.cache "leafNodeMap"))]) := rfl
    have hne : (algSwClsHashLife == algSwClsNaive) = false := rfl
    rw [hget1]
    simp only [hne, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hHlExec
  obtain ⟨hStepVirt, hNoThrow⟩ := algSw_stepTop_invokevirtual_hl_ret { st136 with pc := 136 } 1
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStHl
    hstk136 hConcrete
  have hDrop136 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 136 =
      .invokevirtual "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 137 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st136.locals 5 (.heapRef resAddr),
          jvmHeap := endStHl.jvmHeap, heap := endStHl.heap }) := by
    rw [hTo136, hDrop136, algSw_fastH_invokevirtual (hnoThrow := hNoThrow) (hstep := hStepVirt) (hpc := rfl)]
    exact algSw_cfg_pc137_return 133 (by omega) st136.locals hloc9 resAddr
      endStHl.jvmHeap endStHl.heap algSwClsHlCellState fsRes hgetRes rfl
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut,
    by dsimp only; rw [hjhF]; rfl, by dsimp only; rw [hjhF]; rfl⟩

/-! #### 5.5 `FlatLeanHashLifeAlgorithm` Normal Execution Over Real Lifted Bytecode -/

private theorem algSw_u8_toUInt32_and_255 (b : UInt8) : b.toUInt32 &&& 255 = b.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  have hlt : b.toUInt32.toNat < 256 := by
    rw [UInt8.toNat_toUInt32]; exact b.toNat_lt
  change b.toUInt32.toNat &&& 255 = b.toUInt32.toNat
  have h255 : (255 : Nat) = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]

private theorem algSw_u32_and_63_of_lt {x : UInt32} (hx : x.toNat < 64) : x &&& 63 = x := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and]
  change x.toNat &&& 63 = x.toNat
  have h63 : (63 : Nat) = 2 ^ 6 - 1 := rfl
  rw [h63, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

private theorem algSw_i32_signExtend_eq_toInt64 (x : Int32) :
    UInt64.ofBitVec (x.toUInt32.toBitVec.signExtend 64) = x.toInt64.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  rfl

private theorem algSw_lcmp_ge_neg2p31 (nx : Int64) (h : (-2147483648 : Int64) ≤ nx) :
    ((if nx.toUInt64 == 18446744071562067968 then (0 : UInt32)
      else if nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295
      else 1).toBitVec.slt 0#32) = false := by
  have hnslt : nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec = false := by
    rw [BitVec.slt_eq_decide]
    apply decide_eq_false
    intro hlt
    have hle : (-2147483648 : Int64).toInt ≤ nx.toInt := Int64.le_iff_toInt_le.mp h
    have h1 : nx.toUInt64.toBitVec.toInt = nx.toInt := rfl
    have h2 : (18446744071562067968 : UInt64).toBitVec.toInt = (-2147483648 : Int64).toInt := by decide
    omega
  rw [hnslt]
  split <;> decide

private theorem algSw_lcmp_le_2p31m1 (nx : Int64) (h : nx ≤ (2147483647 : Int64)) :
    ((if (2147483647 : UInt64) == nx.toUInt64 then (0 : UInt32)
      else if (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec then 4294967295
      else 1).toBitVec.slt 0#32) = false := by
  have hnslt : (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec = false := by
    rw [BitVec.slt_eq_decide]
    apply decide_eq_false
    intro hlt
    have hle : nx.toInt ≤ (2147483647 : Int64).toInt := Int64.le_iff_toInt_le.mp h
    have h1 : nx.toUInt64.toBitVec.toInt = nx.toInt := rfl
    have h2 : (2147483647 : UInt64).toBitVec.toInt = (2147483647 : Int64).toInt := by decide
    omega
  rw [hnslt]
  split <;> decide

private theorem algSw_cmpUnsigned_gt_sle0 {a b : UInt32} (h : b < a) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32) = false := by
  have h1 : (a == b) = false := beq_false_of_ne (fun heq => by subst heq; exact Nat.lt_irrefl _ (UInt32.lt_iff_toNat_lt.mp h))
  have h2 : ¬ (a < b) := fun hlt => Nat.lt_asymm (UInt32.lt_iff_toNat_lt.mp h) (UInt32.lt_iff_toNat_lt.mp hlt)
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  decide

private theorem algSw_cmpUnsigned_le_sle0 {a b : UInt32} (h : a ≤ b) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32) = true := by
  by_cases heq : a = b
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; decide
  · have h1 : (a == b) = false := beq_false_of_ne heq
    have hlt : a < b := UInt32.lt_iff_toNat_lt.mpr
      (Nat.lt_of_le_of_ne (UInt32.le_iff_toNat_le.mp h) (fun hn => heq (UInt32.toNat_inj.mp hn)))
    simp only [h1, hlt, Bool.false_eq_true, ↓reduceIte]; decide

private theorem algSw_cmpUnsigned_ge_slt0 {a b : UInt32} (h : b ≤ a) :
    ((if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.slt 0#32) = false := by
  have h2 : ¬ (a < b) := fun hlt =>
    Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp h) (UInt32.lt_iff_toNat_lt.mp hlt)
  by_cases heq : a = b
  · subst heq; simp only [beq_self_eq_true, ↓reduceIte]; decide
  · have h1 : (a == b) = false := beq_false_of_ne heq
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]; decide

private theorem algSw_u32_sle_of_le {a b : Nat} (ha : a < 2147483648) (hb : b < 2147483648) :
    ((UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec) = decide (b ≤ a) := by
  rw [BitVec.sle_eq_decide]
  have ha' : (UInt32.ofNat a).toBitVec.toInt = (a : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : (UInt32.ofNat a).toBitVec.toNat = a := UInt32.toNat_ofNat_of_lt' (by change a < 4294967296; omega)
    rw [htn]; simp [show 2 * a < 2 ^ 32 by omega]
  have hb' : (UInt32.ofNat b).toBitVec.toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have htn : (UInt32.ofNat b).toBitVec.toNat = b := UInt32.toNat_ofNat_of_lt' (by change b < 4294967296; omega)
    rw [htn]; simp [show 2 * b < 2 ^ 32 by omega]
  rw [ha', hb']; simp

private theorem algSw_fastH_checkcast {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (cls : String)
    (addr : Nat) (objCls : String) (fs : List (String × Jvm.JvmVal Ext)) (s : List (Jvm.JvmVal Ext))
    (hnoThrow : throwHook { st with pc := pc } (.checkcast cls) = none)
    (hstk : st.stack = .heapRef addr :: s)
    (hget : st.jvmHeap.get? addr = some (.instance objCls fs))
    (hmatch : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.checkcast cls :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1 } := by
  have hci : st.jvmHeap.checkInstanceOf cls addr hooks.isSubtypeOf = true := by
    unfold Jvm.JvmHeap.checkInstanceOf
    rw [hget]
    exact hmatch
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstk]
  dsimp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast]
  simp only [hci, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_getstatic {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap)
    (cls field desc : String) (v : Jvm.JvmVal Ext)
    (hnoThrow : throwHook { st with pc := pc } (.getstatic cls field desc) = none)
    (hget : st.jvmHeap.getStatic? cls field = some v) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.getstatic cls field desc :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1, stack := v :: st.stack } := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hget]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_invokespecial {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (rest : List Jvm.JvmInstr) (st st' : Jvm.JvmState Ext Heap)
    (cls method desc : String)
    (hnoThrow : throwHook { st with pc := pc } (.invokespecial cls method desc) = none)
    (hstep : Jvm.stepInvokeSpecialGeneric hooks { st with pc := pc } cls method desc = .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc
      (.invokespecial cls method desc :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest st' := by
  dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hnoThrow]
  dsimp only [Jvm.stepInstr]
  rw [hstep]
  simp only [hpc, Bool.false_eq_true, ↓reduceIte]

private theorem algSw_fastH_branch_taken {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc target : Nat) (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap) (s' : List (Jvm.JvmVal Ext))
    (hbr : Jvm.isBranchInstr instr = true)
    (hdisp : ∀ {α : Type} (onTaken : Nat → List (Jvm.JvmVal Ext) → Option α)
      (onFall : List (Jvm.JvmVal Ext) → Option α),
      Jvm.dispatchBranch hooks pc instr st.stack onTaken onFall = onTaken target s') :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc (instr :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog target (prog.drop target)
      { st with pc := target, stack := s' } := by
  cases st
  cases instr <;> simp only [Jvm.isBranchInstr] at hbr
  all_goals first
    | exact absurd hbr (by decide)
    | (simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, ↓reduceIte]; exact hdisp _ _)

private theorem algSw_fastH_branch_fall {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (handlers : List Jvm.JvmExceptionHandler)
    (throwHook : Jvm.JvmThrowHook Ext Heap) (fuel : Nat) (prog : List Jvm.JvmInstr)
    (pc : Nat) (instr : Jvm.JvmInstr) (rest : List Jvm.JvmInstr)
    (st : Jvm.JvmState Ext Heap) (s' : List (Jvm.JvmVal Ext))
    (hbr : Jvm.isBranchInstr instr = true)
    (hdisp : ∀ {α : Type} (onTaken : Nat → List (Jvm.JvmVal Ext) → Option α)
      (onFall : List (Jvm.JvmVal Ext) → Option α),
      Jvm.dispatchBranch hooks pc instr st.stack onTaken onFall = onFall s') :
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook (fuel + 1) prog pc (instr :: rest) st =
    Jvm.runJvmResWithHandlersFast hooks handlers throwHook fuel prog (pc + 1) rest
      { st with pc := pc + 1, stack := s' } := by
  cases st
  cases instr <;> simp only [Jvm.isBranchInstr] at hbr
  all_goals first
    | exact absurd hbr (by decide)
    | (simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, ↓reduceIte]; exact hdisp _ _)

private theorem algSw_l2_isNearCapacity (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.isNearCapacity then 1 else 0) :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 (if ar.isNearCapacity then 1 else 0) :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_getOverflow (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 a.overflow.toUInt32 :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 ar.overflow.toUInt32 :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_getCellCount (st : AlgSwState) (arenaAddr : Nat)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 a.cellCount :: rest }) := by
  change algSwLayer2Hooks.stepInvokeVirtual st _ _ _ = _
  dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
  unfold algSwBaseStepInvokeVirtual
  rw [hstk]
  change (match st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some ({ st with pc := st.pc + 1, stack := .i32 ar.cellCount :: rest } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_i64_toUInt64_toUInt32 (x : Int64) :
    x.toUInt64.toUInt32 = x.toInt32.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  rw [UInt64.toBitVec_toUInt32, Int32.toBitVec_toUInt32, Int64.toBitVec_toInt32, Int64.toBitVec_toUInt64]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp [hi, show i < 64 by omega]

private theorem algSw_allocFast_get_lt {Ext : Type} (jh : Jvm.JvmHeap Ext)
    (obj : Jvm.HeapObj Ext) (addr : Nat) (hlt : addr < jh.objects.size) :
    (jh.allocFast obj).2.get? addr = jh.get? addr := by
  rcases jh with ⟨⟨objs⟩, stat⟩
  unfold Jvm.JvmHeap.allocFast Jvm.JvmHeap.get?
  dsimp only
  simp [List.getElem?_append_left hlt]

private theorem algSw_l2_uByteArrayGet (st : AlgSwState) (arenaAddr : Nat) (idx : UInt32)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 idx :: .ext (.flatCellLevelArr arenaAddr) :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (a.cellLevel[idx.toNat]!).toUInt32 :: rest }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 (ar.cellLevel[idx.toNat]!).toUInt32 :: rest,
          locals := locs,
          jvmHeap := jh,
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_needToExpandCell (st : AlgSwState) (arenaAddr : Nat) (rootId : UInt32)
    (a : Algorithm.FlatHashLifeArena) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 rootId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a))) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" =
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if a.needToExpandCell rootId then 1 else 0) :: rest }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 (if ar.needToExpandCell rootId then 1 else 0) :: rest,
          locals := locs,
          jvmHeap := jh,
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]

private theorem algSw_l2_expandCentered (st : AlgSwState) (arenaAddr : Nat) (rootId : UInt32)
    (a a' : Algorithm.FlatHashLifeArena) (newId : UInt32) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 rootId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)))
    (hexp : a.expandCentered rootId = (newId, a')) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" =
      .inl (some
        { st with
          pc := st.pc + 1,
          stack := .i32 newId :: rest,
          jvmHeap := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a')) }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      let p := ar.expandCentered rootId
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 p.1 :: rest,
          locals := locs,
          jvmHeap := jh.writeField arenaAddr "__arena" (.ext (.flatArena p.2)),
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]; dsimp only; rw [hexp]

private theorem algSw_l2_stepCellSerial (st : AlgSwState) (arenaAddr : Nat) (prepId : UInt32)
    (a a' : Algorithm.FlatHashLifeArena) (nextId : UInt32) (rest : List AlgSwVal)
    (hstk : st.stack = .i32 prepId :: .heapRef arenaAddr :: rest)
    (hread : st.jvmHeap.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)))
    (hser : a.stepCellSerial prepId = (nextId, a')) :
    Jvm.stepInvokeStaticGeneric algSwLayer2Hooks st
      "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
      "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
      "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" =
      .inl (some
        { st with
          pc := st.pc + 1,
          stack := .i32 nextId :: rest,
          jvmHeap := st.jvmHeap.writeField arenaAddr "__arena" (.ext (.flatArena a')) }) := by
  rcases st with ⟨pc, stk, locs, jh, hp⟩
  dsimp only at hstk hread ⊢
  subst stk
  change (match jh.readField? (.heapRef arenaAddr) "__arena" with
    | some (.ext (.flatArena ar)) =>
      let p := ar.stepCellSerial prepId
      Sum.inl (some (
        { pc := pc + 1,
          stack := .i32 p.1 :: rest,
          locals := locs,
          jvmHeap := jh.writeField arenaAddr "__arena" (.ext (.flatArena p.2)),
          heap := hp } : AlgSwState))
    | _ => Sum.inr none) = _
  rw [hread]; dsimp only; rw [hser]

private theorem algSw_stepLayer3_withContext_flat
    (st : AlgSwState) (lamAddr : Nat) (ctx cont : AlgSwVal) (rest : List AlgSwVal)
    (fs : List (String × AlgSwVal)) (stepU : UInt32) (rv : AlgSwVal) (endSt : AlgSwState)
    (hstk : st.stack = cont :: .heapRef lamAddr :: ctx :: rest)
    (hget : st.jvmHeap.get? lamAddr = some (.instance algSwClsFlatStep21 fs))
    (hstepF : st.jvmHeap.readField? (.heapRef lamAddr) "$step" = some (.i32 stepU))
    (hrun : Jvm.runJvmResWithHandlers algSwLayer2Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
      algSwFlatStep21ThrowHook (300 * stepU.toNat + 250)
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
      (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) =
      some (.returned rv, endSt)) :
    Jvm.stepInvokeStaticGeneric algSwLayer3Hooks st
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap }) := by
  change algSwLayer3Hooks.stepInvokeStatic st
    "kotlinx/coroutines/BuildersKt" "withContext"
    "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = _
  dsimp only [algSwLayer3Hooks]
  unfold algSwLayer3StepInvokeStatic
  rw [hstk]
  have hneN : (algSwClsFlatStep21 == algSwClsNaiveStep2) = false := rfl
  have hneH : (algSwClsFlatStep21 == algSwClsHashLifeStep21) = false := rfl
  have hneL : (algSwClsFlatStep21 == algSwClsLeanHlStep21) = false := rfl
  change (match st.jvmHeap.get? lamAddr with
    | some (.instance lamCls _) =>
      if lamCls == algSwClsNaiveStep2 then _
      else if lamCls == algSwClsHashLifeStep21 then _
      else if lamCls == algSwClsLeanHlStep21 then _
      else if lamCls == algSwClsFlatStep21 then
        let stepN : Nat := match st.jvmHeap.readField? (.heapRef lamAddr) "$step" with
          | some (.i32 s) => s.toNat
          | _ => 0
        match Jvm.runJvmResWithHandlers algSwLayer2Hooks
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
            algSwFlatStep21ThrowHook (300 * stepN + 250)
            FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
            (algSwInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] st.heap st.jvmHeap) with
        | some (.returned rv, eSt) =>
          Sum.inl (some ({ st with pc := st.pc + 1, stack := rv :: rest, heap := eSt.heap, jvmHeap := eSt.jvmHeap } : AlgSwState))
        | _ => Sum.inr none
      else Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]
  dsimp only
  simp only [hneN, hneH, hneL, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hstepF]
  rw [hrun]

private theorem algSw_writeField_arena (jh : Jvm.JvmHeap AlgSwExt) (arenaAddr : Nat)
    (a a' : Algorithm.FlatHashLifeArena) (capPow2 : UInt32)
    (hget : jh.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)])) :
    (jh.writeField arenaAddr "__arena" (.ext (.flatArena a'))).get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a')), ("capacityPow2", .i32 capPow2)]) ∧
    (jh.writeField arenaAddr "__arena" (.ext (.flatArena a'))).statics = jh.statics := by
  have hlt : arenaAddr < jh.objects.size := by
    rcases Nat.lt_or_ge arenaAddr jh.objects.size with hlt | hge
    · exact hlt
    · have hnone : jh.get? arenaAddr = none := by
        unfold Jvm.JvmHeap.get?
        simp [Array.getElem?_eq_none hge]
      rw [hnone] at hget; cases hget
  have hlist : jh.objects.toList[arenaAddr]? =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]) := by
    simpa [Jvm.JvmHeap.get?] using hget
  have hwf : jh.writeField arenaAddr "__arena" (.ext (.flatArena a')) =
      jh.setFast arenaAddr
        (.instance algSwClsArena [("__arena", .ext (.flatArena a')), ("capacityPow2", .i32 capPow2)]) := by
    unfold Jvm.JvmHeap.writeField
    rw [hlist]
    rfl
  rw [hwf]
  refine ⟨?_, ?_⟩
  · unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast
    simp [hlt]
  · unfold Jvm.JvmHeap.setFast
    simp

set_option maxHeartbeats 800000 in
/-- One iteration (pc 99 → pc 489 → pc 99) of `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`
executes the exact real lifted inlined `stepOneGenerationInto` bytecode and updates `(l67, l11, arena)` to
`a.stepOneGeneration ox oy rootId`. -/
private theorem algSw_flat_step21_one_iter
    (lamAddr arenaAddr n i : Nat) (capPow2 : UInt32)
    (ox oy : Int32) (rootId : UInt32) (a : Algorithm.FlatHashLifeArena)
    (locs : Nat → AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap)
    (hn : n ≤ 29) (hin : i < n)
    (hwf : Algorithm.ArenaWF a) (hid : rootId < a.cellCount)
    (hdepth : (Algorithm.flatState a ox oy rootId).macroCell.depth + (n - i) ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30)
    (hnear : a.isNearCapacity = false)
    (hovN : (a.stepOneGenerationN (n - i) ox oy rootId).2.overflow = 0)
    (hstat : jh.statics = algSwBaseHeap.statics)
    (hgetArena : jh.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]))
    (hl0 : locs 0 = .heapRef lamAddr) (hl2 : locs 2 = .ext (.mutex 3))
    (hl3 : locs 3 = .null) (hl6 : locs 6 = .i32 (UInt32.ofNat n))
    (hl11 : locs 11 = .i32 rootId) (hl12 : locs 12 = .heapRef arenaAddr)
    (hl13 : locs 13 = .i32 (UInt32.ofNat i)) (hl67 : locs 67 = .i64 (packCoord32 ox oy)) :
    let ((ox1, oy1, root1), a1) := a.stepOneGeneration ox oy rootId
    ∃ used locs1 jh1,
      used ≤ 280 ∧
      (∀ remFuel : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (remFuel + used)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook remFuel
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs1, jvmHeap := jh1, heap := hp }) ∧
      jh1.statics = algSwBaseHeap.statics ∧
      jh1.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena a1)), ("capacityPow2", .i32 capPow2)]) ∧
      locs1 0 = .heapRef lamAddr ∧ locs1 2 = .ext (.mutex 3) ∧
      locs1 3 = .null ∧ locs1 6 = .i32 (UInt32.ofNat n) ∧
      locs1 11 = .i32 root1 ∧ locs1 12 = .heapRef arenaAddr ∧
      locs1 13 = .i32 (UInt32.ofNat (i + 1)) ∧ locs1 67 = .i64 (packCoord32 ox1 oy1) ∧
      root1 ≠ Algorithm.UNCOMPUTED ∧ root1 < a1.cellCount ∧ Algorithm.ArenaWF a1 ∧
      a.stepOneGenerationN (n - i) ox oy rootId = a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 ∧
      (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + (n - (i + 1)) ≤ 29 ∧
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
       (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30) ∧
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
       (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30) := by
  -- Extract stepOneGeneration success facts directly from stepOneGenerationN_live + stepOneGeneration_spec
  have hliveN := (Algorithm.stepOneGenerationN_live (n - i) hwf ox oy rootId hid).2 hdepth hcx hcy hovN
  have hniSucc : n - i = (n - (i + 1)) + 1 := by omega
  rcases hStepEq : a.stepOneGeneration ox oy rootId with ⟨⟨ox1, oy1, root1⟩, a1⟩
  have hStepNUnfold : a.stepOneGenerationN (n - i) ox oy rootId =
      if root1 == Algorithm.UNCOMPUTED then ((ox1, oy1, Algorithm.UNCOMPUTED), a1)
      else a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 := by
    rw [hniSucc]
    conv => lhs; unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [hStepEq]
  have hroot1Ne : root1 ≠ Algorithm.UNCOMPUTED := by
    intro hu
    rw [hStepNUnfold] at hliveN
    simp only [hu, beq_self_eq_true, ↓reduceIte] at hliveN
    exact hliveN rfl
  have hStepNNext : a.stepOneGenerationN (n - i) ox oy rootId =
      a1.stepOneGenerationN (n - (i + 1)) ox1 oy1 root1 := by
    rw [hStepNUnfold]
    have hbf : (root1 == Algorithm.UNCOMPUTED) = false := beq_false_of_ne hroot1Ne
    simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  have hSpec := Algorithm.stepOneGeneration_spec hwf ox oy rootId
  rw [hStepEq] at hSpec
  obtain ⟨hlook, hsucc, _⟩ := hSpec
  obtain ⟨hov1, _, hroot1Lt, hflat1Eq, _⟩ := hsucc hroot1Ne
  have hwfs := Algorithm.flatState_isWellFormed hwf hid ox oy
  obtain ⟨hctr1, _, hd1⟩ := Algorithm.flatNextGeneration_center (Algorithm.flatState a ox oy rootId) hwfs (by omega)
  have hdepth1 : (Algorithm.flatState a1 ox1 oy1 root1).macroCell.depth + (n - (i + 1)) ≤ 29 := by
    dsimp only at hflat1Eq; rw [hflat1Eq]; omega
  have hcx1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).1 ≤ 2 ^ 30 := by
    dsimp only at hflat1Eq; rw [hflat1Eq, hctr1]; exact hcx
  have hcy1 : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ∧
      (Algorithm.windowCenter (Algorithm.flatState a1 ox1 oy1 root1)).2 ≤ 2 ^ 30 := by
    dsimp only at hflat1Eq; rw [hflat1Eq, hctr1]; exact hcy
  -- Unpack stepOneGeneration internals from hStepEq + hroot1Ne
  have hStepUnf := hStepEq
  unfold Algorithm.FlatHashLifeArena.stepOneGeneration at hStepUnf
  have hNotGe : ¬ (rootId ≥ a.cellCount) := fun h =>
    Nat.not_lt_of_ge (UInt32.le_iff_toNat_le.mp h) (UInt32.lt_iff_toNat_lt.mp hid)
  simp only [hNotGe, ↓reduceIte] at hStepUnf
  let lvl : UInt32 := a.cellLevel[rootId.toNat]!.toUInt32
  let expand : Bool := lvl ≤ 5 || a.needToExpandCell rootId
  let kLvl : UInt32 := if expand then lvl + 2 else lvl
  have hkLe30 : ¬ (kLvl > 30) := by
    intro hgt
    change (if kLvl > 30 then _ else _) = _ at hStepUnf
    rw [ite_eq_left hgt] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  change (if kLvl > 30 then _ else _) = _ at hStepUnf
  rw [ite_eq_right hkLe30] at hStepUnf
  let delta : Int64 := (if expand then -(3 * Algorithm.pow2Int64 (lvl - 1)) else 0) + Algorithm.pow2Int64 (kLvl - 2)
  let nx : Int64 := ox.toInt64 + delta
  let ny : Int64 := oy.toInt64 + delta
  have hInRange : ¬ (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true := by
    intro hbad
    change (if (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true then _ else _) = _ at hStepUnf
    rw [ite_eq_left hbad] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  change (if (nx < -2147483648 || nx > 2147483647 || ny < -2147483648 || ny > 2147483647) = true then _ else _) = _ at hStepUnf
  rw [ite_eq_right hInRange] at hStepUnf
  have hnxGe : (-2147483648 : Int64) ≤ nx := by
    apply Classical.byContradiction; intro hlt
    rw [Int64.le_iff_toInt_le] at hlt
    have hlt' : nx < -2147483648 := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hlt'])
  have hnxLe : nx ≤ (2147483647 : Int64) := by
    apply Classical.byContradiction; intro hgt
    rw [Int64.le_iff_toInt_le] at hgt
    have hgt' : (2147483647 : Int64) < nx := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hgt'])
  have hnyGe : (-2147483648 : Int64) ≤ ny := by
    apply Classical.byContradiction; intro hlt
    rw [Int64.le_iff_toInt_le] at hlt
    have hlt' : ny < -2147483648 := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hlt'])
  have hnyLe : ny ≤ (2147483647 : Int64) := by
    apply Classical.byContradiction; intro hgt
    rw [Int64.le_iff_toInt_le] at hgt
    have hgt' : (2147483647 : Int64) < ny := Int64.lt_iff_toInt_lt.mpr (by omega)
    exact hInRange (by simp [hgt'])
  generalize hPrepEq : (if expand then a.expandCentered rootId else (rootId, a)) = prepPair at hStepUnf
  rcases prepPair with ⟨prepId, aPrep⟩
  dsimp only at hStepUnf
  have haPrepOv : aPrep.overflow = 0 := by
    apply Classical.byContradiction; intro hnz
    have hne : (aPrep.overflow != 0) = true := by simp [bne, beq_false_of_ne hnz]
    rw [ite_eq_left hne] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  have haPrepOvF : (aPrep.overflow != 0) = false := by simp [haPrepOv]
  rw [ite_eq_right (by simp [haPrepOvF])] at hStepUnf
  generalize hSerialEq : aPrep.stepCellSerial prepId = serPair at hStepUnf
  rcases serPair with ⟨serId, aSer⟩
  dsimp only at hStepUnf
  have haSerOv : aSer.overflow = 0 := by
    apply Classical.byContradiction; intro hnz
    have hne : (aSer.overflow != 0) = true := by simp [bne, beq_false_of_ne hnz]
    rw [ite_eq_left hne] at hStepUnf
    have : root1 = Algorithm.UNCOMPUTED := by injection hStepUnf with h1; injection h1 with _ h2; injection h2 with _ h3; exact h3.symm
    exact hroot1Ne this
  have haSerOvF : (aSer.overflow != 0) = false := by simp [haSerOv]
  rw [ite_eq_right (by simp [haSerOvF])] at hStepUnf
  have hOutEq : nx.toInt32 = ox1 ∧ ny.toInt32 = oy1 ∧ serId = root1 ∧ aSer = a1 := by
    injection hStepUnf with h1 h2
    injection h1 with hx1 hyr
    injection hyr with hy1 hr1
    exact ⟨hx1, hy1, hr1, h2⟩
  obtain ⟨hox1Eq, hoy1Eq, hserIdEq, haSerEq⟩ := hOutEq
  subst serId; subst aSer
  -- Bounds on lvl and kLvl from ArenaWF
  obtain ⟨nodeH, hnodeLvl, _⟩ := Algorithm.NodeIs.of_lt' hwf hid
  have hlvlNat : lvl.toNat = nodeH + 5 := by
    change (a.cellLevel[rootId.toNat]!.toUInt32).toNat = nodeH + 5
    rw [UInt8.toNat_toUInt32]
    exact hnodeLvl
  have hkLe30Nat : kLvl.toNat ≤ 30 := by
    have : ¬ (30 < kLvl) := hkLe30
    rw [UInt32.lt_iff_toNat_lt] at this
    change ¬ (30 < kLvl.toNat) at this; omega
  have hlvlGe5 : 5 ≤ lvl.toNat := by omega
  have hlvlLe30 : lvl.toNat ≤ 30 := by
    dsimp only [kLvl] at hkLe30Nat
    cases hexp : expand
    · simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hkLe30Nat; exact hkLe30Nat
    · simp only [hexp, ↓reduceIte] at hkLe30Nat
      have hlvlLt : lvl.toNat < 256 := by
        change (a.cellLevel[rootId.toNat]!.toUInt32).toNat < 256
        rw [UInt8.toNat_toUInt32]; exact a.cellLevel[rootId.toNat]!.toNat_lt
      have hadd2 : (lvl + 2).toNat = lvl.toNat + 2 := by
        rw [UInt32.toNat_add]; change (lvl.toNat + 2) % 4294967296 = lvl.toNat + 2
        rw [Nat.mod_eq_of_lt (by omega)]
      omega
  -- Now symbolically step the real lifted bytecode pc 99 → pc 489 → pc 99!
  let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
  let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
  let locsD := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
      0 (.heapRef lamAddr)) 2 (.ext (.mutex 3))) 3 .null)
      6 (.i32 (UInt32.ofNat n))) 12 (.heapRef arenaAddr))
      67 (.i64 (packCoord32 ox oy))) 11 (.i32 rootId)) 13 (.i32 (UInt32.ofNat i))
  have hlocsEq : locs = locsD := by
    funext j
    dsimp only [locsD, Jvm.setLocal]
    by_cases h13 : j = 13; · subst h13; simpa using hl13
    by_cases h11 : j = 11; · subst h11; simpa [h13] using hl11
    by_cases h67 : j = 67; · subst h67; simpa [h13, h11] using hl67
    by_cases h12 : j = 12; · subst h12; simpa [h13, h11, h67] using hl12
    by_cases h6 : j = 6; · subst h6; simpa [h13, h11, h67, h12] using hl6
    by_cases h3 : j = 3; · subst h3; simpa [h13, h11, h67, h12, h6] using hl3
    by_cases h2 : j = 2; · subst h2; simpa [h13, h11, h67, h12, h6, h3] using hl2
    by_cases h0 : j = 0; · subst h0; simpa [h13, h11, h67, h12, h6, h3, h2] using hl0
    simp [h13, h11, h67, h12, h6, h3, h2, h0]
  -- Drop lemmas for key PCs
  have hdrop99 : prog.drop 99 = .iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102 := rfl
  have hdrop102 : prog.drop 102 =
      .iload 13 :: .istore 14 :: .iconst 0 :: .istore 15 :: .aload 0 :: .astore 16 ::
      .iconst 0 :: .istore 17 :: .aload 0 ::
      .invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
      .nop ::
      .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
      .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
      .ifeq 141 :: prog.drop 118 := rfl
  have hdrop141 : prog.drop 141 =
      .lconst 0 :: .lstore 69 :: .lload 67 :: .lstore 69 :: .iconst 0 :: .istore 17 :: .nop ::
      .iconst 4294967295 :: .istore 17 :: .aload 12 ::
      .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
      .astore 18 :: .lload 67 ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
      .istore 19 :: .lload 67 ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
      .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
      .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
      .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
      .iconst 0 :: .istore 31 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
      .lconst 0 :: .lstore 35 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
      .istore 37 :: .iload 37 :: .iload 21 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .ifle 278 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
      .astore 38 :: .aload 38 :: .iload 21 ::
      .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
      .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
      .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .ifle 227 :: prog.drop 213 := rfl
  have hdrop213 : prog.drop 213 =
      .aload 18 :: .iload 21 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
      .istore 43 :: .iload 43 :: .ifne 224 ::
      .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
      .iconst 1 :: .istore 42 :: .goto 229 ::
      .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop224 : prog.drop 224 =
      .iconst 1 :: .istore 42 :: .goto 229 :: prog.drop 227 := rfl
  have hdrop227 : prog.drop 227 =
      .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop229 : prog.drop 229 =
      .iload 39 :: .iconst 2 :: .iadd ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop ::
      prog.drop 239 := rfl
  have hdrop239 : prog.drop 239 =
      .iconst 30 :: .iload 41 ::
      .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
      .iflt 271 :: .iload 40 :: .ifne 252 ::
      .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
      prog.drop 252 := rfl
  have hdrop252 : prog.drop 252 =
      .lconst 3 :: .nop :: .lconst 1 :: .iload 39 :: .iconst 1 :: .isub ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
      .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 ::
      prog.drop 271 := rfl
  have hdrop285 : prog.drop 285 =
      .lload 35 :: .nop :: .lconst 1 :: .iload 33 :: .iconst 2 :: .isub ::
      .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
      .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
      .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
      .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
      .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
      .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
      .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
      .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
      .iload 34 :: .ifne 333 ::
      .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
      .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333 := rfl
  have hdrop333 : prog.drop 333 =
      .aload 18 :: .iload 21 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
      .istore 50 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
      .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 ::
      prog.drop 349 := rfl
  have hdrop356 : prog.drop 356 =
      .iload 31 :: .ifeq 365 :: prog.drop 358 := rfl
  have hdrop365 : prog.drop 365 =
      .aload 18 :: .iload 30 ::
      .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
        "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
      .istore 32 :: .aload 18 ::
      .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
      .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374 := rfl
  have hdrop381 : prog.drop 381 =
      .lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
      .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
      .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
      .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
      .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
      .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
      .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
      .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
      .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
      .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
      .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 ::
      prog.drop 434 := rfl
  have hdrop483 : prog.drop 483 =
      .lload 69 :: .lstore 67 :: .iload 17 :: .istore 11 :: .nop :: .iinc 13 1 :: .goto 99 ::
      prog.drop 490 := rfl
  -- Helper: readField? "__arena" on jh
  have hReadArena : jh.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a)) := by
    have h := algSw_readField_of_get jh arenaAddr algSwClsArena _ "__arena" hgetArena
    simpa [List.find?] using h
  -- Phase 1: pc 99 → pc 212 (reaching `ifle 227` with `compareUnsigned lvl 5` on stack)
  let cmpCountRoot : UInt32 :=
    if a.cellCount == rootId then 0 else if a.cellCount < rootId then 4294967295 else 1
  let cmpLvl5 : UInt32 :=
    if lvl == 5 then 0 else if lvl < 5 then 4294967295 else 1
  let locs212 : Nat → AlgSwVal :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsD
      14 (.i32 (UInt32.ofNat i))) 15 (.i32 0)) 16 (.heapRef lamAddr)) 17 (.i32 0))
      69 (.i64 0)) 69 (.i64 (packCoord32 ox oy))) 17 (.i32 0)) 17 (.i32 4294967295))
      18 (.heapRef arenaAddr)) 19 (.i32 ox.toUInt32)) 20 (.i32 oy.toUInt32)) 21 (.i32 rootId))
      22 (.i32 0)) 23 (.i32 0)) 24 (.i32 0)) 25 (.i32 0)) 26 (.i64 0)) 28 (.i64 0))
      30 (.i32 0)) 31 (.i32 0)) 32 (.i32 a.overflow.toUInt32)) 33 (.i32 0)) 34 (.i32 0))
      35 (.i64 0)) 37 (.i32 a.cellCount)) 38 (.ext (.flatCellLevelArr arenaAddr)))
      39 (.i32 lvl)) 40 (.i32 0)
  let locs212' := Jvm.setLocal (Jvm.setLocal locs212 41 (.i32 0)) 42 (.i32 0)
  have hP1 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 90) prog 99
        (prog.drop 99) { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 212
        (.ifle 227 :: prog.drop 213)
        { pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } := by
    intro f
    rw [hdrop99]
    have s99 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 99
          (.iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102)
          { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 101
          (.if_icmpge 490 :: prog.drop 102)
          { pc := 101, stack := [.i32 (UInt32.ofNat n), .i32 (UInt32.ofNat i)],
            locals := locsD, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s99 (f + 88)]
    have hGeFalse : ((UInt32.ofNat n).toBitVec.sle (UInt32.ofNat i).toBitVec) = false := by
      rw [algSw_u32_sle_of_le (by omega) (by omega)]; exact decide_eq_false (by omega)
    rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 87) prog 101
      (.if_icmpge 490) (prog.drop 102) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hGeFalse]; rfl)]
    rw [hdrop102]
    let locs111 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsD
      14 (.i32 (UInt32.ofNat i))) 15 (.i32 0)) 16 (.heapRef lamAddr)) 17 (.i32 0)
    have s102 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 102
          (.iload 13 :: .istore 14 :: .iconst 0 :: .istore 15 :: .aload 0 :: .astore 16 ::
           .iconst 0 :: .istore 17 :: .aload 0 ::
           .invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
           .nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 102, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 111
          (.invokeinterface "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" ::
           .nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 111, stack := [.heapRef lamAddr], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s102 (f + 78)]
    have hCtx : Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
        { pc := 111, stack := [.heapRef lamAddr], locals := locs111, jvmHeap := jh, heap := hp }
        "kotlin/coroutines/Continuation" "getContext" "()Lkotlin/coroutines/CoroutineContext;" =
        .inl (some ({ pc := 112, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hCtx) (hpc := rfl)]
    have s112 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 112
          (.nop ::
           .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 112, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 113
          (.invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
           .aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 113, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s112 (f + 76)]
    have hEns : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 113, stack := [.ext (.coroutineCtx 0)], locals := locs111, jvmHeap := jh, heap := hp }
        "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" =
        .inl (some ({ pc := 114, stack := [], locals := locs111, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hEns) (hpc := rfl)]
    have s114 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 114
          (.aload 12 :: .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 114, stack := [], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 115
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "isNearCapacity" "()Z" ::
           .ifeq 141 :: prog.drop 118)
          { pc := 115, stack := [.heapRef arenaAddr], locals := locs111, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s114 (f + 74)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 73) prog 115 _ _
      algSwClsArena arenaAddr algSwClsArena _ [] rfl rfl hgetArena rfl]
    have hNearCall := algSw_l2_isNearCapacity
      { pc := 116, stack := [.heapRef arenaAddr], locals := locs111, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [hnear] at hNearCall
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hNearCall) (hpc := rfl)]
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 71) prog 117 141
      (.ifeq 141) (prog.drop 118) _ [] rfl (fun _ _ => rfl)]
    rw [hdrop141]
    let locs151 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs111
      69 (.i64 0)) 69 (.i64 (packCoord32 ox oy))) 17 (.i32 0)) 17 (.i32 4294967295)
    have s141 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 141
          (.lconst 0 :: .lstore 69 :: .lload 67 :: .lstore 69 :: .iconst 0 :: .istore 17 :: .nop ::
           .iconst 4294967295 :: .istore 17 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 141, stack := [], locals := locs111, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 151
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" ::
           .astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 151, stack := [.heapRef arenaAddr], locals := locs151, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s141 (f + 61)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 60) prog 151 _ _
      algSwClsArena arenaAddr algSwClsArena _ [] rfl rfl hgetArena rfl]
    let locs154 := Jvm.setLocal locs151 18 (.heapRef arenaAddr)
    have s152 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 152
          (.astore 18 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 152, stack := [.heapRef arenaAddr], locals := locs151, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 154
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" ::
           .istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 154, stack := [.i64 (packCoord32 ox oy)], locals := locs154, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s152 (f + 58)]
    have hGetX : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 154, stack := [.i64 (packCoord32 ox oy)], locals := locs154, jvmHeap := jh, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I" =
        .inl (some ({ pc := 155, stack := [.i32 ox.toUInt32], locals := locs154, jvmHeap := jh, heap := hp } : AlgSwState)) := by
      have hx : ((packCoord32 ox oy) >>> 32).toUInt32 = ox.toUInt32 := by
        have := congrArg Int32.toUInt32 (algSw_packCoord32_hi ox oy); exact this
      change Sum.inl (some ({ pc := 155, stack := [.i32 ((packCoord32 ox oy) >>> 32).toUInt32], locals := locs154, jvmHeap := jh, heap := hp } : AlgSwState)) = _
      rw [hx]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hGetX) (hpc := rfl)]
    let locs157 := Jvm.setLocal locs154 19 (.i32 ox.toUInt32)
    have s155 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 155
          (.istore 19 :: .lload 67 ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 155, stack := [.i32 ox.toUInt32], locals := locs154, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 157
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" ::
           .istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 157, stack := [.i64 (packCoord32 ox oy)], locals := locs157, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s155 (f + 55)]
    have hGetY : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 157, stack := [.i64 (packCoord32 ox oy)], locals := locs157, jvmHeap := jh, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I" =
        .inl (some ({ pc := 158, stack := [.i32 oy.toUInt32], locals := locs157, jvmHeap := jh, heap := hp } : AlgSwState)) := by
      have hy : (packCoord32 ox oy).toUInt32 = oy.toUInt32 := by
        have := congrArg Int32.toUInt32 (algSw_packCoord32_lo ox oy); exact this
      change Sum.inl (some ({ pc := 158, stack := [.i32 (packCoord32 ox oy).toUInt32], locals := locs157, jvmHeap := jh, heap := hp } : AlgSwState)) = _
      rw [hy]
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hGetY) (hpc := rfl)]
    let locs178 :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs157
        20 (.i32 oy.toUInt32)) 21 (.i32 rootId)) 22 (.i32 0)) 23 (.i32 0))
        24 (.i32 0)) 25 (.i32 0)) 26 (.i64 0)) 28 (.i64 0)) 30 (.i32 0)) 31 (.i32 0)
    have s158 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 20) prog 158
          (.istore 20 :: .iload 11 :: .istore 21 :: .iconst 0 :: .istore 22 ::
           .iconst 0 :: .istore 23 :: .iconst 0 :: .istore 24 :: .iconst 0 :: .istore 25 ::
           .lconst 0 :: .lstore 26 :: .lconst 0 :: .lstore 28 :: .iconst 0 :: .istore 30 ::
           .iconst 0 :: .istore 31 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 158, stack := [.i32 oy.toUInt32], locals := locs157, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 178
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 178, stack := [.heapRef arenaAddr], locals := locs178, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s158 (f + 34)]
    have hGetOv0 := algSw_l2_getOverflow
      { pc := 178, stack := [.heapRef arenaAddr], locals := locs178, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOv0) (hpc := rfl)]
    let locs187 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs178
      32 (.i32 a.overflow.toUInt32)) 33 (.i32 0)) 34 (.i32 0)) 35 (.i64 0)
    have s179 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 179
          (.istore 32 :: .iconst 0 :: .istore 33 :: .iconst 0 :: .istore 34 ::
           .lconst 0 :: .lstore 35 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 179, stack := [.i32 a.overflow.toUInt32], locals := locs178, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 187
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellCount-pVg5ArA" "()I" ::
           .istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 187, stack := [.heapRef arenaAddr], locals := locs187, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s179 (f + 25)]
    have hGetCC := algSw_l2_getCellCount
      { pc := 187, stack := [.heapRef arenaAddr], locals := locs187, jvmHeap := jh, heap := hp }
      arenaAddr a [] rfl hReadArena
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetCC) (hpc := rfl)]
    let locs191 := Jvm.setLocal locs187 37 (.i32 a.cellCount)
    have s188 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 188
          (.istore 37 :: .iload 37 :: .iload 21 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 188, stack := [.i32 a.cellCount], locals := locs187, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 191
          (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 278 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 191, stack := [.i32 rootId, .i32 a.cellCount], locals := locs191, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s188 (f + 21)]
    have hCmp1 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 191, stack := [.i32 rootId, .i32 a.cellCount], locals := locs191, jvmHeap := jh, heap := hp }
        "java/lang/Integer" "compareUnsigned" "(II)I" =
        .inl (some ({ pc := 192, stack := [.i32 cmpCountRoot], locals := locs191, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp1) (hpc := rfl)]
    have hSle1 := algSw_cmpUnsigned_gt_sle0 hid
    rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 19) prog 192
      (.ifle 278) _ _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle1]; rfl)]
    have s193 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 193
          (.aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 193, stack := [], locals := locs191, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 194
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" ::
           .astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 194, stack := [.heapRef arenaAddr], locals := locs191, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s193 (f + 18)]
    have hGetCL : Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks
        { pc := 194, stack := [.heapRef arenaAddr], locals := locs191, jvmHeap := jh, heap := hp }
        "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getCellLevel-TcUX1vc" "()[B" =
        .inl (some ({ pc := 195, stack := [.ext (.flatCellLevelArr arenaAddr)], locals := locs191, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetCL) (hpc := rfl)]
    let locs198 := Jvm.setLocal locs191 38 (.ext (.flatCellLevelArr arenaAddr))
    have s195 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 195
          (.astore 38 :: .aload 38 :: .iload 21 ::
           .invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 195, stack := [.ext (.flatCellLevelArr arenaAddr)], locals := locs191, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 198
          (.invokestatic "kotlin/UByteArray" "get-w2LRezQ" "([BI)B" ::
           .iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 198, stack := [.i32 rootId, .ext (.flatCellLevelArr arenaAddr)],
            locals := locs198, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s195 (f + 14)]
    have hUByteGet := algSw_l2_uByteArrayGet
      { pc := 198, stack := [.i32 rootId, .ext (.flatCellLevelArr arenaAddr)], locals := locs198, jvmHeap := jh, heap := hp }
      arenaAddr rootId a [] rfl hReadArena
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hUByteGet) (hpc := rfl)]
    have s199 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 199
          (.iconst 255 :: .iand :: .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 199, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 201
          (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
           .istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 201, stack := [.i32 (lvl &&& 255)], locals := locs198, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s199 (f + 11), algSw_u8_toUInt32_and_255]
    have hUIntCtor1 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 201, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp }
        "kotlin/UInt" "constructor-impl" "(I)I" =
        .inl (some ({ pc := 202, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hUIntCtor1) (hpc := rfl)]
    have s202 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 202
          (.istore 39 :: .iconst 0 :: .istore 40 :: .iconst 0 :: .istore 41 ::
           .iconst 0 :: .istore 42 :: .iload 39 :: .iconst 5 ::
           .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 202, stack := [.i32 lvl], locals := locs198, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 211
          (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
           .ifle 227 :: prog.drop 213)
          { pc := 211, stack := [.i32 5, .i32 lvl], locals := locs212', jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s202 (f + 1)]
    have hCmp2 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 211, stack := [.i32 5, .i32 lvl], locals := locs212', jvmHeap := jh, heap := hp }
        "java/lang/Integer" "compareUnsigned" "(II)I" =
        .inl (some ({ pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp2) (hpc := rfl)]
  -- Phase 2: pc 212 → pc 239 (3 branches: lvl ≤ 5; lvl > 5 ∧ needExpand; lvl > 5 ∧ !needExpand)
  -- Produces `locs239` with l40 = (if expand then 1 else 0), l41 = kLvl, l39 = lvl, and all earlier locals preserved.
  have hP2 : ∃ u2 locs239, u2 ≤ 22 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u2) prog 212
          (.ifle 227 :: prog.drop 213)
          { pc := 212, stack := [.i32 cmpLvl5], locals := locs212', jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 239
          (prog.drop 239)
          { pc := 239, stack := [], locals := locs239, jvmHeap := jh, heap := hp }) ∧
      locs239 0 = .heapRef lamAddr ∧ locs239 2 = .ext (.mutex 3) ∧
      locs239 3 = .null ∧ locs239 6 = .i32 (UInt32.ofNat n) ∧
      locs239 11 = .i32 rootId ∧ locs239 12 = .heapRef arenaAddr ∧
      locs239 13 = .i32 (UInt32.ofNat i) ∧ locs239 18 = .heapRef arenaAddr ∧
      locs239 19 = .i32 ox.toUInt32 ∧ locs239 20 = .i32 oy.toUInt32 ∧
      locs239 21 = .i32 rootId ∧ locs239 32 = .i32 a.overflow.toUInt32 ∧
      locs239 39 = .i32 lvl ∧
      locs239 40 = .i32 (if expand then 1 else 0) ∧ locs239 41 = .i32 kLvl := by
    by_cases hle5 : lvl ≤ 5
    · -- Branch A: lvl ≤ 5 → expand = true, kLvl = lvl + 2
      have hexpT : expand = true := by simp [expand, hle5]
      have hkEq : kLvl = lvl + 2 := by simp [kLvl, hexpT]
      let locs239 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
        42 (.i32 1)) 43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))) 41 (.i32 (lvl + 2))
      -- Actually let's match exact setLocal chain of pc 227..238:
      let locs239A := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
        42 (.i32 1)) 43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))
      refine ⟨13, locs239A, by omega, ?_, ?_⟩
      · intro f
        have hSle2 := algSw_cmpUnsigned_le_sle0 hle5
        rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 12) prog 212 227
          (.ifle 227) (prog.drop 213) _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
        rw [hdrop227]
        have s227 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 5) prog 227
              (.iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
               .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 227, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 232
              (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 232, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s227 (f + 7)]
        have hCtor : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 232, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
              jvmHeap := jh, heap := hp }
            "kotlin/UInt" "constructor-impl" "(I)I" =
            .inl (some ({ pc := 233, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1), jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtor) (hpc := rfl)]
        have s233 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 233
              (.istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
              { pc := 233, stack := [.i32 (lvl + 2)], locals := Jvm.setLocal locs212' 42 (.i32 1),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
              (prog.drop 239)
              { pc := 239, stack := [], locals := locs239A, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        exact s233 f
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpT]; rfl, by rw [hkEq]; rfl⟩
    · -- lvl > 5
      have hgt5 : 5 < lvl := UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_not_ge (fun h => hle5 (UInt32.le_iff_toNat_le.mpr h)))
      have hSle2 := algSw_cmpUnsigned_gt_sle0 hgt5
      cases hneed : a.needToExpandCell rootId
      · -- Branch C: lvl > 5 ∧ needToExpandCell = false → expand = false, kLvl = lvl
        have hexpF : expand = false := by simp [expand, hle5, hneed]
        have hkEq : kLvl = lvl := by simp [kLvl, hexpF]
        let locs239C := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs212'
          43 (.i32 0)) 40 (.i32 0)) 41 (.i32 lvl)
        refine ⟨12, locs239C, by omega, ?_, ?_⟩
        · intro f
          rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 11) prog 212
            (.ifle 227) (prog.drop 213) _ [] rfl
            (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
          rw [hdrop213]
          have s213 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 213
                (.aload 18 :: .iload 21 ::
                 .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 213, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 215
                (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212',
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s213 (f + 9)]
          have hNeedCall := algSw_l2_needToExpandCell
            { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212', jvmHeap := jh, heap := hp }
            arenaAddr rootId a [] rfl hReadArena
          simp [hneed] at hNeedCall
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hNeedCall) (hpc := rfl)]
          have s216 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 216
                (.istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 216, stack := [.i32 0], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
                (prog.drop 239)
                { pc := 239, stack := [], locals := locs239C, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          exact s216 f
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpF]; rfl, by rw [hkEq]; rfl⟩
      · -- Branch B: lvl > 5 ∧ needToExpandCell = true → expand = true, kLvl = lvl + 2
        have hexpT : expand = true := by simp [expand, hneed]
        have hkEq : kLvl = lvl + 2 := by simp [kLvl, hexpT]
        let locs229B := Jvm.setLocal (Jvm.setLocal locs212' 43 (.i32 1)) 42 (.i32 1)
        let locs239B := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs229B
          43 (.i32 (lvl + 2))) 40 (.i32 1)) 41 (.i32 (lvl + 2))
        refine ⟨20, locs239B, by omega, ?_, ?_⟩
        · intro f
          rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 19) prog 212
            (.ifle 227) (prog.drop 213) _ [] rfl
            (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSle2]; rfl)]
          rw [hdrop213]
          have s213 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 213
                (.aload 18 :: .iload 21 ::
                 .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 213, stack := [], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 215
                (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                   "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk"
                   "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z" ::
                 .istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212',
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s213 (f + 17)]
          have hNeedCall := algSw_l2_needToExpandCell
            { pc := 215, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs212', jvmHeap := jh, heap := hp }
            arenaAddr rootId a [] rfl hReadArena
          simp [hneed] at hNeedCall
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hNeedCall) (hpc := rfl)]
          have s216 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 216
                (.istore 43 :: .iload 43 :: .ifne 224 ::
                 .iconst 0 :: .istore 40 :: .iload 39 :: .istore 41 :: .goto 239 ::
                 .iconst 1 :: .istore 42 :: .goto 229 ::
                 .iconst 1 :: .istore 42 :: .iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 216, stack := [.i32 1], locals := locs212', jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 224
                (prog.drop 224)
                { pc := 224, stack := [], locals := Jvm.setLocal locs212' 43 (.i32 1),
                  jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s216 (f + 13), hdrop224]
          have s224 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 224
                (.iconst 1 :: .istore 42 :: .goto 229 :: prog.drop 227)
                { pc := 224, stack := [], locals := Jvm.setLocal locs212' 43 (.i32 1),
                  jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 229
                (prog.drop 229)
                { pc := 229, stack := [], locals := locs229B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s224 (f + 10), hdrop229]
          have s229 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 229
                (.iload 39 :: .iconst 2 :: .iadd ::
                 .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 229, stack := [], locals := locs229B, jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 232
                (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
                 .istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 232, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          rw [s229 (f + 7)]
          have hCtor : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
              { pc := 232, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp }
              "kotlin/UInt" "constructor-impl" "(I)I" =
              .inl (some ({ pc := 233, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
          rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtor) (hpc := rfl)]
          have s233 : ∀ g,
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 233
                (.istore 43 :: .iload 42 :: .istore 40 :: .iload 43 :: .istore 41 :: .nop :: prog.drop 239)
                { pc := 233, stack := [.i32 (lvl + 2)], locals := locs229B, jvmHeap := jh, heap := hp } =
              Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 239
                (prog.drop 239)
                { pc := 239, stack := [], locals := locs239B, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
          exact s233 f
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hexpT]; rfl, by rw [hkEq]; rfl⟩
  obtain ⟨u2, locs239, hu2Le, hP2Run, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12, h239_13,
    h239_18, h239_19, h239_20, h239_21, h239_32, h239_39, h239_40, h239_41⟩ := hP2
  -- Phase 3: pc 239 → pc 285 (checks kLvl ≤ 30, sets l33 = kLvl, l34 = (if expand then 1 else 0),
  -- l35 = (if expand then -(3 * pow2Int64 (lvl - 1)) else 0).toUInt64)
  let expDelta : UInt64 := (if expand then -(3 * Algorithm.pow2Int64 (lvl - 1)) else (0 : Int64)).toUInt64
  let locs239D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239 39 (.i32 lvl))
    40 (.i32 (if expand then 1 else 0))) 41 (.i32 kLvl)
  have hlocs239Eq : locs239 = locs239D := by
    funext j; dsimp only [locs239D, Jvm.setLocal]
    by_cases h41 : j = 41; · subst h41; simpa using h239_41
    by_cases h40 : j = 40; · subst h40; simpa [h41] using h239_40
    by_cases h39 : j = 39; · subst h39; simpa [h41, h40] using h239_39
    simp [h41, h40, h39]
  let cmp30K : UInt32 := if (30 : UInt32) == kLvl then 0 else if (30 : UInt32) < kLvl then 4294967295 else 1
  have hP3 : ∃ u3 locs285, u3 ≤ 25 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u3) prog 239
          (prog.drop 239) { pc := 239, stack := [], locals := locs239, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285, jvmHeap := jh, heap := hp }) ∧
      locs285 0 = .heapRef lamAddr ∧ locs285 2 = .ext (.mutex 3) ∧
      locs285 3 = .null ∧ locs285 6 = .i32 (UInt32.ofNat n) ∧
      locs285 11 = .i32 rootId ∧ locs285 12 = .heapRef arenaAddr ∧
      locs285 13 = .i32 (UInt32.ofNat i) ∧ locs285 18 = .heapRef arenaAddr ∧
      locs285 19 = .i32 ox.toUInt32 ∧ locs285 20 = .i32 oy.toUInt32 ∧
      locs285 21 = .i32 rootId ∧ locs285 32 = .i32 a.overflow.toUInt32 ∧
      locs285 33 = .i32 kLvl ∧ locs285 34 = .i32 (if expand then 1 else 0) ∧
      locs285 35 = .i64 expDelta := by
    have hSlt30 : (cmp30K.toBitVec.slt 0#32) = false :=
      algSw_cmpUnsigned_ge_slt0 (UInt32.le_iff_toNat_le.mpr hkLe30Nat)
    cases hexp : expand
    · -- expand = false: pc 239..251 → pc 285 (13 steps)
      let locs285F := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
        33 (.i32 kLvl)) 34 (.i32 0)) 35 (.i64 0)
      refine ⟨13, locs285F, by omega, ?_, ?_⟩
      · intro f
        rw [hlocs239Eq, hdrop239]
        have s239 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 239
              (.iconst 30 :: .iload 41 ::
               .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 239, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 241
              (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s239 (f + 11)]
        have hCmp3 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp }
            "java/lang/Integer" "compareUnsigned" "(II)I" =
            .inl (some ({ pc := 242, stack := [.i32 cmp30K], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp3) (hpc := rfl)]
        rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 9) prog 242
          (.iflt 271) _ _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSlt30]; rfl)]
        have s243 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 9) prog 243
              (.iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 243, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 285
              (prog.drop 285)
              { pc := 285, stack := [], locals := locs285F, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs239D, locs285F, hexp, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
        exact s243 f
      · simp [locs285F, locs239D, Jvm.setLocal, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12,
          h239_13, h239_18, h239_19, h239_20, h239_21, h239_32, expDelta, hexp]; rfl
    · -- expand = true: pc 239..244 → pc 252..270 → pc 285 (25 steps)
      have hSubLt : (lvl - 1).toNat < 64 := by
        rw [UInt32.toNat_sub_of_le lvl 1 (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ lvl.toNat; omega))]
        change lvl.toNat - 1 < 64; omega
      have hExpDeltaEq : -((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)) = expDelta := by
        rw [algSw_u32_and_63_of_lt hSubLt]
        dsimp only [expDelta]
        simp only [hexp, ↓reduceIte, Algorithm.pow2Int64]
        rfl
      let locs285T := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
        44 (.i64 expDelta)) 33 (.i32 kLvl)) 34 (.i32 1)) 35 (.i64 expDelta)
      refine ⟨25, locs285T, by omega, ?_, ?_⟩
      · intro f
        rw [hlocs239Eq, hdrop239]
        have s239 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 239
              (.iconst 30 :: .iload 41 ::
               .invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 239, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 241
              (.invokestatic "java/lang/Integer" "compareUnsigned" "(II)I" ::
               .iflt 271 :: .iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s239 (f + 23)]
        have hCmp3 : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 241, stack := [.i32 kLvl, .i32 30], locals := locs239D, jvmHeap := jh, heap := hp }
            "java/lang/Integer" "compareUnsigned" "(II)I" =
            .inl (some ({ pc := 242, stack := [.i32 cmp30K], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCmp3) (hpc := rfl)]
        rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 21) prog 242
          (.iflt 271) _ _ [] rfl
          (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hSlt30]; rfl)]
        have s243 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 243
              (.iload 40 :: .ifne 252 ::
               .iload 41 :: .istore 33 :: .iconst 0 :: .istore 34 :: .lconst 0 :: .lstore 35 :: .goto 285 ::
               prog.drop 252)
              { pc := 243, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 252
              (prog.drop 252)
              { pc := 252, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs239D, hexp, ↓reduceIte]; jvm_rfl
        rw [s243 (f + 19), hdrop252]
        have s252 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 252
              (.lconst 3 :: .nop :: .lconst 1 :: .iload 39 :: .iconst 1 :: .isub ::
               .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 252, stack := [], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 258
              (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
               .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 258, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s252 (f + 13)]
        have hCtorU : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 258, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp }
            "kotlin/UInt" "constructor-impl" "(I)I" =
            .inl (some ({ pc := 259, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorU) (hpc := rfl)]
        have s259 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 259
              (.lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 259, stack := [.i32 (lvl - 1), .i64 1, .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 260
              (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
               .lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 260, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
                locals := locs239D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s259 (f + 11)]
        have hCtorUL : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
            { pc := 260, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
              locals := locs239D, jvmHeap := jh, heap := hp }
            "kotlin/ULong" "constructor-impl" "(J)J" =
            .inl (some ({ pc := 261, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3], locals := locs239D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorUL) (hpc := rfl)]
        have s261 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 261
              (.lmul :: .lneg :: .lstore 44 :: .iload 41 :: .istore 33 ::
               .iconst 1 :: .istore 34 :: .lload 44 :: .lstore 35 :: .goto 285 :: prog.drop 271)
              { pc := 261, stack := [.i64 ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64), .i64 3],
                locals := locs239D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 285
              (prog.drop 285)
              { pc := 285, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs239D
                  44 (.i64 (-((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)))))
                  33 (.i32 kLvl)) 34 (.i32 1))
                  35 (.i64 (-((3 : UInt64) * ((1 : UInt64) <<< ((lvl - 1) &&& 63).toUInt64)))),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s261 f, hExpDeltaEq]
      · simp [locs285T, locs239D, Jvm.setLocal, h239_0, h239_2, h239_3, h239_6, h239_11, h239_12,
          h239_13, h239_18, h239_19, h239_20, h239_21, h239_32, hexp]
  obtain ⟨u3, locs285, hu3Le, hP3Run, h285_0, h285_2, h285_3, h285_6, h285_11, h285_12, h285_13,
    h285_18, h285_19, h285_20, h285_21, h285_32, h285_33, h285_34, h285_35⟩ := hP3
  -- Phase 4: pc 285 → pc 356 (computes delta, nx, ny, verifies Int32 range, runs expandCentered if expand)
  let locs285D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs285 18 (.heapRef arenaAddr))
      19 (.i32 ox.toUInt32)) 20 (.i32 oy.toUInt32)) 21 (.i32 rootId))
      32 (.i32 a.overflow.toUInt32)) 33 (.i32 kLvl)) 34 (.i32 (if expand then 1 else 0))) 35 (.i64 expDelta)
  have hlocs285Eq : locs285 = locs285D := by
    funext j; dsimp only [locs285D, Jvm.setLocal]
    by_cases h35 : j = 35; · subst h35; simpa using h285_35
    by_cases h34 : j = 34; · subst h34; simpa [h35] using h285_34
    by_cases h33 : j = 33; · subst h33; simpa [h35, h34] using h285_33
    by_cases h32 : j = 32; · subst h32; simpa [h35, h34, h33] using h285_32
    by_cases h21 : j = 21; · subst h21; simpa [h35, h34, h33, h32] using h285_21
    by_cases h20 : j = 20; · subst h20; simpa [h35, h34, h33, h32, h21] using h285_20
    by_cases h19 : j = 19; · subst h19; simpa [h35, h34, h33, h32, h21, h20] using h285_19
    by_cases h18 : j = 18; · subst h18; simpa [h35, h34, h33, h32, h21, h20, h19] using h285_18
    simp [h35, h34, h33, h32, h21, h20, h19, h18]
  have hkGe2 : 2 ≤ kLvl.toNat := by
    dsimp only [kLvl]; cases hexp : expand
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte]
      have hadd2 : (lvl + 2).toNat = lvl.toNat + 2 := by
        rw [UInt32.toNat_add]; change (lvl.toNat + 2) % 4294967296 = lvl.toNat + 2
        rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hkSub2Lt : (kLvl - 2).toNat < 64 := by
    rw [UInt32.toNat_sub_of_le kLvl 2 (UInt32.le_iff_toNat_le.mpr (by change 2 ≤ kLvl.toNat; omega))]
    change kLvl.toNat - 2 < 64; omega
  have hDeltaEq : expDelta + ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64) = delta.toUInt64 := by
    rw [algSw_u32_and_63_of_lt hkSub2Lt]
    dsimp only [expDelta, delta, Algorithm.pow2Int64]
    rfl
  have hNxEq : UInt64.ofBitVec (ox.toUInt32.toBitVec.signExtend 64) + delta.toUInt64 = nx.toUInt64 := by
    rw [algSw_i32_signExtend_eq_toInt64]; rfl
  have hNyEq : UInt64.ofBitVec (oy.toUInt32.toBitVec.signExtend 64) + delta.toUInt64 = ny.toUInt64 := by
    rw [algSw_i32_signExtend_eq_toInt64]; rfl
  have hP4 : ∃ u4 locs356 jhPrep, u4 ≤ 55 ∧
      (∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + u4) prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 356
          (prog.drop 356) { pc := 356, stack := [], locals := locs356, jvmHeap := jhPrep, heap := hp }) ∧
      jhPrep.statics = algSwBaseHeap.statics ∧
      jhPrep.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena aPrep)), ("capacityPow2", .i32 capPow2)]) ∧
      locs356 0 = .heapRef lamAddr ∧ locs356 2 = .ext (.mutex 3) ∧
      locs356 3 = .null ∧ locs356 6 = .i32 (UInt32.ofNat n) ∧
      locs356 11 = .i32 rootId ∧ locs356 12 = .heapRef arenaAddr ∧
      locs356 13 = .i32 (UInt32.ofNat i) ∧ locs356 18 = .heapRef arenaAddr ∧
      locs356 26 = .i64 ny.toUInt64 ∧ locs356 28 = .i64 nx.toUInt64 ∧
      locs356 30 = .i32 prepId ∧ locs356 31 = .i32 0 := by
    let locs322 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs285D
      46 (.i64 delta.toUInt64)) 48 (.i64 nx.toUInt64)) 44 (.i64 ny.toUInt64)
    have h285To322 : ∀ f : Nat,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 37) prog 285
          (prog.drop 285) { pc := 285, stack := [], locals := locs285D, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 322
          (.iload 34 :: .ifne 333 ::
           .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
           .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
          { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } := by
      intro f
      rw [hdrop285]
      have s285 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 6) prog 285
            (.lload 35 :: .nop :: .lconst 1 :: .iload 33 :: .iconst 2 :: .isub ::
             .invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
             .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 285, stack := [], locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 291
            (.invokestatic "kotlin/UInt" "constructor-impl" "(I)I" ::
             .lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 291, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s285 (f + 31)]
      have hCtorU : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
          { pc := 291, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp }
          "kotlin/UInt" "constructor-impl" "(I)I" =
          .inl (some ({ pc := 292, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
      rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorU) (hpc := rfl)]
      have s292 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 292
            (.lshl :: .invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 292, stack := [.i32 (kLvl - 2), .i64 1, .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 293
            (.invokestatic "kotlin/ULong" "constructor-impl" "(J)J" ::
             .ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 293, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s292 (f + 29)]
      have hCtorUL : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
          { pc := 293, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
            locals := locs285D, jvmHeap := jh, heap := hp }
          "kotlin/ULong" "constructor-impl" "(J)J" =
          .inl (some ({ pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta], locals := locs285D, jvmHeap := jh, heap := hp } : AlgSwState)) := rfl
      rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hCtorUL) (hpc := rfl)]
      let locs304 := Jvm.setLocal (Jvm.setLocal locs285D 46 (.i64 delta.toUInt64)) 48 (.i64 nx.toUInt64)
      have s294 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 294
            (.ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
             .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
              locals := locs285D, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 304
            (.iflt 349 ::
             .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 304,
              stack := [.i32 (if nx.toUInt64 == 18446744071562067968 then 0
                else if nx.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295 else 1)],
              locals := locs304, jvmHeap := jh, heap := hp } := by
        intro g
        have s294a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 2) prog 294
              (.ladd :: .lstore 46 :: .iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 294, stack := [.i64 ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64), .i64 expDelta],
                locals := locs285D, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 296
              (.iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 296, stack := [],
                locals := Jvm.setLocal locs285D 46 (.i64 (expDelta + ((1 : UInt64) <<< ((kLvl - 2) &&& 63).toUInt64))),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s294a (g + 8), hDeltaEq]
        have s296a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 5) prog 296
              (.iload 19 :: .i2l :: .lload 46 :: .ladd :: .lstore 48 ::
               .lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 296, stack := [],
                locals := Jvm.setLocal locs285D 46 (.i64 delta.toUInt64),
                jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 301
              (.lload 48 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
               .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 301, stack := [],
                locals := Jvm.setLocal (Jvm.setLocal locs285D 46 (.i64 delta.toUInt64))
                  48 (.i64 (UInt64.ofBitVec (ox.toUInt32.toBitVec.signExtend 64) + delta.toUInt64)),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s296a (g + 3), hNxEq]
        jvm_rfl
      rw [s294 (f + 18)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 17) prog 304
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_ge_neg2p31 nx hnxGe]; rfl)]
      have s305 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 305
            (.lconst 2147483647 :: .lload 48 :: .lcmp :: .iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 305, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 308
            (.iflt 349 ::
             .iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 308,
              stack := [.i32 (if (2147483647 : UInt64) == nx.toUInt64 then 0
                else if (2147483647 : UInt64).toBitVec.slt nx.toUInt64.toBitVec then 4294967295 else 1)],
              locals := locs304, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s305 (f + 14)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 13) prog 308
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_le_2p31m1 nx hnxLe]; rfl)]
      have s309 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 8) prog 309
            (.iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
             .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 309, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 317
            (.iflt 349 ::
             .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 317,
              stack := [.i32 (if ny.toUInt64 == 18446744071562067968 then 0
                else if ny.toUInt64.toBitVec.slt (18446744071562067968 : UInt64).toBitVec then 4294967295 else 1)],
              locals := locs322, jvmHeap := jh, heap := hp } := by
        intro g
        have s309a : ∀ h,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 5) prog 309
              (.iload 20 :: .i2l :: .lload 46 :: .ladd :: .lstore 44 ::
               .lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 309, stack := [], locals := locs304, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 314
              (.lload 44 :: .lconst 18446744071562067968 :: .lcmp :: .iflt 349 ::
               .lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
               .iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 314, stack := [],
                locals := Jvm.setLocal locs304 44 (.i64 (UInt64.ofBitVec (oy.toUInt32.toBitVec.signExtend 64) + delta.toUInt64)),
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s309a (g + 3), hNyEq]
        jvm_rfl
      rw [s309 (f + 5)]
      rw [algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 4) prog 317
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_ge_neg2p31 ny hnyGe]; rfl)]
      have s318 : ∀ g,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 318
            (.lconst 2147483647 :: .lload 44 :: .lcmp :: .iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 318, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 321
            (.iflt 349 ::
             .iload 34 :: .ifne 333 ::
             .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
             .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
            { pc := 321,
              stack := [.i32 (if (2147483647 : UInt64) == ny.toUInt64 then 0
                else if (2147483647 : UInt64).toBitVec.slt ny.toUInt64.toBitVec then 4294967295 else 1)],
              locals := locs322, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
      rw [s318 (f + 1)]
      exact algSw_fastH_branch_fall algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 321
        (.iflt 349) _ _ [] rfl
        (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [algSw_lcmp_le_2p31m1 ny hnyLe]; rfl)
    cases hexp : expand
    · -- expand = false: prepId = rootId, aPrep = a (and a.overflow = 0)
      have hPrepF : prepId = rootId ∧ aPrep = a := by
        simp only [hexp, Bool.false_eq_true, ↓reduceIte] at hPrepEq
        injection hPrepEq with hp1 hp2; exact ⟨hp1.symm, hp2.symm⟩
      obtain ⟨hprepIdEq, haPrepEq⟩ := hPrepF
      have haOv0 : a.overflow = 0 := by rw [← haPrepEq]; exact haPrepOv
      let locs356F := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs322
        26 (.i64 ny.toUInt64)) 28 (.i64 nx.toUInt64)) 30 (.i32 rootId)) 31 (.i32 a.overflow.toUInt32)
      refine ⟨48, locs356F, jh, by omega, ?_, hstat, by rw [haPrepEq]; exact hgetArena, ?_⟩
      · intro f
        rw [hlocs285Eq, h285To322 (f + 11)]
        have s322 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 11) prog 322
              (.iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 356
              (prog.drop 356)
              { pc := 356, stack := [], locals := locs356F, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs356F, locs322, locs285D, hexp, Bool.false_eq_true, ↓reduceIte]; jvm_rfl
        exact s322 f
      · simp [locs356F, locs322, locs285D, Jvm.setLocal, h285_0, h285_2, h285_3, h285_6, h285_11,
          h285_12, h285_13, hprepIdEq, haOv0]
    · -- expand = true: calls expandCentered at pc 335
      have hExpCallEq : a.expandCentered rootId = (prepId, aPrep) := by
        simp only [hexp, ↓reduceIte] at hPrepEq; exact hPrepEq
      let jhPrep := jh.writeField arenaAddr "__arena" (.ext (.flatArena aPrep))
      obtain ⟨hgetPrep, hstatPrep⟩ := algSw_writeField_arena jh arenaAddr a aPrep capPow2 hgetArena
      have hReadPrep : jhPrep.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena aPrep)) := by
        have h := algSw_readField_of_get jhPrep arenaAddr algSwClsArena _ "__arena" hgetPrep
        simpa [List.find?] using h
      let locs356T := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal locs322 50 (.i32 prepId)) 51 (.i32 aPrep.overflow.toUInt32))
        26 (.i64 ny.toUInt64)) 28 (.i64 nx.toUInt64)) 30 (.i32 prepId)) 31 (.i32 aPrep.overflow.toUInt32)
      refine ⟨55, locs356T, jhPrep, by omega, ?_, by rw [hstatPrep, hstat], hgetPrep, ?_⟩
      · intro f
        rw [hlocs285Eq, h285To322 (f + 18)]
        have s322 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 322
              (.iload 34 :: .ifne 333 ::
               .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 :: .iload 21 :: .istore 30 ::
               .iload 32 :: .istore 31 :: .goto 356 :: prog.drop 333)
              { pc := 322, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 333
              (prog.drop 333)
              { pc := 333, stack := [], locals := locs322, jvmHeap := jh, heap := hp } := by
          intro g; simp only [locs322, locs285D, hexp, ↓reduceIte]; jvm_rfl
        rw [s322 (f + 16), hdrop333]
        have s333 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 333
              (.aload 18 :: .iload 21 ::
               .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                 "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
                 "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
               .istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 333, stack := [], locals := locs322, jvmHeap := jh, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 335
              (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
                 "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk"
                 "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
               .istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 335, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs322,
                jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
        rw [s333 (f + 14)]
        have hExpCall := algSw_l2_expandCentered
          { pc := 335, stack := [.i32 rootId, .heapRef arenaAddr], locals := locs322, jvmHeap := jh, heap := hp }
          arenaAddr rootId a aPrep prepId [] rfl hReadArena hExpCallEq
        rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hExpCall) (hpc := rfl)]
        dsimp only
        let locs338 := Jvm.setLocal locs322 50 (.i32 prepId)
        have s336 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 336
              (.istore 50 :: .aload 18 ::
               .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 336, stack := [.i32 prepId], locals := locs322, jvmHeap := jhPrep, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 338
              (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
               .istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 338, stack := [.heapRef arenaAddr], locals := locs338, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
        rw [s336 (f + 11)]
        have hGetOvP := algSw_l2_getOverflow
          { pc := 338, stack := [.heapRef arenaAddr], locals := locs338, jvmHeap := jhPrep, heap := hp }
          arenaAddr aPrep [] rfl hReadPrep
        rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOvP) (hpc := rfl)]
        have s339 : ∀ g,
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 10) prog 339
              (.istore 51 :: .lload 44 :: .lstore 26 :: .lload 48 :: .lstore 28 ::
               .iload 50 :: .istore 30 :: .iload 51 :: .istore 31 :: .goto 356 :: prog.drop 349)
              { pc := 339, stack := [.i32 aPrep.overflow.toUInt32], locals := locs338, jvmHeap := jhPrep, heap := hp } =
            Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 356
              (prog.drop 356)
              { pc := 356, stack := [], locals := locs356T, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
        exact s339 f
      · simp [locs356T, locs322, locs285D, Jvm.setLocal, h285_0, h285_2, h285_3, h285_6, h285_11,
          h285_12, h285_13, haPrepOv]
  obtain ⟨u4, locs356, jhPrep, hu4Le, hP4Run, hstatPrep, hgetPrep,
    h356_0, h356_2, h356_3, h356_6, h356_11, h356_12, h356_13, h356_18,
    h356_26, h356_28, h356_30, h356_31⟩ := hP4
  -- Phase 5: pc 356 → pc 489 → pc 99 (runs stepCellSerial, packs (ox1, oy1), updates l67, l11, l13, loops to 99!)
  let jh1 := jhPrep.writeField arenaAddr "__arena" (.ext (.flatArena a1))
  obtain ⟨hget1, hstat1⟩ := algSw_writeField_arena jhPrep arenaAddr aPrep a1 capPow2 hgetPrep
  have hReadPrep : jhPrep.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena aPrep)) := by
    have h := algSw_readField_of_get jhPrep arenaAddr algSwClsArena _ "__arena" hgetPrep
    simpa [List.find?] using h
  have hRead1 : jh1.readField? (.heapRef arenaAddr) "__arena" = some (.ext (.flatArena a1)) := by
    have h := algSw_readField_of_get jh1 arenaAddr algSwClsArena _ "__arena" hget1
    simpa [List.find?] using h
  let locs356D := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs356
    13 (.i32 (UInt32.ofNat i))) 18 (.heapRef arenaAddr)) 26 (.i64 ny.toUInt64))
    28 (.i64 nx.toUInt64)) 30 (.i32 prepId)) 31 (.i32 0)
  have hlocs356Eq : locs356 = locs356D := by
    funext j; dsimp only [locs356D, Jvm.setLocal]
    by_cases h31 : j = 31; · subst h31; simpa using h356_31
    by_cases h30 : j = 30; · subst h30; simpa [h31] using h356_30
    by_cases h28 : j = 28; · subst h28; simpa [h31, h30] using h356_28
    by_cases h26 : j = 26; · subst h26; simpa [h31, h30, h28] using h356_26
    by_cases h18 : j = 18; · subst h18; simpa [h31, h30, h28, h26] using h356_18
    by_cases h13 : j = 13; · subst h13; simpa [h31, h30, h28, h26, h18] using h356_13
    simp [h31, h30, h28, h26, h18, h13]
  let locs381 := Jvm.setLocal (Jvm.setLocal locs356D 32 (.i32 root1)) 33 (.i32 a1.overflow.toUInt32)
  have hnxL2i : nx.toUInt64.toUInt32 = ox1.toUInt32 := by
    rw [← hox1Eq]; exact algSw_i64_toUInt64_toUInt32 nx
  have hnyL2i : ny.toUInt64.toUInt32 = oy1.toUInt32 := by
    rw [← hoy1Eq]; exact algSw_i64_toUInt64_toUInt32 ny
  have hPack1 :
      ((UInt64.ofBitVec (ox1.toUInt32.toBitVec.signExtend 64) <<< ((32 : UInt32) &&& 63).toUInt64) |||
       (UInt64.ofBitVec (oy1.toUInt32.toBitVec.signExtend 64) &&& 4294967295)) = packCoord32 ox1 oy1 := by
    have h32 : ((32 : UInt32) &&& 63).toUInt64 = 32 := rfl
    rw [h32, i2l_shl32, i2l_and_low32]; rfl
  let locs424 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
      34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
      25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
      56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32)) 59 (.i32 0))
      60 (.i32 ox1.toUInt32)) 61 (.i32 oy1.toUInt32)) 62 (.i32 0)
  let locs429 := Jvm.setLocal (Jvm.setLocal locs424 69 (.i64 (packCoord32 ox1 oy1))) 17 (.i32 root1)
  let locs434 := Jvm.setLocal locs429 63 (.ext .unitObj)
  have hIncI : UInt32.ofNat i + 1 = UInt32.ofNat (i + 1) := by
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, UInt32.toNat_ofNat_of_lt' (by change i < 4294967296; omega),
        UInt32.toNat_ofNat_of_lt' (by change i + 1 < 4294967296; omega)]
    change (i + 1) % 4294967296 = i + 1
    rw [Nat.mod_eq_of_lt (by omega)]
  let locsFinal := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs434
    67 (.i64 (packCoord32 ox1 oy1))) 11 (.i32 root1)) 13 (.i32 (UInt32.ofNat (i + 1)))
  have hP5 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 71) prog 356
        (prog.drop 356) { pc := 356, stack := [], locals := locs356, jvmHeap := jhPrep, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook f prog 99
        (prog.drop 99) { pc := 99, stack := [], locals := locsFinal, jvmHeap := jh1, heap := hp } := by
    intro f
    rw [hlocs356Eq, hdrop356]
    have s356 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 356
          (.iload 31 :: .ifeq 365 :: prog.drop 358)
          { pc := 356, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 365
          (prog.drop 365)
          { pc := 365, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
    rw [s356 (f + 69), hdrop365]
    have s365 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 365
          (.aload 18 :: .iload 30 ::
           .invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
             "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
             "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
           .istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 365, stack := [], locals := locs356D, jvmHeap := jhPrep, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 367
          (.invokestatic "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt"
             "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk"
             "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I" ::
           .istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 367, stack := [.i32 prepId, .heapRef arenaAddr], locals := locs356D,
            jvmHeap := jhPrep, heap := hp } := fun _ => by jvm_rfl
    rw [s365 (f + 67)]
    have hSerCall := algSw_l2_stepCellSerial
      { pc := 367, stack := [.i32 prepId, .heapRef arenaAddr], locals := locs356D, jvmHeap := jhPrep, heap := hp }
      arenaAddr prepId aPrep a1 root1 [] rfl hReadPrep hSerialEq
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hSerCall) (hpc := rfl)]
    dsimp only
    let locs370 := Jvm.setLocal locs356D 32 (.i32 root1)
    have s368 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 368
          (.istore 32 :: .aload 18 ::
           .invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 368, stack := [.i32 root1], locals := locs356D, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 370
          (.invokevirtual "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" "getOverflow-w2LRezQ" "()B" ::
           .istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 370, stack := [.heapRef arenaAddr], locals := locs370, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s368 (f + 64)]
    have hGetOv1 := algSw_l2_getOverflow
      { pc := 370, stack := [.heapRef arenaAddr], locals := locs370, jvmHeap := jh1, heap := hp }
      arenaAddr a1 [] rfl hRead1
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hGetOv1) (hpc := rfl)]
    have s371 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 371
          (.istore 33 :: .iload 33 :: .ifeq 381 :: prog.drop 374)
          { pc := 371, stack := [.i32 a1.overflow.toUInt32], locals := locs370, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 381
          (prog.drop 381)
          { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } := by
      intro g; simp only [locs381, haSerOv]; jvm_rfl
    rw [s371 (f + 60), hdrop381]
    have s381 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 42) prog 381
          (.lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
           .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
           .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
           .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
           .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
           .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
           .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
           .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
           .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 423
          (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
           .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 423, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424,
            jvmHeap := jh1, heap := hp } := by
      intro g
      have s381a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 6) prog 381
            (.lload 28 :: .l2i :: .istore 34 :: .lload 26 :: .l2i :: .istore 52 ::
             .iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 381, stack := [], locals := locs381, jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 387
            (.iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 387, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs381 34 (.i32 nx.toUInt64.toUInt32)) 52 (.i32 ny.toUInt64.toUInt32),
              jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s381a (g + 36), hnxL2i, hnyL2i]
      have s387a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 19) prog 387
            (.iload 34 :: .istore 23 :: .iload 52 :: .istore 24 :: .iload 32 :: .istore 25 ::
             .nop :: .iload 23 :: .iload 24 :: .iload 25 :: .istore 53 :: .istore 54 :: .istore 55 ::
             .iconst 0 :: .istore 56 :: .iload 55 :: .istore 57 :: .iload 54 :: .istore 58 ::
             .iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 387, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal locs381 34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 406
            (.iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 406, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
                  34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
                  25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
                  56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s387a (g + 17)]
      have s406a : ∀ h,
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (h + 17) prog 406
            (.iconst 0 :: .istore 59 :: .iload 57 :: .istore 60 :: .iload 58 :: .istore 61 ::
             .iconst 0 :: .istore 62 :: .iload 60 :: .i2l :: .iconst 32 :: .lshl ::
             .iload 61 :: .i2l :: .lconst 4294967295 :: .land :: .lor ::
             .invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 406, stack := [],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs381
                  34 (.i32 ox1.toUInt32)) 52 (.i32 oy1.toUInt32)) 23 (.i32 ox1.toUInt32)) 24 (.i32 oy1.toUInt32))
                  25 (.i32 root1)) 53 (.i32 root1)) 54 (.i32 oy1.toUInt32)) 55 (.i32 ox1.toUInt32))
                  56 (.i32 0)) 57 (.i32 ox1.toUInt32)) 58 (.i32 oy1.toUInt32),
              jvmHeap := jh1, heap := hp } =
          Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook h prog 423
            (.invokestatic "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" ::
             .lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
             .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
             .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
            { pc := 423,
              stack := [.i64 (((UInt64.ofBitVec (ox1.toUInt32.toBitVec.signExtend 64)) <<< ((32 : UInt32) &&& 63).toUInt64) |||
                ((UInt64.ofBitVec (oy1.toUInt32.toBitVec.signExtend 64)) &&& 4294967295))],
              locals := locs424, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
      rw [s406a g, hPack1]
    rw [s381 (f + 18)]
    have hIO : Jvm.stepInvokeStaticGeneric algSwLayer2Hooks
        { pc := 423, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp }
        "androidx/compose/ui/unit/IntOffset" "constructor-impl" "(J)J" =
        .inl (some ({ pc := 424, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokestatic (hnoThrow := rfl) (hstep := hIO) (hpc := rfl)]
    have s424 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 424
          (.lstore 69 :: .iload 53 :: .istore 17 :: .nop ::
           .getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 424, stack := [.i64 (packCoord32 ox1 oy1)], locals := locs424, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 428
          (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" ::
           .astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 428, stack := [], locals := locs429, jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s424 (f + 13)]
    have hUnitStat : jh1.getStatic? "kotlin/Unit" "INSTANCE" = some (.ext .unitObj) := by
      unfold Jvm.JvmHeap.getStatic?; rw [hstat1, hstatPrep]; rfl
    rw [algSw_fastH_getstatic algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 12) prog 428 _ _
      "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" (.ext .unitObj) rfl hUnitStat]
    have s429 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 429
          (.astore 63 :: .nop :: .iload 17 :: .iconst 4294967295 :: .if_icmpne 483 :: prog.drop 434)
          { pc := 429, stack := [.ext .unitObj], locals := locs429, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 433
          (.if_icmpne 483 :: prog.drop 434)
          { pc := 433, stack := [.i32 4294967295, .i32 root1], locals := locs434,
            jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s429 (f + 8)]
    have hNeUnc : (root1 == 4294967295) = false := beq_false_of_ne hroot1Ne
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (f + 7) prog 433 483
      (.if_icmpne 483) (prog.drop 434) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hNeUnc]; rfl)]
    rw [hdrop483]
    have s483 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 7) prog 483
          (.lload 69 :: .lstore 67 :: .iload 17 :: .istore 11 :: .nop :: .iinc 13 1 :: .goto 99 :: prog.drop 490)
          { pc := 483, stack := [], locals := locs434, jvmHeap := jh1, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 99
          (prog.drop 99)
          { pc := 99, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs434
              67 (.i64 (packCoord32 ox1 oy1))) 11 (.i32 root1)) 13 (.i32 (UInt32.ofNat i + 1)),
            jvmHeap := jh1, heap := hp } := fun _ => by jvm_rfl
    rw [s483 f, hIncI]
  -- Compose all 5 phases!
  let used := 90 + u2 + u3 + u4 + 71
  refine ⟨used, locsFinal, jh1, by omega, ?_, by rw [hstat1, hstatPrep], hget1,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hroot1Ne, hroot1Lt, hlook.wf, hStepNNext, hdepth1, hcx1, hcy1⟩
  · intro remFuel
    have hsum : remFuel + used = ((((remFuel + 71) + u4) + u3) + u2) + 90 := by omega
    rw [hsum, hlocsEq, hP1, hP2Run, hP3Run, hP4Run, hP5]
  · exact h356_0
  · exact h356_2
  · exact h356_3
  · exact h356_6
  · rfl
  · exact h356_12
  · rfl
  · rfl

/-- Full loop induction (pc 99 → pc 490) for `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`:
executes `rem` iterations of real lifted bytecode and produces `a.stepOneGenerationN rem ox oy rootId`. -/
private theorem algSw_flat_step21_loop :
    ∀ (rem : Nat) (lamAddr arenaAddr n i extraFuel : Nat) (capPow2 : UInt32)
      (ox oy : Int32) (rootId : UInt32) (a : Algorithm.FlatHashLifeArena)
      (locs : Nat → AlgSwVal) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap),
      n ≤ 29 → i + rem = n →
      Algorithm.ArenaWF a → rootId < a.cellCount →
      (Algorithm.flatState a ox oy rootId).macroCell.depth + rem ≤ 29 →
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
       (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30) →
      (-2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
       (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30) →
      (a.stepOneGenerationN rem ox oy rootId).2.overflow = 0 →
      (∀ j < rem, (a.stepOneGenerationN j ox oy rootId).2.isNearCapacity = false) →
      jh.statics = algSwBaseHeap.statics →
      jh.get? arenaAddr =
        some (.instance algSwClsArena [("__arena", .ext (.flatArena a)), ("capacityPow2", .i32 capPow2)]) →
      locs 0 = .heapRef lamAddr → locs 2 = .ext (.mutex 3) →
      locs 3 = .null → locs 6 = .i32 (UInt32.ofNat n) →
      locs 11 = .i32 rootId → locs 12 = .heapRef arenaAddr →
      locs 13 = .i32 (UInt32.ofNat i) → locs 67 = .i64 (packCoord32 ox oy) →
      let ((oxF, oyF, rootF), aF) := a.stepOneGenerationN rem ox oy rootId
      ∃ remOut locsF jhF,
        extraFuel ≤ remOut ∧
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (300 * rem + 30 + extraFuel)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 99
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99)
          { pc := 99, stack := [], locals := locs, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
          algSwFlatStep21ThrowHook (remOut + 27)
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 490
          (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 490)
          { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } ∧
        jhF.statics = algSwBaseHeap.statics ∧
        jhF.get? arenaAddr =
          some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) ∧
        locsF 2 = .ext (.mutex 3) ∧ locsF 3 = .null ∧
        locsF 11 = .i32 rootF ∧ locsF 12 = .heapRef arenaAddr ∧
        locsF 67 = .i64 (packCoord32 oxF oyF) := by
  intro rem
  induction rem with
  | zero =>
    intro lamAddr arenaAddr n i extraFuel capPow2 ox oy rootId a locs jh hp
      hn hir hwf hid hdepth hcx hcy hov hnear hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    have hinEq : i = n := by omega
    subst hinEq
    let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
    let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    let locsD := Jvm.setLocal (Jvm.setLocal locs 6 (.i32 (UInt32.ofNat i))) 13 (.i32 (UInt32.ofNat i))
    have hlocsEq : locs = locsD := by
      funext j; dsimp only [locsD, Jvm.setLocal]
      split; · subst_vars; exact hl13
      split; · subst_vars; exact hl6
      rfl
    have hdrop99 : prog.drop 99 = .iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102 := rfl
    have hGeTrue : ((UInt32.ofNat i).toBitVec.sle (UInt32.ofNat i).toBitVec) = true := by
      rw [algSw_u32_sle_of_le (by omega) (by omega)]; exact decide_eq_true (Nat.le_refl _)
    refine ⟨extraFuel, locs, jh, Nat.le_refl _, ?_, hstat, hgetArena, hl2, hl3, hl11, hl12, hl67⟩
    have hfEq : 300 * 0 + 30 + extraFuel = (extraFuel + 27) + 3 := by omega
    rw [hfEq, hlocsEq, hdrop99]
    have s99 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 99
          (.iload 13 :: .iload 6 :: .if_icmpge 490 :: prog.drop 102)
          { pc := 99, stack := [], locals := locsD, jvmHeap := jh, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 101
          (.if_icmpge 490 :: prog.drop 102)
          { pc := 101, stack := [.i32 (UInt32.ofNat i), .i32 (UInt32.ofNat i)],
            locals := locsD, jvmHeap := jh, heap := hp } := fun _ => by jvm_rfl
    rw [s99 ((extraFuel + 27) + 1)]
    exact algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (extraFuel + 27) prog 101 490
      (.if_icmpge 490) (prog.drop 102) _ [] rfl
      (fun _ _ => by dsimp only [Jvm.dispatchBranch, Jvm.JvmVal.asI32?]; rw [hGeTrue]; rfl)
  | succ k ih =>
    intro lamAddr arenaAddr n i extraFuel capPow2 ox oy rootId a locs jh hp
      hn hir hwf hid hdepth hcx hcy hov hnear hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    have hremEq : n - i = k + 1 := by omega
    have hnear0 : a.isNearCapacity = false := by
      have h := hnear 0 (by omega); exact h
    rcases hStepEq : a.stepOneGeneration ox oy rootId with ⟨⟨ox1, oy1, root1⟩, a1⟩
    have hOne := algSw_flat_step21_one_iter lamAddr arenaAddr n i capPow2
      ox oy rootId a locs jh hp hn (by omega) hwf hid (by omega) hcx hcy hnear0
      (by rw [hremEq]; exact hov) hstat hgetArena hl0 hl2 hl3 hl6 hl11 hl12 hl13 hl67
    rw [hStepEq] at hOne
    dsimp only at hOne
    obtain ⟨used, locs1, jh1, husedLe, hIterRun, hstat1, hget1,
      hl1_0, hl1_2, hl1_3, hl1_6, hl1_11, hl1_12, hl1_13, hl1_67,
      hroot1Ne, hroot1Lt, hwf1, hStepNNext, hdepth1, hcx1, hcy1⟩ := hOne
    have hStepNEq : a.stepOneGenerationN (k + 1) ox oy rootId = a1.stepOneGenerationN k ox1 oy1 root1 := by
      rw [← hremEq, hStepNNext, show n - (i + 1) = k by omega]
    have hnear1 : ∀ j < k, (a1.stepOneGenerationN j ox1 oy1 root1).2.isNearCapacity = false := by
      intro j hj
      have hj1 := hnear (j + 1) (by omega)
      have hUnf : a.stepOneGenerationN (j + 1) ox oy rootId = a1.stepOneGenerationN j ox1 oy1 root1 := by
        conv => lhs; unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
        rw [hStepEq]
        dsimp only
        have hbf : (root1 == Algorithm.UNCOMPUTED) = false := beq_false_of_ne hroot1Ne
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [← hUnf]; exact hj1
    have hremSpare : 300 * (k + 1) + 30 + extraFuel = (300 * k + 30 + (extraFuel + (300 - used))) + used := by omega
    obtain ⟨remOut, locsF, jhF, hremGe, hihRun, hstatF, hgetF, hf2, hf3, hf11, hf12, hf67⟩ :=
      ih lamAddr arenaAddr n (i + 1) (extraFuel + (300 - used)) capPow2 ox1 oy1 root1 a1
        locs1 jh1 hp hn (by omega) hwf1 hroot1Lt (by omega) hcx1 hcy1
        (by rw [← hStepNEq]; exact hov) hnear1 hstat1 hget1
        hl1_0 hl1_2 hl1_3 hl1_6 hl1_11 hl1_12 hl1_13 hl1_67
    rw [hStepNEq]
    refine ⟨remOut, locsF, jhF, by omega, ?_, hstatF, hgetF, hf2, hf3, hf11, hf12, hf67⟩
    rw [hremSpare, hIterRun (300 * k + 30 + (extraFuel + (300 - used)))]
    exact hihRun

/-- Epilogue of `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend` (pc 490 → 535):
allocates `FlatHashLifeCellState(packCoord32 oxF oyF, rootF, arenaAddr)`, verifies `fitsInIntRange() = true`,
releases `mutex.unlock`, and returns `.heapRef resAddr`. -/
private theorem algSw_flat_step21_epilogue
    (arenaAddr remOut : Nat) (capPow2 : UInt32) (oxF oyF : Int32) (rootF : UInt32)
    (aF : Algorithm.FlatHashLifeArena) (locsF : Nat → AlgSwVal)
    (jhF : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) (hfits : hp.flatFitsInInt = true)
    (hgetArena : jhF.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]))
    (hl2 : locsF 2 = .ext (.mutex 3)) (hl3 : locsF 3 = .null)
    (hl11 : locsF 11 = .i32 rootF) (hl12 : locsF 12 = .heapRef arenaAddr)
    (hl67 : locsF 67 = .i64 (packCoord32 oxF oyF)) :
    let resAddr := jhF.objects.size
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (remOut + 27)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 490
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 490)
        { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsFlatCellState fs)) := by
  intro resAddr
  let prog := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
  let hdls := FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
  let locsD := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locsF
    2 (.ext (.mutex 3))) 3 .null) 11 (.i32 rootF)) 12 (.heapRef arenaAddr)) 67 (.i64 (packCoord32 oxF oyF))
  have hlocsEq : locsF = locsD := by
    funext j; dsimp only [locsD, Jvm.setLocal]
    split; · subst_vars; exact hl67
    split; · subst_vars; exact hl12
    split; · subst_vars; exact hl11
    split; · subst_vars; exact hl3
    split; · subst_vars; exact hl2
    rfl
  have harenaLt : arenaAddr < resAddr := by
    rcases Nat.lt_or_ge arenaAddr resAddr with hlt | hge
    · exact hlt
    · have hnone : jhF.get? arenaAddr = none := by
        unfold Jvm.JvmHeap.get?
        simp [Array.getElem?_eq_none hge]
      rw [hnone] at hgetArena; cases hgetArena
  have hdrop490 : prog.drop 490 =
      .newClass "com/alexvanyo/composelife/model/FlatHashLifeCellState" :: .dup ::
      .lload 67 :: .iload 11 :: .aload 12 ::
      .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
      .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
        "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
      .astore 13 :: .aload 13 ::
      .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
        "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
      .ifne 507 :: prog.drop 502 := rfl
  have hdrop507 : prog.drop 507 =
      .aload 13 :: .astore 9 :: .goto 520 :: prog.drop 510 := rfl
  have hdrop520 : prog.drop 520 =
      .aload 9 :: .nop :: .astore 64 :: .aload 2 :: .aload 3 ::
      .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
      .goto 533 :: prog.drop 527 := rfl
  have hdrop533 : prog.drop 533 = .aload 64 :: .nop :: .areturn :: prog.drop 536 := rfl
  let jhAlloc := (jhF.allocFast (.instance algSwClsFlatCellState [])).2
  have hallocAddr : (jhF.allocFast (.instance algSwClsFlatCellState [])).1 = resAddr := rfl
  have hgetArenaAlloc : jhAlloc.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) := by
    rw [algSw_allocFast_get_lt jhF (.instance algSwClsFlatCellState []) arenaAddr harenaLt]
    exact hgetArena
  have hgetResAlloc : jhAlloc.get? resAddr = some (.instance algSwClsFlatCellState []) := by
    unfold jhAlloc Jvm.JvmHeap.allocFast Jvm.JvmHeap.get?
    simp [resAddr]
  let jhW1 := jhAlloc.writeField resAddr "offset" (.i64 (packCoord32 oxF oyF))
  let jhW2 := jhW1.writeField resAddr "rootNodeId" (.i32 rootF)
  let jhInit := jhW2.writeField resAddr "arena" (.heapRef arenaAddr)
  have hgetResInit : jhInit.get? resAddr =
      some (.instance algSwClsFlatCellState
        [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF),
         ("offset", .i64 (packCoord32 oxF oyF))]) := by
    have hlt1 : resAddr < jhAlloc.objects.size := by
      unfold jhAlloc Jvm.JvmHeap.allocFast; simp [resAddr]
    have h1 : jhW1 = jhAlloc.setFast resAddr
        (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW1 Jvm.JvmHeap.writeField
      have hl : jhAlloc.objects.toList[resAddr]? = some (.instance algSwClsFlatCellState []) := by
        simpa [Jvm.JvmHeap.get?] using hgetResAlloc
      rw [hl]; rfl
    have hsz1 : jhW1.objects.size = jhAlloc.objects.size := by
      rw [h1]; unfold Jvm.JvmHeap.setFast; simp
    have hg1 : jhW1.get? resAddr =
        some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h1]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hlt1]
    have h2 : jhW2 = jhW1.setFast resAddr
        (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhW2 Jvm.JvmHeap.writeField
      have hl : jhW1.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg1
      rw [hl]; rfl
    have hsz2 : jhW2.objects.size = jhAlloc.objects.size := by
      rw [h2]; unfold Jvm.JvmHeap.setFast; simp [hsz1]
    have hg2 : jhW2.get? resAddr =
        some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      rw [h2]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hsz1, hlt1]
    have h3 : jhInit = jhW2.setFast resAddr
        (.instance algSwClsFlatCellState
          [("arena", .heapRef arenaAddr), ("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
      unfold jhInit Jvm.JvmHeap.writeField
      have hl : jhW2.objects.toList[resAddr]? =
          some (.instance algSwClsFlatCellState [("rootNodeId", .i32 rootF), ("offset", .i64 (packCoord32 oxF oyF))]) := by
        simpa [Jvm.JvmHeap.get?] using hg2
      rw [hl]; rfl
    rw [h3]; unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast; simp [hsz2, hlt1]
  have hgetArenaInit : jhInit.get? arenaAddr =
      some (.instance algSwClsArena [("__arena", .ext (.flatArena aF)), ("capacityPow2", .i32 capPow2)]) := by
    have hne : resAddr ≠ arenaAddr := Nat.ne_of_gt harenaLt
    have hwfPres : ∀ (h : Jvm.JvmHeap AlgSwExt) (fn : String) (v : AlgSwVal),
        (h.writeField resAddr fn v).get? arenaAddr = h.get? arenaAddr := by
      intro h fn v
      unfold Jvm.JvmHeap.writeField
      cases h.objects.toList[resAddr]? with
      | none => rfl
      | some o =>
        cases o
        case «instance» c fs =>
          dsimp only
          unfold Jvm.JvmHeap.get? Jvm.JvmHeap.setFast
          simp [hne]
        all_goals rfl
    show (jhW2.writeField resAddr "arena" (.heapRef arenaAddr)).get? arenaAddr = _
    rw [hwfPres, hwfPres, hwfPres, hgetArenaAlloc]
  let locs507 := Jvm.setLocal locsD 13 (.heapRef resAddr)
  let locs520 := Jvm.setLocal locs507 9 (.heapRef resAddr)
  let locs525 := Jvm.setLocal locs520 64 (.heapRef resAddr)
  have hExec :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 27)
        prog 490 (prog.drop 490)
        { pc := 490, stack := [], locals := locsF, jvmHeap := jhF, heap := hp } =
      some (.returned (.heapRef resAddr),
        { pc := 535, stack := [.heapRef resAddr], locals := locs525, jvmHeap := jhInit,
          heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } }) := by
    rw [hlocsEq, hdrop490]
    have hNew : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 490
          (.newClass "com/alexvanyo/composelife/model/FlatHashLifeCellState" :: .dup ::
           .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 490, stack := [], locals := locsD, jvmHeap := jhF, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 491
          (.dup :: .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 491, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhAlloc, heap := hp } := by
      intro g
      dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
        algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hNew (remOut + 26)]
    have s491 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 4) prog 491
          (.dup :: .lload 67 :: .iload 11 :: .aload 12 ::
           .checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 491, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhAlloc, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 495
          (.checkcast "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" :: .aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 495,
            stack := [.heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } := fun _ => by jvm_rfl
    rw [s491 (remOut + 22)]
    rw [algSw_fastH_checkcast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 21) prog 495 _ _
      algSwClsArena arenaAddr algSwClsArena _ _ rfl rfl hgetArenaAlloc rfl]
    have s496 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 496
          (.aconstNull ::
           .invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 496,
            stack := [.heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 497
          (.invokespecial "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
             "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" ::
           .astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 497,
            stack := [.null, .heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
            locals := locsD, jvmHeap := jhAlloc, heap := hp } := fun _ => by jvm_rfl
    rw [s496 (remOut + 20)]
    have hInitSpec : Jvm.stepInvokeSpecialGeneric algSwLayer2Hooks
        { pc := 497,
          stack := [.null, .heapRef arenaAddr, .i32 rootF, .i64 (packCoord32 oxF oyF), .heapRef resAddr, .heapRef resAddr],
          locals := locsD, jvmHeap := jhAlloc, heap := hp }
        "com/alexvanyo/composelife/model/FlatHashLifeCellState" "<init>"
        "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" =
        .inl (some ({ pc := 498, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhInit, heap := hp } : AlgSwState)) := rfl
    rw [algSw_fastH_invokespecial (hnoThrow := rfl) (hstep := hInitSpec) (hpc := rfl)]
    have s498 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 2) prog 498
          (.astore 13 :: .aload 13 ::
           .invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 498, stack := [.heapRef resAddr], locals := locsD, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 500
          (.invokevirtual "com/alexvanyo/composelife/model/FlatHashLifeCellState"
             "fitsInIntRange$ComposeLife_algorithm" "()Z" ::
           .ifne 507 :: prog.drop 502)
          { pc := 500, stack := [.heapRef resAddr], locals := locs507, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s498 (remOut + 17)]
    have hFitsCall : Jvm.stepInvokeVirtualGeneric algSwLayer2Hooks
        { pc := 500, stack := [.heapRef resAddr], locals := locs507, jvmHeap := jhInit, heap := hp }
        "com/alexvanyo/composelife/model/FlatHashLifeCellState"
        "fitsInIntRange$ComposeLife_algorithm" "()Z" =
        .inl (some ({ pc := 501, stack := [.i32 1], locals := locs507, jvmHeap := jhInit, heap := hp } : AlgSwState)) := by
      change algSwLayer2Hooks.stepInvokeVirtual _ _ _ _ = _
      dsimp only [algSwLayer2Hooks, algSwLayer1cHooks, algSwLayer1bHooks, algSwLayer1Hooks, algSwBaseHooks]
      unfold algSwBaseStepInvokeVirtual
      change Sum.inl (some ({ pc := 501, stack := [.i32 (if hp.flatFitsInInt then 1 else 0)], locals := locs507, jvmHeap := jhInit, heap := hp } : AlgSwState)) = _
      rw [hfits]; rfl
    rw [algSw_fastH_invokevirtual (hnoThrow := rfl) (hstep := hFitsCall) (hpc := rfl)]
    rw [algSw_fastH_branch_taken algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (remOut + 15) prog 501 507
      (.ifne 507) (prog.drop 502) _ [] rfl (fun _ _ => rfl)]
    rw [hdrop507]
    have s507 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 507
          (.aload 13 :: .astore 9 :: .goto 520 :: prog.drop 510)
          { pc := 507, stack := [], locals := locs507, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 520
          (prog.drop 520)
          { pc := 520, stack := [], locals := locs520, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s507 (remOut + 12), hdrop520]
    have s520 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 5) prog 520
          (.aload 9 :: .nop :: .astore 64 :: .aload 2 :: .aload 3 ::
           .invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
           .goto 533 :: prog.drop 527)
          { pc := 520, stack := [], locals := locs520, jvmHeap := jhInit, heap := hp } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 525
          (.invokeinterface "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" ::
           .goto 533 :: prog.drop 527)
          { pc := 525, stack := [.null, .ext (.mutex 3)], locals := locs525, jvmHeap := jhInit, heap := hp } := fun _ => by jvm_rfl
    rw [s520 (remOut + 7)]
    have hUnlock : Jvm.stepInvokeInterfaceGeneric algSwLayer2Hooks
        { pc := 525, stack := [.null, .ext (.mutex 3)], locals := locs525, jvmHeap := jhInit, heap := hp }
        "kotlinx/coroutines/sync/Mutex" "unlock" "(Ljava/lang/Object;)V" =
        .inl (some ({ pc := 526, stack := [], locals := locs525, jvmHeap := jhInit, heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } : AlgSwState)) := rfl
    rw [algSw_fastH_invokeinterface (hnoThrow := rfl) (hstep := hUnlock) (hpc := rfl)]
    have s526 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 1) prog 526
          (.goto 533 :: prog.drop 527)
          { pc := 526, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } =
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook g prog 533
          (prog.drop 533)
          { pc := 533, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } := fun _ => by jvm_rfl
    rw [s526 (remOut + 5), hdrop533]
    have s533 : ∀ g,
        Jvm.runJvmResWithHandlersFast algSwLayer2Hooks hdls algSwFlatStep21ThrowHook (g + 3) prog 533
          (.aload 64 :: .nop :: .areturn :: prog.drop 536)
          { pc := 533, stack := [], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } } =
        some (.returned (.heapRef resAddr),
          { pc := 535, stack := [.heapRef resAddr], locals := locs525, jvmHeap := jhInit,
            heap := { hp with mutexUnlocks := hp.mutexUnlocks + 1 } }) := fun _ => by jvm_rfl
    exact s533 (remOut + 2)
  have hReadOff := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "offset" hgetResInit
  have hReadRoot := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "rootNodeId" hgetResInit
  have hReadAr := algSw_readField_of_get jhInit resAddr algSwClsFlatCellState _ "arena" hgetResInit
  have hReadAObj := algSw_readField_of_get jhInit arenaAddr algSwClsArena _ "__arena" hgetArenaInit
  have hExtract :
      algSwExtractCells jhInit (.heapRef resAddr) =
        some (Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF)) := by
    unfold algSwExtractCells algSwReifyCellState
    dsimp only
    rw [hgetResInit, hReadOff, hReadRoot, hReadAr]
    have hneHl : (algSwClsFlatCellState == algSwClsHlCellState) = false := rfl
    have hne1 : ("arena" == "offset") = false := rfl
    have hne2 : ("rootNodeId" == "offset") = false := rfl
    have hne3 : ("arena" == "rootNodeId") = false := rfl
    have hUnp : unpackCoord32 (packCoord32 oxF oyF) = (oxF, oyF) := by
      unfold unpackCoord32
      rw [algSw_packCoord32_hi, algSw_packCoord32_lo]
    simp only [hneHl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.find?, hne1, hne2, hne3,
      Option.map_some]
    rw [hReadAObj]
    simp only [List.find?, beq_self_eq_true, Option.map_some, hUnp]
    rfl
  exact ⟨_, hExec, hExtract, ⟨_, hgetResInit⟩⟩

/-- Reusable return tail for `FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog` (pc 352 → 428)
after `withContext` returns `.heapRef resAddr`. -/
private theorem algSw_flat_pc352_return
    (fuel : Nat) (hfuel : 15 ≤ fuel) (locs : Nat → AlgSwVal)
    (hloc22 : locs 22 = .ext .suspended) (hloc10 : locs 10 = .ext (.autoCloseable 0))
    (resAddr : Nat) (jh : Jvm.JvmHeap AlgSwExt) (hp : AlgSwHeap) :
    Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook fuel
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 352
      (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352)
      { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
    some (.returned (.heapRef resAddr),
      { pc := 428, stack := [.heapRef resAddr],
        locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
        heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } }) := by
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 15 := ⟨fuel - 15, by omega⟩
  have hd352 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 =
      .dup :: .aload 22 :: .if_acmpne 405 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355 := rfl
  have hd405 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405 =
      .nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
      .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411 := rfl
  have hd428 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428 =
      .areturn :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 429 := rfl
  rw [hd352]
  have h352 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 3)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 352
        (.dup :: .aload 22 :: .if_acmpne 405 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 355)
        { pc := 352, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 405)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr,
      Jvm.JvmVal.isCat2]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc22]
    rfl
  rw [h352 (f' + 12), hd405]
  have hloc10' : Jvm.setLocal locs 12 (.heapRef resAddr) 10 = .ext (.autoCloseable 0) := by
    simp [Jvm.setLocal, hloc10]
  have hloc12' : Jvm.setLocal locs 12 (.heapRef resAddr) 12 = .heapRef resAddr := by
    simp [Jvm.setLocal]
  have h405408 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 3)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 405
        (.nop :: .astore 12 :: .aload 10 :: .invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 405, stack := [.heapRef resAddr], locals := locs, jvmHeap := jh, heap := hp } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 408
        (.invokeinterface "java/lang/AutoCloseable" "close" "()V" ::
          .aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 408, stack := [.ext (.autoCloseable 0)],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc10']
  rw [h405408 (f' + 9)]
  have hClose :
      Jvm.stepInvokeInterfaceGeneric algSwLayer3Hooks
        { pc := 408, stack := [.ext (.autoCloseable 0)],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := hp }
        "java/lang/AutoCloseable" "close" "()V" =
      .inl (some ({ pc := 409, stack := [], locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh, heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } : AlgSwState)) := rfl
  rw [algSw_fastH_invokeinterface algSwLayer3Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f' + 8)
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 408 _ _ _ _ _ _ rfl hClose rfl]
  have h409428 : ∀ f : Nat,
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook (f + 2)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 409
        (.aload 12 :: .goto 428 :: FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 411)
        { pc := 409, stack := [],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } =
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook f
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 428
        (FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 428)
        { pc := 428, stack := [.heapRef resAddr],
          locals := Jvm.setLocal locs 12 (.heapRef resAddr), jvmHeap := jh,
          heap := { hp with closedTraceCount := hp.closedTraceCount + 1 } } := by
    intro f
    dsimp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr, Jvm.stepInstr]
    simp only [Bool.false_eq_true, ↓reduceIte, hloc12']
    rfl
  rw [h409428 (f' + 6), hd428]
  rfl

/-- End-to-end real lifted bytecode verification of `FlatLeanHashLifeAlgorithm.computeGenerationWithStep`
under normal (non-overflow) arena execution for any `n ≤ 29`. -/
private theorem algSw_flat_computeGenerationWithStep_equiv_tail3
    (pId dId tId n : Nat) (hn : n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (flatSt : AlgSwFlatArenaState (algSwRepCells rep) n)
    (hp : AlgSwHeap) (hres : hp.flatResolveRes = some (flatSt.ox, flatSt.oy, flatSt.rootId, flatSt.arena))
    (hfits : hp.flatFitsInInt = true)
    (o5fs : List (String × AlgSwVal)) (o6 o7 : Jvm.HeapObj AlgSwExt) :
    let jh0 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7]
    ∃ resAddr endSt outCells,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp jh0) =
        some (.returned (.heapRef resAddr), endSt) ∧
      algSwExtractCells endSt.jvmHeap (.heapRef resAddr) = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) ∧
      (∃ fs, endSt.jvmHeap.get? resAddr = some (.instance algSwClsFlatCellState fs)) := by
  intro jh0
  -- Destructure hp so `flatResolveRes = some (...)` and `flatFitsInInt = true` are definitional for `jvm_rfl`!
  rcases hp with ⟨prefs0, boxD0, flatRes0, flatFits0, ml, mu, ct, pc0⟩
  dsimp only at hres hfits
  subst hres; subst hfits
  let hp0 : AlgSwHeap :=
    { prefs := prefs0, boxDepth := boxD0,
      flatResolveRes := some (flatSt.ox, flatSt.oy, flatSt.rootId, flatSt.arena),
      flatFitsInInt := true, mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct,
      prunedCaches := pc0 }
  let stF0 := algSwInitState
    [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .heapRef 5)] hp0 jh0
  -- Step 1: Outer FlatLean pc 0 → pc 351 (104 steps → rem = 146, `$2$1` at addr 10)
  have hStep351 := algSw_stepFastWithHandlersN_exists algSwLayer3Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 104 250
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 22, q.2.2.2.locals 10, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      q.2.2.2.jvmHeap.get? 10))
    (146, 351, FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351, 351,
      [.heapRef 8, .heapRef 10, .ext (.coroutineCtx dId)], hp0,
      .ext .suspended, .ext (.autoCloseable 0), algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 11,
      some (.instance algSwClsFlatStep21
        [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
         ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
         ("this$0", .heapRef algSwAddrFlatLeanHashLife)]))
    (by jvm_rfl)
  obtain ⟨rem351, pc351, ins351, st351, hTo351, hProj351⟩ := hStep351
  simp only [Prod.mk.injEq] at hProj351
  obtain ⟨rfl, rfl, rfl, hpc351, hstk351, hhp351, hloc22, hloc10, hstat351, htake351, hlen351, hget10⟩ := hProj351
  have hjh351Eq := algSw_heap_eq_withTail_of_take5 st351.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat351 htake351
  have hdropLen : (st351.jvmHeap.objects.toList.drop 5).length = 6 := by
    rw [List.length_drop, hlen351]
  have htail6 : ∃ a b c d e f, st351.jvmHeap.objects.toList.drop 5 = [a, b, c, d, e, f] := by
    generalize st351.jvmHeap.objects.toList.drop 5 = xs at hdropLen ⊢
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hdropLen
    exact ⟨a, b, c, d, e, f, rfl⟩
  obtain ⟨a, b, c, d, e, f, htailEq⟩ := htail6
  rw [htailEq] at hjh351Eq
  have hfEq : f = .instance algSwClsFlatStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef algSwAddrFlatLeanHashLife)] := by
    rw [hjh351Eq] at hget10
    have hg : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [a, b, c, d, e, f]).get? 10 = some f := rfl
    rw [hg] at hget10; exact Option.some.inj hget10
  subst hfEq
  -- Step 2: Execute `$2$1.invokeSuspend` from pc 0 → pc 99 (77 steps → rem = 300 * n + 173)
  have htoNat : (UInt32.ofNat n).toNat = n := UInt32.toNat_ofNat_of_lt' (by change n < 4294967296; omega)
  let jh21 := algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
    [a, b, c, d, e, .instance algSwClsFlatStep21
      [("label", .i32 0), ("completion", .null), ("arity", .i32 2),
       ("$step", .i32 (UInt32.ofNat n)), ("$cellState", .ext (.cellState rep)),
       ("this$0", .heapRef algSwAddrFlatLeanHashLife)]]
  let st21_0 := algSwInitState [(0, .heapRef 10), (1, .ext .unitObj)] hp0 jh21
  have hFuel21 : 300 * n + 250 = (300 * n + 30 + 143) + 77 := by omega
  have hStep99 := algSw_stepFastWithHandlersN_exists algSwLayer2Hooks
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
    algSwFlatStep21ThrowHook 77 (300 * n + 250)
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
    FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 0, q.2.2.2.locals 2, q.2.2.2.locals 3, q.2.2.2.locals 6,
      q.2.2.2.locals 11, q.2.2.2.locals 12, q.2.2.2.locals 13, q.2.2.2.locals 67,
      q.2.2.2.jvmHeap.statics, q.2.2.2.jvmHeap.get? 11))
    (300 * n + 30 + 143, 99,
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog.drop 99,
      99, [], { hp0 with mutexLocks := ml + 1 },
      .heapRef 10, .ext (.mutex 3), .null, .i32 (UInt32.ofNat n),
      .i32 flatSt.rootId, .heapRef 11, .i32 (UInt32.ofNat 0),
      .i64 (packCoord32 flatSt.ox flatSt.oy), algSwBaseHeap.statics,
      some (.instance algSwClsArena
        [("__arena", .ext (.flatArena flatSt.arena)), ("capacityPow2", .i32 flatCurPow2)]))
    (by jvm_rfl)
  obtain ⟨rem99, pc99, ins99, st99, hTo99, hProj99⟩ := hStep99
  simp only [Prod.mk.injEq] at hProj99
  obtain ⟨rfl, rfl, rfl, hpc99, hstk99, hhp99, hl99_0, hl99_2, hl99_3, hl99_6,
    hl99_11, hl99_12, hl99_13, hl99_67, hstat99, hget11⟩ := hProj99
  -- Step 3: Execute the real lifted loop (pc 99 → pc 490) + epilogue (pc 490 → pc 535)!
  rcases hStepNEq : flatSt.arena.stepOneGenerationN n flatSt.ox flatSt.oy flatSt.rootId with ⟨⟨oxF, oyF, rootF⟩, aF⟩
  have hLoop := algSw_flat_step21_loop n 10 11 n 0 143 flatCurPow2 flatSt.ox flatSt.oy flatSt.rootId flatSt.arena
    st99.locals st99.jvmHeap { hp0 with mutexLocks := ml + 1 } hn (by omega)
    flatSt.hwf flatSt.hid flatSt.hdepth flatSt.hcx flatSt.hcy flatSt.hnoOverflow flatSt.hnoCompact
    hstat99 hget11 hl99_0 hl99_2 hl99_3 hl99_6 hl99_11 hl99_12 hl99_13 hl99_67
  rw [hStepNEq] at hLoop
  dsimp only at hLoop
  obtain ⟨remOut, locsF, jhF, _, hLoopRun, _, hgetArenaF, hf2, hf3, hf11, hf12, hf67⟩ := hLoop
  obtain ⟨endSt21, hEpiRun, hExtract21, ⟨fsRes, hgetRes⟩⟩ :=
    algSw_flat_step21_epilogue 11 remOut flatCurPow2 oxF oyF rootF aF locsF jhF
      { hp0 with mutexLocks := ml + 1 } rfl hgetArenaF hf2 hf3 hf11 hf12 hf67
  have hSt99Eq : st99 =
      { pc := 99, stack := [], locals := st99.locals, jvmHeap := st99.jvmHeap,
        heap := { hp0 with mutexLocks := ml + 1 } } := by
    cases st99; dsimp only at hpc99 hstk99 hhp99; subst hpc99 hstk99 hhp99; rfl
  have hRun21Fast :
      Jvm.runJvmResWithHandlersFast algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * n + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog 0
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 =
      some (.returned (.heapRef jhF.objects.size), endSt21) := by
    rw [hTo99, hSt99Eq, hLoopRun, hEpiRun]
  have hRun21 :
      Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 =
      some (.returned (.heapRef jhF.objects.size), endSt21) := by
    rw [htoNat]
    exact Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hRun21Fast
  -- Step 4: Dispatch BuildersKt.withContext at pc 351 (no throw!) + pc 352 → 428!
  have hReadStep : st351.jvmHeap.readField? (.heapRef 10) "$step" = some (.i32 (UInt32.ofNat n)) := by
    rw [hjh351Eq]; rfl
  have hneN : (algSwClsFlatStep21 == algSwClsNaiveStep2) = false := rfl
  have hneH : (algSwClsFlatStep21 == algSwClsHashLifeStep21) = false := rfl
  have hneL : (algSwClsFlatStep21 == algSwClsLeanHlStep21) = false := rfl
  have hNoThrow351 : algSwFlatStepThrowHook { st351 with pc := 351 }
      (.invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
      none := by
    unfold algSwFlatStepThrowHook
    dsimp only
    rw [hstk351]
    dsimp only
    rw [hget10, hReadStep, hjh351Eq, hhp351]
    simp only [beq_self_eq_true, ↓reduceIte]
    change (match Jvm.runJvmResWithHandlers algSwLayer2Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        algSwFlatStep21ThrowHook (300 * (UInt32.ofNat n).toNat + 250)
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog st21_0 with
      | some (.thrown exVal, eSt) => some (exVal, eSt.jvmHeap, eSt.heap)
      | _ => none) = none
    rw [hRun21]
  have hW := algSw_stepLayer3_withContext_flat { st351 with pc := 351 }
    10 (.ext (.coroutineCtx dId)) (.heapRef 8) [] _ (UInt32.ofNat n) (.heapRef jhF.objects.size) endSt21
    hstk351 hget10 hReadStep (by dsimp only; rw [hjh351Eq, hhp351]; exact hRun21)
  have hDrop351 : FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 351 =
      .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog.drop 352 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog 0
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog stF0 =
      some (.returned (.heapRef jhF.objects.size),
        { pc := 428, stack := [.heapRef jhF.objects.size],
          locals := Jvm.setLocal st351.locals 12 (.heapRef jhF.objects.size),
          jvmHeap := endSt21.jvmHeap,
          heap := { endSt21.heap with closedTraceCount := endSt21.heap.closedTraceCount + 1 } }) := by
    rw [hTo351, hDrop351, algSw_fastH_invokestatic (hnoThrow := hNoThrow351) (hstep := hW) (hpc := rfl)]
    exact algSw_flat_pc352_return 145 (by omega) st351.locals hloc22 hloc10 jhF.objects.size
      endSt21.jvmHeap endSt21.heap
  have hGridSem := (algSw_flatStepOneGenerationN_eq_conwayIterate n flatSt.hwf flatSt.ox flatSt.oy
    flatSt.rootId flatSt.hid flatSt.hdepth flatSt.hcx flatSt.hcy flatSt.hnoOverflow).2.2.2
  rw [hStepNEq] at hGridSem
  dsimp only at hGridSem
  rw [flatSt.hgrid] at hGridSem
  exact ⟨jhF.objects.size, _, Algorithm.hashLifeToGrid (Algorithm.flatState aF oxF oyF rootF),
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hExtract21, hGridSem, ⟨fsRes, hgetRes⟩⟩

/-- **Real Lifted Bytecode End-to-End Theorem (`Configurable → FlatLeanHashLifeAlgorithm`, Normal Path)**:
when `prefs.algorithmChoice = .flatLeanHashLife` and the pattern fits in `FlatHashLifeArena` without
compaction or overflow, executing the real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
bytecode executes `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` → `$2$1.invokeSuspend` →
`n` inlined `stepOneGenerationInto` iterations and returns a `FlatHashLifeCellState` whose grid equals
`conwayIterate n (gridOfCells (algSwRepCells rep))`. -/
theorem algSw_configurable_flatLean_normal_equiv
    (pId dId tId contId n : Nat) (hn : n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep)
    (flatSt : AlgSwFlatArenaState (algSwRepCells rep) n)
    (hp : AlgSwHeap) (hpref : hp.prefs.algorithmChoice = .flatLeanHashLife)
    (hres : hp.flatResolveRes = some (flatSt.ox, flatSt.oy, flatSt.rootId, flatSt.arena))
    (hfits : hp.flatFitsInInt = true) :
    ∃ retVal endSt outCells,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwExtractCells endSt.jvmHeap retVal = some outCells ∧
      gridOfCells outCells = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  rcases hp with ⟨⟨algCh, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14⟩,
    boxD0, flatRes0, flatFits0, ml, mu, ct, pc⟩
  dsimp only at hpref hres hfits
  subst hpref; subst hres; subst hfits
  let hp0 : AlgSwHeap :=
    { prefs :=
        { algorithmChoice := .flatLeanHashLife, darkThemeConfig := f1, disableAGSL := f2,
          disableOpenGL := f3, doNotKeepProcess := f4, enableClipboardWatching := f5,
          completedClipboardWatchingOnboarding := f6, enableWindowShapeClipping := f7,
          synchronizePatternCollectionsOnMeteredNetwork := f8, touchToolConfig := f9,
          stylusToolConfig := f10, mouseToolConfig := f11, currentShapeType := f12,
          roundRectangleConfig := f13, quickAccessSettings := f14 },
      boxDepth := boxD0,
      flatResolveRes := some (flatSt.ox, flatSt.oy, flatSt.rootId, flatSt.arena),
      flatFitsInInt := true, mutexLocks := ml, mutexUnlocks := mu, closedTraceCount := ct,
      prunedCaches := pc }
  let stC0 := algSwInitState
    [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
     (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
    hp0 (algSwMkSystemHeap pId dId tId flatCurPow2)
  -- Step 1: Run ConfigurableGameOfLifeAlgorithm pc 0 → pc 84 (57 steps → rem = 163)
  have hStep84 := algSw_stepFastWithHandlersN_exists algSwTopHooks
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers algSwTopThrowHook 57 220
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
    ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0
    (fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2.pc, q.2.2.2.stack, q.2.2.2.heap,
      q.2.2.2.locals 9, q.2.2.2.jvmHeap.statics,
      q.2.2.2.jvmHeap.objects.toList.take 5, q.2.2.2.jvmHeap.objects.toList.length,
      (q.2.2.2.jvmHeap.get? 5).map fun | .instance c _ => c | _ => ""))
    (163, 84, ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84, 84,
      [.heapRef 5, .i32 (UInt32.ofNat n), .ext (.cellState rep), .heapRef 3], hp0,
      .ext .suspended, algSwBaseHeap.statics,
      (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null []).objects.toList, 8,
      some algSwClsCfgStep1)
    (by jvm_rfl)
  obtain ⟨rem84, pc84, ins84, st84, hTo84, hProj84⟩ := hStep84
  simp only [Prod.mk.injEq] at hProj84
  obtain ⟨rfl, rfl, rfl, hpc84, hstk84, hhp84, hloc9, hstat84, htake84, hlen84, hcls5⟩ := hProj84
  have hjh84Eq := algSw_heap_eq_withTail_of_take5 st84.jvmHeap pId dId tId 0 flatCurPow2 .null
    hstat84 htake84
  have hdropLen : (st84.jvmHeap.objects.toList.drop 5).length = 3 := by
    rw [List.length_drop, hlen84]
  obtain ⟨o5, o6, o7, ho567⟩ := algSw_list_len3_exists _ hdropLen
  rw [ho567] at hjh84Eq
  have ho5Inst : ∃ o5fs, o5 = .instance algSwClsCfgStep1 o5fs := by
    rw [hjh84Eq] at hcls5
    have hg5 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null [o5, o6, o7]).get? 5 = some o5 := rfl
    rw [hg5] at hcls5
    cases o5
    case «instance» c fs =>
      simp only [Option.map_some, Option.some.injEq] at hcls5
      exact ⟨fs, by rw [hcls5]⟩
    all_goals (simp only [Option.map_some, Option.some.injEq] at hcls5; exact absurd hcls5 (by decide))
  obtain ⟨o5fs, rfl⟩ := ho5Inst
  obtain ⟨resAddr, endStFl, outCells, hFlExec, hexOut, hgridOut, ⟨fsRes, hgetRes⟩⟩ :=
    algSw_flat_computeGenerationWithStep_equiv_tail3 pId dId tId n hn flatCurPow2 rep flatSt
      hp0 rfl rfl o5fs o6 o7
  have hConcrete :
      algSwRunConcreteAlg { st84 with pc := 84 } 3
        (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) =
      some (.returned (.heapRef resAddr), endStFl) := by
    unfold algSwRunConcreteAlg
    dsimp only
    rw [hjh84Eq, hhp84]
    have hget3 : (algSwHeapWithTail pId dId tId 0 flatCurPow2 .null
      [.instance algSwClsCfgStep1 o5fs, o6, o7]).get? 3 =
        some (.instance algSwClsFlat
          [("currentCapacityPow2", .i32 flatCurPow2), ("mainArena", .null),
           ("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
           ("mutex", .ext (.mutex 3)), ("initialCapacityPow2", .i32 14),
           ("maxCapacityPow2", .i32 18)]) := rfl
    have hne1 : (algSwClsFlat == algSwClsNaive) = false := rfl
    have hne2 : (algSwClsFlat == algSwClsHashLife) = false := rfl
    have hne3 : (algSwClsFlat == algSwClsLeanHl) = false := rfl
    rw [hget3]
    simp only [hne1, hne2, hne3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    exact hFlExec
  obtain ⟨hStepIf, hNoThrow⟩ := algSw_stepTop_invokeinterface_ret { st84 with pc := 84 } 3
    (.ext (.cellState rep)) (.i32 (UInt32.ofNat n)) (.heapRef 5) [] (.heapRef resAddr) endStFl
    hstk84 hConcrete
  have hDrop84 : ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 84 =
      .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep"
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
      ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog.drop 85 := rfl
  have hExecFast :
      Jvm.runJvmResWithHandlersFast algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog 0
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog stC0 =
      some (.returned (.heapRef resAddr),
        { pc := 166, stack := [.heapRef resAddr], locals := Jvm.setLocal st84.locals 5 (.heapRef resAddr),
          jvmHeap := endStFl.jvmHeap, heap := endStFl.heap }) := by
    rw [hTo84, hDrop84, algSw_fastH_invokeinterface (hnoThrow := hNoThrow) (hstep := hStepIf) (hpc := rfl)]
    exact algSw_cfg_pc85_return 162 (by omega) st84.locals hloc9 (.heapRef resAddr)
      endStFl.jvmHeap endStFl.heap outCells hexOut
  exact ⟨.heapRef resAddr, _, outCells,
    Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl hExecFast, hexOut, hgridOut⟩

/-! ### Part 6: Master Algorithm-Switching Observational Equivalence Theorems -/

private theorem algSw_conwayIterate_add (a b : Nat) (g : Coord → Bool) :
    conwayIterate (a + b) g = conwayIterate b (conwayIterate a g) := by
  induction a generalizing g with
  | zero =>
    simp [conwayIterate]
  | succ k ih =>
    have hsucc : k + 1 + b = (k + b) + 1 := by omega
    rw [hsucc]
    simp only [conwayIterate]
    exact ih (conwayNextGen g)

private theorem algSw_reify_of_extract (jh : Jvm.JvmHeap AlgSwExt) (v : AlgSwVal)
    (outCells : List Coord) (hex : algSwExtractCells jh v = some outCells) :
    ∃ repNext, algSwReifyCellState jh v = some repNext ∧ algSwRepCells repNext = outCells := by
  unfold algSwExtractCells at hex
  cases hreify : algSwReifyCellState jh v with
  | none =>
    rw [hreify] at hex
    simp at hex
  | some repNext =>
    rw [hreify] at hex
    simp only [Option.map_some, Option.some.injEq] at hex
    exact ⟨repNext, rfl, hex⟩

/-- Valid `FlatLeanHashLifeAlgorithm` runtime configuration for stepping `cells` by `n` generations:
either an in-capacity, well-formed `FlatHashLifeArena` (`normal` mode) or an arena-exhaustion
configuration (`overflow` mode, triggering `FlatHashLifeArenaException` and `HashLifeAlgorithm`
fallback via the real bytecode exception handler). -/
def AlgSwFlatConfig (cells : List Coord) (n : Nat) (flatCurPow2 : UInt32) (hp : AlgSwHeap) : Prop :=
  (∃ flatSt : AlgSwFlatArenaState cells n,
    hp.flatResolveRes = some (flatSt.ox, flatSt.oy, flatSt.rootId, flatSt.arena) ∧
    hp.flatFitsInInt = true) ∨
  (hp.flatResolveRes = none ∧ flatCurPow2 = 18)

/-- Valid runtime heap configuration for executing `ConfigurableGameOfLifeAlgorithm` under `choice`. -/
def AlgSwStepConfig (choice : AlgorithmChoice) (cells : List Coord) (n D : Nat)
    (flatCurPow2 : UInt32) (hp : AlgSwHeap) : Prop :=
  hp.prefs.algorithmChoice = algSwPrefOfChoice choice ∧
  hp.boxDepth = D ∧
  (choice = .flatLeanHashLife → AlgSwFlatConfig cells n flatCurPow2 hp)

/-- Unified single-step real-bytecode soundness for `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
across ALL FOUR concrete algorithms (`Naive`, `HashLife`, `LeanHashLife`, and `FlatLeanHashLife` in both
normal arena execution and arena-overflow fallback modes). -/
theorem algSw_configurable_step_equiv
    (choice : AlgorithmChoice) (pId dId tId contId D n : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + n ≤ 29)
    (flatCurPow2 : UInt32) (rep : AlgSwCellStateRep) (hp : AlgSwHeap)
    (hcfg : AlgSwStepConfig choice (algSwRepCells rep) n D flatCurPow2 hp)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D n c) :
    ∃ retVal endSt repNext,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat n)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt) ∧
      algSwReifyCellState endSt.jvmHeap retVal = some repNext ∧
      algSwExtractCells endSt.jvmHeap retVal = some (algSwRepCells repNext) ∧
      gridOfCells (algSwRepCells repNext) = conwayIterate n (gridOfCells (algSwRepCells rep)) := by
  obtain ⟨hpref, hboxD, hflat⟩ := hcfg
  cases choice with
  | naive =>
    have hnLt : n < 2 ^ 30 := by omega
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
      algSw_configurable_naive_equiv pId dId tId contId D n hD5 hD28 hnLt flatCurPow2 rep
        hp.prefs hpref hp rfl hbox
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | hashLife =>
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
      algSw_configurable_hashLife_equiv pId dId tId contId D n hD5 hD28 hdn flatCurPow2 rep
        hp.prefs hpref hp rfl hboxD hbox
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | leanHashLife =>
    obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
      algSw_configurable_leanHashLife_equiv pId dId tId contId D n hD5 hD28 hdn flatCurPow2 rep
        hp.prefs hpref hp rfl hboxD hbox
    obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
    rw [← hcells] at hex hgrid
    exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
  | flatLeanHashLife =>
    rcases hflat rfl with ⟨flatSt, hres, hfits⟩ | ⟨hnone, hpow18⟩
    · obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid⟩ :=
        algSw_configurable_flatLean_normal_equiv pId dId tId contId n (by omega) flatCurPow2 rep
          flatSt hp hpref hres hfits
      obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
      rw [← hcells] at hex hgrid
      exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩
    · subst hpow18
      obtain ⟨retVal, endSt, outCells, hrun, hex, hgrid, _, _⟩ :=
        algSw_configurable_flatLean_overflow_fallback_equiv pId dId tId contId D n hD5 hD28 hdn rep
          hp.prefs hpref hp rfl hboxD hnone hbox
      obtain ⟨repNext, hreify, hcells⟩ := algSw_reify_of_extract endSt.jvmHeap retVal outCells hex
      rw [← hcells] at hex hgrid
      exact ⟨retVal, endSt, repNext, hrun, hreify, hex, hgrid⟩

/-- General-step version of Theorem 1: for EVERY pair `choice₁ choice₂ : AlgorithmChoice`,
EVERY `rep : AlgSwCellStateRep`, and EVERY `step : Nat` (`D + step ≤ 29`), executing the real
lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` bytecode under `choice₁` and
under `choice₂` produces bit-identical next `CellState` grids equal to `conwayIterate step`. -/
theorem algorithmChoice_allFour_step_observational_equiv
    (choice₁ choice₂ : AlgorithmChoice)
    (pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D step : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdn : D + step ≤ 29)
    (flatCurPow2₁ flatCurPow2₂ : UInt32)
    (rep : AlgSwCellStateRep) (hp₁ hp₂ : AlgSwHeap)
    (hcfg₁ : AlgSwStepConfig choice₁ (algSwRepCells rep) step D flatCurPow2₁ hp₁)
    (hcfg₂ : AlgSwStepConfig choice₂ (algSwRepCells rep) step D flatCurPow2₂ hp₂)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c) :
    ∃ retVal₁ endSt₁ outCells₁ retVal₂ endSt₂ outCells₂,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId₁))]
          hp₁ (algSwMkSystemHeap pId₁ dId₁ tId₁ flatCurPow2₁)) =
        some (.returned retVal₁, endSt₁) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId₂))]
          hp₂ (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retVal₂, endSt₂) ∧
      algSwExtractCells endSt₁.jvmHeap retVal₁ = some outCells₁ ∧
      algSwExtractCells endSt₂.jvmHeap retVal₂ = some outCells₂ ∧
      gridOfCells outCells₁ = conwayIterate step (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₂ = conwayIterate step (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₁ = gridOfCells outCells₂ := by
  obtain ⟨rv₁, st₁, rep₁, hrun₁, _, hex₁, hgrid₁⟩ :=
    algSw_configurable_step_equiv choice₁ pId₁ dId₁ tId₁ contId₁ D step hD5 hD28 hdn
      flatCurPow2₁ rep hp₁ hcfg₁ hbox
  obtain ⟨rv₂, st₂, rep₂, hrun₂, _, hex₂, hgrid₂⟩ :=
    algSw_configurable_step_equiv choice₂ pId₂ dId₂ tId₂ contId₂ D step hD5 hD28 hdn
      flatCurPow2₂ rep hp₂ hcfg₂ hbox
  exact ⟨rv₁, st₁, algSwRepCells rep₁, rv₂, st₂, algSwRepCells rep₂,
    hrun₁, hrun₂, hex₁, hex₂, hgrid₁, hgrid₂, hgrid₁.trans hgrid₂.symm⟩

/-- **Target Theorem 1 — Universal 4-Way Algorithm Choice Observational Equivalence**:
For EVERY `choice₁ choice₂ : AlgorithmChoice` (`naive`, `hashLife`, `leanHashLife`,
`flatLeanHashLife`), EVERY finite `CellState` `rep`, and EVERY step exponent `k : Nat` (`2^k`
generations), running the real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
bytecode under `choice₁` produces the bit-identical next `CellState` grid
(`conwayIterate (2 ^ k)`) as running under `choice₂`. -/
theorem algorithmChoice_allFour_observational_equiv
    (choice₁ choice₂ : AlgorithmChoice)
    (pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (flatCurPow2₁ flatCurPow2₂ : UInt32)
    (rep : AlgSwCellStateRep) (hp₁ hp₂ : AlgSwHeap)
    (hcfg₁ : AlgSwStepConfig choice₁ (algSwRepCells rep) (2 ^ k) D flatCurPow2₁ hp₁)
    (hcfg₂ : AlgSwStepConfig choice₂ (algSwRepCells rep) (2 ^ k) D flatCurPow2₂ hp₂)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c) :
    ∃ retVal₁ endSt₁ outCells₁ retVal₂ endSt₂ outCells₂,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₁))]
          hp₁ (algSwMkSystemHeap pId₁ dId₁ tId₁ flatCurPow2₁)) =
        some (.returned retVal₁, endSt₁) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₂))]
          hp₂ (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retVal₂, endSt₂) ∧
      algSwExtractCells endSt₁.jvmHeap retVal₁ = some outCells₁ ∧
      algSwExtractCells endSt₂.jvmHeap retVal₂ = some outCells₂ ∧
      gridOfCells outCells₁ = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₂ = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCells₁ = gridOfCells outCells₂ :=
  algorithmChoice_allFour_step_observational_equiv choice₁ choice₂
    pId₁ dId₁ tId₁ contId₁ pId₂ dId₂ tId₂ contId₂ D (2 ^ k) hD5 hD28 hdk
    flatCurPow2₁ flatCurPow2₂ rep hp₁ hp₂ hcfg₁ hcfg₂ hbox

/-- Multi-step real-bytecode execution trace of `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
allowing arbitrary live switches between any of the 4 algorithms between consecutive steps,
threading the actual reified runtime `CellState` returned by step `i` directly into step `i + 1`. -/
inductive AlgSwSwitchExec (D : Nat) :
    AlgSwCellStateRep → List (AlgorithmChoice × Nat) → AlgSwCellStateRep → Prop where
  | nil (rep : AlgSwCellStateRep) : AlgSwSwitchExec D rep [] rep
  | cons {choice : AlgorithmChoice} {step : Nat} {rest : List (AlgorithmChoice × Nat)}
      {rep repMid repFinal : AlgSwCellStateRep}
      (pId dId tId contId : Nat) (flatCurPow2 : UInt32) (hp : AlgSwHeap)
      (retVal : AlgSwVal) (endSt : AlgSwState)
      (hcfg : AlgSwStepConfig choice (algSwRepCells rep) step D flatCurPow2 hp)
      (hrun : Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat step)), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId flatCurPow2)) =
        some (.returned retVal, endSt))
      (hreify : algSwReifyCellState endSt.jvmHeap retVal = some repMid)
      (htail : AlgSwSwitchExec D repMid rest repFinal) :
      AlgSwSwitchExec D rep ((choice, step) :: rest) repFinal

private theorem algSwInBoxMargin_mono {D m₁ m₂ : Nat} {c : Coord}
    (hle : m₁ ≤ m₂) (h : AlgSwInBoxMargin D m₂ c) : AlgSwInBoxMargin D m₁ c := by
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- Universal soundness of multi-step live-switching bytecode traces: ANY valid real-bytecode
switching execution along `steps` arrives at the exact mathematical `conwayIterate` state. -/
theorem algSwSwitchExec_sound {D : Nat} {rep0 repFinal : AlgSwCellStateRep}
    {steps : List (AlgorithmChoice × Nat)}
    (htr : AlgSwSwitchExec D rep0 steps repFinal)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hsteps : ∀ p ∈ steps, D + p.2 ≤ 29)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((steps.map Prod.snd).sum) c) :
    gridOfCells (algSwRepCells repFinal) =
      conwayIterate ((steps.map Prod.snd).sum) (gridOfCells (algSwRepCells rep0)) := by
  induction htr with
  | nil rep =>
    simp [conwayIterate]
  | @cons choice step rest rep repMid repFinal pId dId tId contId flatCurPow2 hp
      retVal endSt hcfg hrun hreify htail ih =>
    have hstepBound : D + step ≤ 29 := hsteps (choice, step) (by simp)
    have hrestBound : ∀ p ∈ rest, D + p.2 ≤ 29 := fun p hp => hsteps p (by simp [hp])
    have hsumEq : (((choice, step) :: rest).map Prod.snd).sum = step + (rest.map Prod.snd).sum := by
      simp
    have hboxSum : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (step + (rest.map Prod.snd).sum) c := by
      simpa [hsumEq] using hbox
    have hboxStep : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D step c :=
      fun c hc => algSwInBoxMargin_mono (Nat.le_add_right step _) (hboxSum c hc)
    obtain ⟨retVal', endSt', repMid', hrun', hreify', _, hgridMid'⟩ :=
      algSw_configurable_step_equiv choice pId dId tId contId D step hD5 hD28 hstepBound
        flatCurPow2 rep hp hcfg hboxStep
    have hEqRes : some (Jvm.JvmExecOutcome.returned retVal, endSt) =
        some (Jvm.JvmExecOutcome.returned retVal', endSt') := hrun.symm.trans hrun'
    injection hEqRes with hPair
    injection hPair with hOut hStEq
    injection hOut with hRvEq
    subst hRvEq; subst hStEq
    have hRepEq : repMid = repMid' := Option.some.inj (hreify.symm.trans hreify')
    subst hRepEq
    have hboxMid : ∀ c ∈ algSwRepCells repMid, AlgSwInBoxMargin D ((rest.map Prod.snd).sum) c := by
      have hStepNGrid : gridOfCells (Algorithm.stepN step (algSwRepCells rep)) =
          gridOfCells (algSwRepCells repMid) := by
        rw [hgridMid', algSw_stepN_eq_conwayIterate]
      exact algSwInBoxMargin_of_gridEq hStepNGrid (algSwInBoxMargin_stepN hboxSum)
    have hTailGrid := ih hrestBound hboxMid
    rw [hTailGrid, hgridMid', hsumEq, algSw_conwayIterate_add]

private def algSwDefaultHeapFor (choice : AlgorithmChoice) (D : Nat) : AlgSwHeap :=
  { prefs := { algorithmChoice := algSwPrefOfChoice choice },
    boxDepth := D,
    flatResolveRes := none,
    flatFitsInInt := true }

/-- Existence of a real-bytecode multi-step switching execution for ANY finite switching sequence. -/
theorem algSwSwitchExec_exists (D : Nat) (rep0 : AlgSwCellStateRep)
    (steps : List (AlgorithmChoice × Nat))
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hsteps : ∀ p ∈ steps, D + p.2 ≤ 29)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((steps.map Prod.snd).sum) c) :
    ∃ repFinal, AlgSwSwitchExec D rep0 steps repFinal := by
  induction steps generalizing rep0 with
  | nil =>
    exact ⟨rep0, .nil rep0⟩
  | cons hd tl ih =>
    rcases hd with ⟨choice, step⟩
    have hstepBound : D + step ≤ 29 := hsteps (choice, step) (by simp)
    have hrestBound : ∀ p ∈ tl, D + p.2 ≤ 29 := fun p hp => hsteps p (by simp [hp])
    have hsumEq : (((choice, step) :: tl).map Prod.snd).sum = step + (tl.map Prod.snd).sum := by
      simp
    have hboxSum : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D (step + (tl.map Prod.snd).sum) c := by
      simpa [hsumEq] using hbox
    have hboxStep : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D step c :=
      fun c hc => algSwInBoxMargin_mono (Nat.le_add_right step _) (hboxSum c hc)
    let hp := algSwDefaultHeapFor choice D
    have hcfg : AlgSwStepConfig choice (algSwRepCells rep0) step D 18 hp :=
      ⟨rfl, rfl, fun _ => Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨retVal, endSt, repMid, hrun, hreify, _, hgridMid⟩ :=
      algSw_configurable_step_equiv choice 0 0 0 0 D step hD5 hD28 hstepBound 18 rep0 hp hcfg hboxStep
    have hboxMid : ∀ c ∈ algSwRepCells repMid, AlgSwInBoxMargin D ((tl.map Prod.snd).sum) c := by
      have hStepNGrid : gridOfCells (Algorithm.stepN step (algSwRepCells rep0)) =
          gridOfCells (algSwRepCells repMid) := by
        rw [hgridMid, algSw_stepN_eq_conwayIterate]
      exact algSwInBoxMargin_of_gridEq hStepNGrid (algSwInBoxMargin_stepN hboxSum)
    obtain ⟨repFinal, htail⟩ := ih repMid hrestBound hboxMid
    exact ⟨repFinal, .cons 0 0 0 0 18 hp retVal endSt hcfg hrun hreify htail⟩

private theorem algSw_map_snd_zip_of_eq_len {α β : Type} (xs : List α) (ys : List β)
    (hlen : xs.length = ys.length) :
    (xs.zip ys).map Prod.snd = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases ys with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.map_cons, ih bs hlen]

/-- **Target Theorem 2 — Mid-Simulation Live Switching Observational Equivalence**:
For ANY finite sequence of algorithm choices `choices` (arbitrary live switches among `Naive`,
`HashLife`, `LeanHashLife`, `FlatLeanHashLife` between steps), ANY matching step exponents `exps`
($2^{k_i}$ generations per step), and ANY single fixed algorithm `fixedChoice`:
1. EVERY real-bytecode switching execution `AlgSwSwitchExec` along `choices.zip (exps.map (2 ^ ·))`
   reaches `conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0))`;
2. Such switching and fixed-algorithm real-bytecode executions BOTH exist and produce the
   **bit-identical** final `CellState` grid (`gridOfCells (algSwRepCells repSw) =
   gridOfCells (algSwRepCells repFix)`). -/
theorem algorithmSwitch_midSimulation_equiv
    (choices : List AlgorithmChoice) (exps : List Nat) (fixedChoice : AlgorithmChoice)
    (hlen : choices.length = exps.length)
    (D : Nat) (hD5 : 5 ≤ D) (hD28 : D ≤ 28)
    (hexps : ∀ k ∈ exps, D + 2 ^ k ≤ 29)
    (rep0 : AlgSwCellStateRep)
    (hbox : ∀ c ∈ algSwRepCells rep0, AlgSwInBoxMargin D ((exps.map (2 ^ ·)).sum) c) :
    let swSteps := choices.zip (exps.map (2 ^ ·))
    let fixSteps := (List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))
    (∀ repFinal, AlgSwSwitchExec D rep0 swSteps repFinal →
      gridOfCells (algSwRepCells repFinal) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0))) ∧
    (∃ repSw repFix,
      AlgSwSwitchExec D rep0 swSteps repSw ∧
      AlgSwSwitchExec D rep0 fixSteps repFix ∧
      gridOfCells (algSwRepCells repSw) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) ∧
      gridOfCells (algSwRepCells repSw) = gridOfCells (algSwRepCells repFix)) := by
  dsimp only
  have hSndSw : (choices.zip (exps.map (2 ^ ·))).map Prod.snd = exps.map (2 ^ ·) :=
    algSw_map_snd_zip_of_eq_len choices (exps.map (2 ^ ·)) (by simp [hlen])
  have hSndFix : ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))).map Prod.snd =
      exps.map (2 ^ ·) :=
    algSw_map_snd_zip_of_eq_len (List.replicate exps.length fixedChoice) (exps.map (2 ^ ·)) (by simp)
  have hBoundSw : ∀ p ∈ choices.zip (exps.map (2 ^ ·)), D + p.2 ≤ 29 := by
    intro p hp
    have hmem : p.2 ∈ (choices.zip (exps.map (2 ^ ·))).map Prod.snd :=
      List.mem_map_of_mem (f := Prod.snd) hp
    rw [hSndSw, List.mem_map] at hmem
    obtain ⟨k, hk, hkEq⟩ := hmem
    rw [← hkEq]
    exact hexps k hk
  have hBoundFix : ∀ p ∈ (List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·)),
      D + p.2 ≤ 29 := by
    intro p hp
    have hmem : p.2 ∈ ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·))).map Prod.snd :=
      List.mem_map_of_mem (f := Prod.snd) hp
    rw [hSndFix, List.mem_map] at hmem
    obtain ⟨k, hk, hkEq⟩ := hmem
    rw [← hkEq]
    exact hexps k hk
  have hSoundSw : ∀ repFinal, AlgSwSwitchExec D rep0 (choices.zip (exps.map (2 ^ ·))) repFinal →
      gridOfCells (algSwRepCells repFinal) =
        conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) := by
    intro repFinal htr
    have h := algSwSwitchExec_sound htr hD5 hD28 hBoundSw (by rwa [hSndSw])
    rwa [hSndSw] at h
  obtain ⟨repSw, htrSw⟩ := algSwSwitchExec_exists D rep0 (choices.zip (exps.map (2 ^ ·)))
    hD5 hD28 hBoundSw (by rwa [hSndSw])
  obtain ⟨repFix, htrFix⟩ := algSwSwitchExec_exists D rep0
    ((List.replicate exps.length fixedChoice).zip (exps.map (2 ^ ·)))
    hD5 hD28 hBoundFix (by rwa [hSndFix])
  have hGridSw := hSoundSw repSw htrSw
  have hGridFix : gridOfCells (algSwRepCells repFix) =
      conwayIterate ((exps.map (2 ^ ·)).sum) (gridOfCells (algSwRepCells rep0)) := by
    have h := algSwSwitchExec_sound htrFix hD5 hD28 hBoundFix (by rwa [hSndFix])
    rwa [hSndFix] at h
  exact ⟨hSoundSw, ⟨repSw, repFix, htrSw, htrFix, hGridSw, hGridSw.trans hGridFix.symm⟩⟩

/-- **Target Theorem 3 — Arena-Overflow Fallback Observational Equivalence**:
When `FlatLeanHashLifeAlgorithm` exhausts its arena at max capacity (`currentCapacityPow2 = 18`,
`flatResolveRes = none`):
1. Real lifted `FlatLeanHashLifeAlgorithm.computeGenerationWithStep` throws
   `FlatHashLifeArenaException`, resets `mainArena = null` and `currentCapacityPow2 = 14`, unlocks
   the mutex, and closes the trace;
2. Real lifted `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` +
   `ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers` catches the exception,
   seamlessly falls back to real lifted `HashLifeAlgorithm.computeGenerationWithStep`, preserves
   `mainArena = null` and `currentCapacityPow2 = 14`, and produces `conwayIterate (2 ^ k)`;
3. For EVERY `otherChoice : AlgorithmChoice` (and any valid heap `hpOther`), the fallback output
   is **bit-identical** to running `otherChoice` — proving arena-overflow fallback is observationally
   invisible to the user. -/
theorem flatLean_arenaOverflow_fallback_observational_equiv
    (pId dId tId contId D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (rep : AlgSwCellStateRep)
    (prefs : LoadedPreferencesModel) (hpref : prefs.algorithmChoice = .flatLeanHashLife)
    (hp : AlgSwHeap) (hprefs : hp.prefs = prefs) (hboxD : hp.boxDepth = D)
    (hnone : hp.flatResolveRes = none)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c)
    (otherChoice : AlgorithmChoice) (pId₂ dId₂ tId₂ contId₂ : Nat)
    (flatCurPow2₂ : UInt32) (hpOther : AlgSwHeap)
    (hcfgOther : AlgSwStepConfig otherChoice (algSwRepCells rep) (2 ^ k) D flatCurPow2₂ hpOther)
    (o5 o6 o7 : Jvm.HeapObj AlgSwExt) :
    (∃ exAddr endStThrow,
      Jvm.runJvmResWithHandlers algSwLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        algSwFlatStepThrowHook 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrFlatLeanHashLife), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hp (algSwHeapWithTail pId dId tId 0 18 .null [o5, o6, o7])) =
        some (.thrown (.heapRef exAddr), endStThrow) ∧
      endStThrow.jvmHeap.get? exAddr = some (.instance algSwClsFlatEx
        [("message", .str "Failed to fit pattern into FlatHashLifeArena at maximum capacity (18)")]) ∧
      endStThrow.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endStThrow.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      endStThrow.heap.mutexLocks = hp.mutexLocks + 1 ∧
      endStThrow.heap.mutexUnlocks = hp.mutexUnlocks + 1 ∧
      endStThrow.heap.closedTraceCount = hp.closedTraceCount + 1) ∧
    (∃ retValFb endStFb outCellsFb retValOther endStOther outCellsOther,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hp (algSwMkSystemHeap pId dId tId 18)) =
        some (.returned retValFb, endStFb) ∧
      algSwExtractCells endStFb.jvmHeap retValFb = some outCellsFb ∧
      endStFb.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "mainArena" = some .null ∧
      endStFb.jvmHeap.readField? (.heapRef algSwAddrFlatLeanHashLife) "currentCapacityPow2" = some (.i32 14) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId₂))]
          hpOther (algSwMkSystemHeap pId₂ dId₂ tId₂ flatCurPow2₂)) =
        some (.returned retValOther, endStOther) ∧
      algSwExtractCells endStOther.jvmHeap retValOther = some outCellsOther ∧
      gridOfCells outCellsFb = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outCellsFb = gridOfCells outCellsOther) := by
  have hThrow := algSw_flatLean_overflow_throws pId dId tId contId (2 ^ k) rep hp hnone o5 o6 o7
  obtain ⟨retValFb, endStFb, outCellsFb, hrunFb, hexFb, hgridFb, hmaFb, hcapFb⟩ :=
    algSw_configurable_flatLean_overflow_fallback_equiv pId dId tId contId D (2 ^ k)
      hD5 hD28 hdk rep prefs hpref hp hprefs hboxD hnone hbox
  obtain ⟨retValOther, endStOther, repOther, hrunOther, _, hexOther, hgridOther⟩ :=
    algSw_configurable_step_equiv otherChoice pId₂ dId₂ tId₂ contId₂ D (2 ^ k)
      hD5 hD28 hdk flatCurPow2₂ rep hpOther hcfgOther hbox
  refine ⟨hThrow, retValFb, endStFb, outCellsFb, retValOther, endStOther, algSwRepCells repOther,
    hrunFb, hexFb, hmaFb, hcapFb, hrunOther, hexOther, hgridFb, hgridFb.trans hgridOther.symm⟩

/-- **Target Theorem 4 — Preferences-Driven Switch Closure**:
Composing `Preferences.Model.setAlgorithmChoice` (and `setAlgorithmChoice_isolates`) with real
lifted `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` and
`ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`:
updating `AlgorithmTypeModel` in `LoadedPreferencesModel` to `newChoice`:
1. Isolates the update to `algorithmChoice` (all 14 other preference fields remain unchanged);
2. Switches the active backing algorithm returned by real lifted `getCurrentAlgorithm` from
   `algSwAddrOfChoice (algSwChoiceOfPref prefs.algorithmChoice)` to
   `algSwAddrOfChoice (algSwChoiceOfPref newChoice)`;
3. Preserves exact Conway B3/S23 simulation semantics: running real lifted
   `computeGenerationWithStep` before and after the preference change produces bit-identical
   `conwayIterate (2 ^ k)` grids. -/
theorem preferences_algorithmSwitch_preserves_simulation_semantics
    (prefs : LoadedPreferencesModel) (newChoice : AlgorithmTypeModel)
    (pId dId tId contId D k : Nat)
    (hD5 : 5 ≤ D) (hD28 : D ≤ 28) (hdk : D + 2 ^ k ≤ 29)
    (flatCurPow2Before flatCurPow2After : UInt32)
    (rep : AlgSwCellStateRep) (hpBefore hpAfter : AlgSwHeap)
    (hprefsBefore : hpBefore.prefs = prefs)
    (hprefsAfter : hpAfter.prefs = setAlgorithmChoice prefs newChoice)
    (hboxDBefore : hpBefore.boxDepth = D)
    (hboxDAfter : hpAfter.boxDepth = D)
    (hflatBefore : algSwChoiceOfPref prefs.algorithmChoice = .flatLeanHashLife →
      AlgSwFlatConfig (algSwRepCells rep) (2 ^ k) flatCurPow2Before hpBefore)
    (hflatAfter : algSwChoiceOfPref newChoice = .flatLeanHashLife →
      AlgSwFlatConfig (algSwRepCells rep) (2 ^ k) flatCurPow2After hpAfter)
    (hbox : ∀ c ∈ algSwRepCells rep, AlgSwInBoxMargin D (2 ^ k) c) :
    let prefs' := setAlgorithmChoice prefs newChoice
    -- 1. Preference field isolation
    (prefs'.algorithmChoice = newChoice ∧
      prefs'.darkThemeConfig = prefs.darkThemeConfig ∧
      prefs'.disableAGSL = prefs.disableAGSL ∧
      prefs'.disableOpenGL = prefs.disableOpenGL ∧
      prefs'.doNotKeepProcess = prefs.doNotKeepProcess ∧
      prefs'.enableClipboardWatching = prefs.enableClipboardWatching ∧
      prefs'.completedClipboardWatchingOnboarding = prefs.completedClipboardWatchingOnboarding ∧
      prefs'.enableWindowShapeClipping = prefs.enableWindowShapeClipping ∧
      prefs'.synchronizePatternCollectionsOnMeteredNetwork = prefs.synchronizePatternCollectionsOnMeteredNetwork ∧
      prefs'.touchToolConfig = prefs.touchToolConfig ∧
      prefs'.stylusToolConfig = prefs.stylusToolConfig ∧
      prefs'.mouseToolConfig = prefs.mouseToolConfig ∧
      prefs'.currentShapeType = prefs.currentShapeType ∧
      prefs'.roundRectangleConfig = prefs.roundRectangleConfig ∧
      prefs'.quickAccessSettings = prefs.quickAccessSettings) ∧
    -- 2. Real lifted `getCurrentAlgorithm` switches active algorithm address
    (∃ resBefore stGetBefore resAfter stGetAfter,
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hpBefore
          (algSwMkSystemHeap pId dId tId flatCurPow2Before)) = some (resBefore, stGetBefore) ∧
      stGetBefore.jvmHeap.readField? resBefore "value" =
        some (.heapRef (algSwAddrOfChoice (algSwChoiceOfPref prefs.algorithmChoice))) ∧
      Jvm.runJvmRes algSwBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (algSwInitState [(0, .heapRef algSwAddrConfigurable)] hpAfter
          (algSwMkSystemHeap pId dId tId flatCurPow2After)) = some (resAfter, stGetAfter) ∧
      stGetAfter.jvmHeap.readField? resAfter "value" =
        some (.heapRef (algSwAddrOfChoice (algSwChoiceOfPref newChoice)))) ∧
    -- 3. Real lifted `computeGenerationWithStep` preserves bit-identical simulation semantics
    (∃ retBefore stBefore outBefore retAfter stAfter outAfter,
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hpBefore (algSwMkSystemHeap pId dId tId flatCurPow2Before)) =
        some (.returned retBefore, stBefore) ∧
      Jvm.runJvmResWithHandlers algSwTopHooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        algSwTopThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (algSwInitState
          [(0, .heapRef algSwAddrConfigurable), (1, .ext (.cellState rep)),
           (2, .i32 (UInt32.ofNat (2 ^ k))), (3, .ext (.continuation contId))]
          hpAfter (algSwMkSystemHeap pId dId tId flatCurPow2After)) =
        some (.returned retAfter, stAfter) ∧
      algSwExtractCells stBefore.jvmHeap retBefore = some outBefore ∧
      algSwExtractCells stAfter.jvmHeap retAfter = some outAfter ∧
      gridOfCells outBefore = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outAfter = conwayIterate (2 ^ k) (gridOfCells (algSwRepCells rep)) ∧
      gridOfCells outBefore = gridOfCells outAfter) := by
  dsimp only
  have hIso := setAlgorithmChoice_isolates prefs newChoice
  obtain ⟨resBefore, stGetBefore, hGetBefore, hValBefore⟩ :=
    algSw_getCurrentAlgorithm_equiv pId dId tId flatCurPow2Before prefs hpBefore hprefsBefore
  obtain ⟨resAfter, stGetAfter, hGetAfter, hValAfter⟩ :=
    algSw_getCurrentAlgorithm_equiv pId dId tId flatCurPow2After
      (setAlgorithmChoice prefs newChoice) hpAfter hprefsAfter
  have hcfgBefore : AlgSwStepConfig (algSwChoiceOfPref prefs.algorithmChoice)
      (algSwRepCells rep) (2 ^ k) D flatCurPow2Before hpBefore :=
    ⟨by rw [hprefsBefore, algSwPrefOfChoice_choiceOfPref], hboxDBefore, hflatBefore⟩
  have hcfgAfter : AlgSwStepConfig (algSwChoiceOfPref newChoice)
      (algSwRepCells rep) (2 ^ k) D flatCurPow2After hpAfter :=
    ⟨by rw [hprefsAfter, algSwPrefOfChoice_choiceOfPref]; rfl, hboxDAfter, hflatAfter⟩
  have hSim := algorithmChoice_allFour_observational_equiv
    (algSwChoiceOfPref prefs.algorithmChoice) (algSwChoiceOfPref newChoice)
    pId dId tId contId pId dId tId contId D k hD5 hD28 hdk
    flatCurPow2Before flatCurPow2After rep hpBefore hpAfter hcfgBefore hcfgAfter hbox
  exact ⟨hIso, ⟨resBefore, stGetBefore, resAfter, stGetAfter,
    hGetBefore, hValBefore, hGetAfter, hValAfter⟩, hSim⟩

end Algorithm.KotlinJvmVerification

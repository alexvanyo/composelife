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
import AlgorithmDefs
import theorems.HashLifeEquivalenceTheorems
import theorems.MacroCellEngineTheorems
import theorems.FlatHashLifeTheorems
import proofs.GridEquivalenceProofs
import proofs.SemanticModelProofs
import proofs.FlatArenaBasics
import proofs.FlatArenaInit
import proofs.FlatArenaConvert
import proofs.FlatArenaStep
import proofs.KotlinJvmEquiv.AlgorithmContracts
import proofs.KotlinJvmEquiv.BridgeHookUtil
import proofs.KotlinJvmEquiv.HashLifeBridgeInductive
import proofs.KotlinJvmEquiv.FlatHashLifeBridge
import proofs.KotlinJvmEquiv.NaiveAlgorithm
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# Verified Bridge Helpers for Algorithm-Switching Observational Equivalence

Provides foundational, zero-oracle bridges composed into `AlgorithmSwitchingEquiv.lean`:
1. **Faithful `toHashLifeCellState` Model & Bridge (`algSwToHashLifeModel`)**: computes exact
   `(minX, minY)` bounding-box offset and `Algorithm.minimumMacroCellLevel span` (matching real
   lifted `HashLifeCellStateKt_toHashLifeCellState_prog` via `HashLifeBridgeInductive.lean`'s
   `hashLifeCellState_toHashLife_nonEmpty_forall_equiv`, with no ghost `boxDepth` parameter).
2. **Real `initEmptyNodes`-Initialized `FlatHashLifeArena` (`algSwFreshFlatArena`)**: produces a
   verified `ArenaWF` arena with `l4Count = 1`, `cellCount = 56`, `overflow = 0` via
   `Algorithm.flat_initEmptyNodes_wf`.
3. **Executable DAG Interning & Quadtree Import (`algSwDagIntern`, `algSwBuildQuadtree`)**:
   implements `FlatHashLifeCellStateKt.buildQuadtreeBottomUp` and `internMacroCellDag` directly
   from the input cells via `Algorithm.cellsToMacroCell`, `importLevel4Root`, and
   `importMacroCellNode`, proving `Algorithm.DagIntern`, `ArenaWF`, exact `gridOfCells`
   preservation, and direct composition with `FlatHashLifeBridge.lean`'s
   `flat_buildQuadtreeBottomUp_inductive_equiv`.
4. **Exact `rootFitsInIntRange` Sufficiency (`algSw_rootFitsInIntRange_of_bound`)**: proves
   `arena.rootFitsInIntRange rootId ox oy = true` for every well-formed flat state within the
   `depth ≤ 29` and `windowCenter ∈ [-2^30, 2^30]^2` invariant.
5. **Constructive Normal-Mode `FlatHashLifeArena` Witnesses**: constructively inhabits
   well-formed, non-overflowing, non-compacting `FlatHashLifeArena` states for empty patterns
   (any `n ≤ 24` in a `2^14` arena) and concrete non-empty oscillating patterns (blinker) via
   real `initEmptyNodes` + `algSwBuildQuadtree`.
6. **Speed-of-Light Live-Cell Cardinality Bound (`algSw_nodup_length_le_of_gridEq_stepN`)**: proves
   `xs.length ≤ cells.length * (2 * t + 1) ^ 2` and `Nodup` preservation for
   `naiveNextGenerationModel`, enabling direct composition with `NaiveAlgorithm.lean`'s
   `naiveAlgo_computeNextGeneration_equiv`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel
open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract

set_option maxRecDepth 8000

/-! ### Section 1: Box-Margin & Arithmetic Helpers -/

/-- Coordinate `c` stays at least `margin` cells inside the centered `2^D × 2^D` square
`[-2^(D-1), 2^(D-1)) × [-2^(D-1), 2^(D-1))`, guaranteeing `margin` generations of Conway's
Game of Life stay inside the same centered box and well inside `Int32` bounds. -/
def AlgSwInBoxMargin (D margin : Nat) (c : Coord) : Prop :=
  -(2 ^ (D - 1) : Int) + (margin : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) - (margin : Int) ∧
  -(2 ^ (D - 1) : Int) + (margin : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) - (margin : Int)

private theorem abh_pow2_le_of_le {a b : Nat} (h : a ≤ b) :
    (2 : Int) ^ a ≤ (2 : Int) ^ b := by
  exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) h

private theorem abh_int32_ofInt_toInt {x : Int}
    (hlo : -2147483648 ≤ x) (hhi : x ≤ 2147483647) :
    (Int32.ofInt x).toInt = x := by
  rw [Int32.toInt_ofInt]
  unfold Int.bmod Int32.size
  dsimp only
  omega

private theorem abh_gridOfCells_eq_iff_mem (a b : List Coord) :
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

private theorem abh_emptyNode_WFd (D : Nat) (hD4 : 4 ≤ D) :
    Algorithm.WFd (Algorithm.emptyNode D) D := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 4 := ⟨D - 4, by omega⟩
  clear hD4
  induction k with
  | zero => rfl
  | succ m ih =>
    change Algorithm.WFd (Algorithm.makeCellNode (Algorithm.emptyNode (m + 4))
      (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4))) (m + 5)
    exact Algorithm.WFd_makeCellNode ih ih ih ih

private theorem abh_emptyNode_HashOK (D : Nat) (hD4 : 4 ≤ D) :
    Algorithm.HashOK (Algorithm.emptyNode D) := by
  obtain ⟨k, rfl⟩ : ∃ k, D = k + 4 := ⟨D - 4, by omega⟩
  clear hD4
  induction k with
  | zero => rfl
  | succ m ih =>
    change Algorithm.HashOK (Algorithm.makeCellNode (Algorithm.emptyNode (m + 4))
      (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)) (Algorithm.emptyNode (m + 4)))
    exact ⟨rfl, ih, ih, ih, ih⟩

private theorem abh_cellAt_emptyNode (D : Nat) (hD4 : 4 ≤ D) (x y : Int) :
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

/-! ### Section 2: Faithful `toHashLifeCellState` Model & Bridge (`HashLifeBridgeInductive`) -/

/-- Exact minimum fold over a non-empty list of integer coordinates. -/
def algSwMinInt (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs => algSwMinInt (min acc x) xs

/-- Exact maximum fold over a non-empty list of integer coordinates. -/
def algSwMaxInt (acc : Int) : List Int → Int
  | [] => acc
  | x :: xs => algSwMaxInt (max acc x) xs

private theorem abh_minInt_le_acc (acc : Int) (xs : List Int) :
    algSwMinInt acc xs ≤ acc := by
  induction xs generalizing acc with
  | nil => exact Int.le_refl _
  | cons x rest ih =>
    exact Int.le_trans (ih (min acc x)) (Int.min_le_left acc x)

private theorem abh_minInt_le_mem (acc : Int) (xs : List Int) :
    ∀ x ∈ xs, algSwMinInt acc xs ≤ x := by
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons y rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Int.le_trans (abh_minInt_le_acc (min acc x) rest) (Int.min_le_right acc x)
    · exact ih (min acc y) x hmem

private theorem abh_le_minInt (lo acc : Int) (xs : List Int)
    (hacc : lo ≤ acc) (hxs : ∀ x ∈ xs, lo ≤ x) :
    lo ≤ algSwMinInt acc xs := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons y rest ih =>
    apply ih (min acc y)
    · exact Int.le_min.mpr ⟨hacc, hxs y (List.mem_cons_self ..)⟩
    · intro x hx; exact hxs x (List.mem_cons_of_mem y hx)

private theorem abh_acc_le_maxInt (acc : Int) (xs : List Int) :
    acc ≤ algSwMaxInt acc xs := by
  induction xs generalizing acc with
  | nil => exact Int.le_refl _
  | cons x rest ih =>
    exact Int.le_trans (Int.le_max_left acc x) (ih (max acc x))

private theorem abh_mem_le_maxInt (acc : Int) (xs : List Int) :
    ∀ x ∈ xs, x ≤ algSwMaxInt acc xs := by
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons y rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Int.le_trans (Int.le_max_right acc x) (abh_acc_le_maxInt (max acc x) rest)
    · exact ih (max acc y) x hmem

private theorem abh_maxInt_lt (hi acc : Int) (xs : List Int)
    (hacc : acc < hi) (hxs : ∀ x ∈ xs, x < hi) :
    algSwMaxInt acc xs < hi := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons y rest ih =>
    apply ih (max acc y)
    · exact Int.max_lt.mpr ⟨hacc, hxs y (List.mem_cons_self ..)⟩
    · intro x hx; exact hxs x (List.mem_cons_of_mem y hx)

private theorem abh_u32_slt_iff_i32_lt (a b : Int32) :
    a.toUInt32.toBitVec.slt b.toUInt32.toBitVec = decide (a.toInt < b.toInt) := by
  rw [BitVec.slt_eq_decide]
  rfl

private theorem abh_hlMinU32_eq_minInt (acc : Int) (xs : List Int)
    (hacc : -2147483648 ≤ acc ∧ acc ≤ 2147483647)
    (hxs : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    hlMinU32 (Int32.ofInt acc).toUInt32 (xs.map fun x => (Int32.ofInt x).toUInt32) =
      (Int32.ofInt (algSwMinInt acc xs)).toUInt32 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, hlMinU32, algSwMinInt]
    have hy := hxs y (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, -2147483648 ≤ x ∧ x ≤ 2147483647 :=
      fun x hx => hxs x (List.mem_cons_of_mem y hx)
    rw [abh_u32_slt_iff_i32_lt (Int32.ofInt y) (Int32.ofInt acc),
      abh_int32_ofInt_toInt hy.1 hy.2, abh_int32_ofInt_toInt hacc.1 hacc.2]
    by_cases hlt : y < acc
    · simp only [hlt, decide_true, ↓reduceIte]
      have hmin : min acc y = y := Int.min_eq_right (by omega)
      rw [hmin]
      exact ih y hy hrest
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmin : min acc y = acc := Int.min_eq_left (by omega)
      rw [hmin]
      exact ih acc hacc hrest

private theorem abh_hlMaxU32_eq_maxInt (acc : Int) (xs : List Int)
    (hacc : -2147483648 ≤ acc ∧ acc ≤ 2147483647)
    (hxs : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    hlMaxU32 (Int32.ofInt acc).toUInt32 (xs.map fun x => (Int32.ofInt x).toUInt32) =
      (Int32.ofInt (algSwMaxInt acc xs)).toUInt32 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons y rest ih =>
    simp only [List.map_cons, hlMaxU32, algSwMaxInt]
    have hy := hxs y (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, -2147483648 ≤ x ∧ x ≤ 2147483647 :=
      fun x hx => hxs x (List.mem_cons_of_mem y hx)
    rw [abh_u32_slt_iff_i32_lt (Int32.ofInt acc) (Int32.ofInt y),
      abh_int32_ofInt_toInt hacc.1 hacc.2, abh_int32_ofInt_toInt hy.1 hy.2]
    by_cases hlt : acc < y
    · simp only [hlt, decide_true, ↓reduceIte]
      have hmax : max acc y = y := Int.max_eq_right (by omega)
      rw [hmax]
      exact ih y hy hrest
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmax : max acc y = acc := Int.max_eq_left (by omega)
      rw [hmax]
      exact ih acc hacc hrest

/-- Faithful Lean model of `HashLifeCellStateKt.toHashLifeCellState(cellState)` with NO ghost
`boxDepth` parameter: computes exact `(minX, minY)` bounding-box offset and
`Algorithm.minimumMacroCellLevel span`, matching `HashLifeCellState.kt:26-52` and
`HashLifeCellStateKt_toHashLifeCellState_prog`. -/
def algSwToHashLifeModel (cells : List Coord) : Algorithm.HashLifeStepState :=
  match cells with
  | [] =>
    { offsetX := 0, offsetY := 0, macroCell := Algorithm.emptyNode 4 }
  | c0 :: cs =>
    let minX := algSwMinInt c0.1 (cs.map Prod.fst)
    let maxX := algSwMaxInt c0.1 (cs.map Prod.fst)
    let minY := algSwMinInt c0.2 (cs.map Prod.snd)
    let maxY := algSwMaxInt c0.2 (cs.map Prod.snd)
    let spanX : Int := maxX + 1 - minX
    let spanY : Int := maxY + 1 - minY
    let span : UInt32 := UInt32.ofNat (max spanX spanY).toNat
    let lv : Nat := (Algorithm.minimumMacroCellLevel span).toNat
    let mc := (c0 :: cs).foldl
      (fun m c => Algorithm.macroCellWithCell m
        (Int32.ofInt (c.1 - minX)) (Int32.ofInt (c.2 - minY)) true)
      (Algorithm.emptyNode lv)
    { offsetX := Int32.ofInt minX
      offsetY := Int32.ofInt minY
      macroCell := mc }

private theorem abh_minMacroLevel_le {span : UInt32} {D : Nat}
    (hD4 : 4 ≤ D) (hle : span.toNat ≤ 2 ^ D) :
    4 ≤ (Algorithm.minimumMacroCellLevel span).toNat ∧
    (Algorithm.minimumMacroCellLevel span).toNat ≤ D ∧
    span.toNat ≤ 2 ^ (Algorithm.minimumMacroCellLevel span).toNat := by
  obtain ⟨h4, hcov, hor⟩ := Algorithm.minimumMacroCellLevel_correct span
  refine ⟨h4, ?_, hcov⟩
  rcases hor with hEq4 | hGt
  · omega
  · by_cases hleD : (Algorithm.minimumMacroCellLevel span).toNat ≤ D
    · exact hleD
    · have hDle : D ≤ (Algorithm.minimumMacroCellLevel span).toNat - 1 := by omega
      have hpow : 2 ^ D ≤ 2 ^ ((Algorithm.minimumMacroCellLevel span).toNat - 1) :=
        Nat.pow_le_pow_right (by omega) hDle
      omega

private theorem abh_foldl_macroCellWithCell_offset {lv : Nat} (hlv4 : 4 ≤ lv) (hlv28 : lv ≤ 28)
    (minX minY : Int) :
    ∀ (xs : List Coord) (m : Algorithm.MacroCell),
      Algorithm.WFd m lv → Algorithm.HashOK m →
      (∀ c ∈ xs, 0 ≤ c.1 - minX ∧ c.1 - minX < (2 : Int) ^ lv ∧
                 0 ≤ c.2 - minY ∧ c.2 - minY < (2 : Int) ^ lv) →
      let res := xs.foldl
        (fun acc c => Algorithm.macroCellWithCell acc
          (Int32.ofInt (c.1 - minX)) (Int32.ofInt (c.2 - minY)) true) m
      Algorithm.WFd res lv ∧ Algorithm.HashOK res ∧
      ∀ x y : Int, Algorithm.cellAt res x y =
        (Algorithm.cellAt m x y || xs.contains (x + minX, y + minY)) := by
  intro xs
  induction xs with
  | nil =>
    intro m hm hok _
    exact ⟨hm, hok, fun x y => by simp⟩
  | cons c rest ih =>
    intro m hm hok hbounds
    simp only [List.foldl_cons]
    have hc := hbounds c (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, 0 ≤ p.1 - minX ∧ p.1 - minX < (2 : Int) ^ lv ∧
                             0 ≤ p.2 - minY ∧ p.2 - minY < (2 : Int) ^ lv :=
      fun p hp => hbounds p (List.mem_cons_of_mem c hp)
    have hpowLe : (2 : Int) ^ lv ≤ (2 : Int) ^ 28 := abh_pow2_le_of_le hlv28
    have h28 : (2 : Int) ^ 28 = 268435456 := by decide
    have hcx : (Int32.ofInt (c.1 - minX)).toInt = c.1 - minX :=
      abh_int32_ofInt_toInt (by omega) (by omega)
    have hcy : (Int32.ofInt (c.2 - minY)).toInt = c.2 - minY :=
      abh_int32_ofInt_toInt (by omega) (by omega)
    have hstep := Algorithm.macroCellWithCell_correct hm (by omega) hok
      (Int32.ofInt (c.1 - minX)) (Int32.ofInt (c.2 - minY)) true
    obtain ⟨hwf', hok', hcell'⟩ := ih _ hstep.1 hstep.2.1 hrest
    refine ⟨hwf', hok', fun x y => ?_⟩
    have hin : 0 ≤ (Int32.ofInt (c.1 - minX)).toInt ∧
        (Int32.ofInt (c.1 - minX)).toInt < (2 : Int) ^ lv ∧
        0 ≤ (Int32.ofInt (c.2 - minY)).toInt ∧
        (Int32.ofInt (c.2 - minY)).toInt < (2 : Int) ^ lv := by
      rw [hcx, hcy]; exact hc
    have hcellStep :
        Algorithm.cellAt
          (Algorithm.macroCellWithCell m (Int32.ofInt (c.1 - minX)) (Int32.ofInt (c.2 - minY)) true) x y =
        if x = c.1 - minX ∧ y = c.2 - minY then true else Algorithm.cellAt m x y := by
      rw [hstep.2.2 x y]
      split
      · simp only [hcx, hcy]
      · exact absurd hin ‹_›
    rw [hcell' x y, hcellStep, List.contains_cons]
    by_cases hxy : x = c.1 - minX ∧ y = c.2 - minY
    · have hpair : (x + minX, y + minY) = c := by
        rcases c with ⟨cx, cy⟩
        rcases hxy with ⟨rfl, rfl⟩
        ext <;> omega
      rw [hpair]; simp [hxy]
    · have hpair : (x + minX, y + minY) ≠ c := by
        intro heq
        apply hxy
        have h1 : x + minX = c.1 := congrArg Prod.fst heq
        have h2 : y + minY = c.2 := congrArg Prod.snd heq
        exact ⟨by omega, by omega⟩
      rw [beq_false_of_ne hpair]; simp [hxy]

/-- Correctness of `algSwToHashLifeModel` for ANY finite coordinate list inside
`[-2^(D-1), 2^(D-1))^2` (`4 ≤ D ≤ 28`): exact well-formedness, `4 ≤ depth ≤ D`,
`HashOK`, `windowCenter ∈ [-2^30, 2^30]^2`, and exact `gridOfCells` preservation. -/
theorem algSwToHashLifeModel_correct {D : Nat} (hD4 : 4 ≤ D) (hD28 : D ≤ 28)
    (cells : List Coord)
    (hbounds : ∀ c ∈ cells, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                            -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int)) :
    let st := algSwToHashLifeModel cells
    4 ≤ st.macroCell.depth ∧
    st.macroCell.depth ≤ D ∧
    Algorithm.WFd st.macroCell st.macroCell.depth ∧
    Algorithm.isWellFormed st.macroCell ∧
    Algorithm.HashOK st.macroCell ∧
    (-2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).1 ∧
      (Algorithm.windowCenter st.toCellState).1 ≤ 2 ^ 30) ∧
    (-2 ^ 30 ≤ (Algorithm.windowCenter st.toCellState).2 ∧
      (Algorithm.windowCenter st.toCellState).2 ≤ 2 ^ 30) ∧
    gridOfCells (Algorithm.hashLifeToGrid st.toCellState) = gridOfCells cells := by
  cases cells with
  | nil =>
    dsimp only [algSwToHashLifeModel]
    have hwf4 : Algorithm.WFd (Algorithm.emptyNode 4) 4 := abh_emptyNode_WFd 4 (by omega)
    have hdep : (Algorithm.emptyNode 4).depth = 4 := Algorithm.WFd_depth hwf4
    refine ⟨by rw [hdep]; omega, by rw [hdep]; omega, by rw [hdep]; exact hwf4,
      Algorithm.isWellFormed_of_WFd hwf4, abh_emptyNode_HashOK 4 (by omega),
      ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ?_⟩
    apply (abh_gridOfCells_eq_iff_mem _ _).mpr
    intro ⟨x, y⟩
    unfold Algorithm.hashLifeToGrid Algorithm.HashLifeStepState.toCellState
    dsimp only
    rw [Algorithm.mem_macroCellToGrid_iff hwf4 (by omega)]
    rw [abh_cellAt_emptyNode 4 (by omega)]
    simp
  | cons c0 cs =>
    dsimp only [algSwToHashLifeModel]
    let minX := algSwMinInt c0.1 (cs.map Prod.fst)
    let maxX := algSwMaxInt c0.1 (cs.map Prod.fst)
    let minY := algSwMinInt c0.2 (cs.map Prod.snd)
    let maxY := algSwMaxInt c0.2 (cs.map Prod.snd)
    let spanX : Int := maxX + 1 - minX
    let spanY : Int := maxY + 1 - minY
    let span : UInt32 := UInt32.ofNat (max spanX spanY).toNat
    let lv : Nat := (Algorithm.minimumMacroCellLevel span).toNat
    have hc0 := hbounds c0 (List.mem_cons_self ..)
    have hcs : ∀ c ∈ cs, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                         -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) :=
      fun c hc => hbounds c (List.mem_cons_of_mem c0 hc)
    have hminX_lo : -(2 ^ (D - 1) : Int) ≤ minX :=
      abh_le_minInt _ _ _ hc0.1 (fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact (hcs c hc).1)
    have hminX_le_c0 : minX ≤ c0.1 := abh_minInt_le_acc _ _
    have hc0_le_maxX : c0.1 ≤ maxX := abh_acc_le_maxInt _ _
    have hmaxX_hi : maxX < (2 ^ (D - 1) : Int) :=
      abh_maxInt_lt _ _ _ hc0.2.1 (fun x hx => by
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact (hcs c hc).2.1)
    have hminY_lo : -(2 ^ (D - 1) : Int) ≤ minY :=
      abh_le_minInt _ _ _ hc0.2.2.1 (fun y hy => by
        rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; exact (hcs c hc).2.2.1)
    have hminY_le_c0 : minY ≤ c0.2 := abh_minInt_le_acc _ _
    have hc0_le_maxY : c0.2 ≤ maxY := abh_acc_le_maxInt _ _
    have hmaxY_hi : maxY < (2 ^ (D - 1) : Int) :=
      abh_maxInt_lt _ _ _ hc0.2.2.2 (fun y hy => by
        rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; exact (hcs c hc).2.2.2)
    have hpow2D : (2 : Int) ^ D = 2 * (2 : Int) ^ (D - 1) := by
      have h1 : D = (D - 1) + 1 := by omega
      have h2 : (2 : Int) ^ ((D - 1) + 1) = (2 : Int) ^ (D - 1) * 2 := Int.pow_succ 2 (D - 1)
      rw [← h1] at h2; omega
    have hspanX_pos : 1 ≤ spanX := by omega
    have hspanX_le : spanX ≤ (2 : Int) ^ D := by omega
    have hspanY_pos : 1 ≤ spanY := by omega
    have hspanY_le : spanY ≤ (2 : Int) ^ D := by omega
    have hmaxSpan_pos : 1 ≤ max spanX spanY := Int.le_trans hspanX_pos (Int.le_max_left _ _)
    have hmaxSpan_le : max spanX spanY ≤ (2 : Int) ^ D := Int.max_le.mpr ⟨hspanX_le, hspanY_le⟩
    have hpowD_le28 : (2 : Int) ^ D ≤ (2 : Int) ^ 28 := abh_pow2_le_of_le hD28
    have h28 : (2 : Int) ^ 28 = 268435456 := by decide
    have hmaxToNat_lt : (max spanX spanY).toNat < 4294967296 := by omega
    have hspanToNat : span.toNat = (max spanX spanY).toNat :=
      UInt32.toNat_ofNat_of_lt' hmaxToNat_lt
    have hspanLeNat : span.toNat ≤ 2 ^ D := by
      rw [hspanToNat]
      have : ((max spanX spanY).toNat : Int) ≤ (2 : Int) ^ D := by omega
      exact_mod_cast this
    obtain ⟨hlv4, hlvLeD, hspanCov⟩ := abh_minMacroLevel_le hD4 hspanLeNat
    have hspanCovInt : max spanX spanY ≤ (2 : Int) ^ lv := by
      have h1 : (span.toNat : Int) ≤ (2 : Int) ^ lv := by exact_mod_cast hspanCov
      rw [hspanToNat] at h1
      omega
    have hrelBounds : ∀ c ∈ c0 :: cs,
        0 ≤ c.1 - minX ∧ c.1 - minX < (2 : Int) ^ lv ∧
        0 ≤ c.2 - minY ∧ c.2 - minY < (2 : Int) ^ lv := by
      intro c hc
      have hcx_lo : minX ≤ c.1 := by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hminX_le_c0
        · exact abh_minInt_le_mem _ _ c.1 (List.mem_map_of_mem hm)
      have hcx_hi : c.1 ≤ maxX := by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hc0_le_maxX
        · exact abh_mem_le_maxInt _ _ c.1 (List.mem_map_of_mem hm)
      have hcy_lo : minY ≤ c.2 := by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hminY_le_c0
        · exact abh_minInt_le_mem _ _ c.2 (List.mem_map_of_mem hm)
      have hcy_hi : c.2 ≤ maxY := by
        rcases List.mem_cons.mp hc with rfl | hm
        · exact hc0_le_maxY
        · exact abh_mem_le_maxInt _ _ c.2 (List.mem_map_of_mem hm)
      have h1 : spanX ≤ max spanX spanY := Int.le_max_left _ _
      have h2 : spanY ≤ max spanX spanY := Int.le_max_right _ _
      refine ⟨by omega, by omega, by omega, by omega⟩
    have hfold := abh_foldl_macroCellWithCell_offset hlv4 (by omega) minX minY (c0 :: cs)
      (Algorithm.emptyNode lv) (abh_emptyNode_WFd lv hlv4) (abh_emptyNode_HashOK lv hlv4) hrelBounds
    rcases hfold with ⟨hwfLv, hok, hcell⟩
    have hdep : ((c0 :: cs).foldl
        (fun m c => Algorithm.macroCellWithCell m
          (Int32.ofInt (c.1 - minX)) (Int32.ofInt (c.2 - minY)) true)
        (Algorithm.emptyNode lv)).depth = lv := Algorithm.WFd_depth hwfLv
    have hhalfD_le : (2 : Int) ^ (D - 1) ≤ (2 : Int) ^ 27 := abh_pow2_le_of_le (by omega)
    have h27 : (2 : Int) ^ 27 = 134217728 := by decide
    have hhalfLv_le : (2 : Int) ^ (lv - 1) ≤ (2 : Int) ^ 27 := abh_pow2_le_of_le (by omega)
    have hhalfLv_nn : (0 : Int) ≤ (2 : Int) ^ (lv - 1) := Int.pow_nonneg (by omega)
    have hox : (Int32.ofInt minX).toInt = minX := abh_int32_ofInt_toInt (by omega) (by omega)
    have hoy : (Int32.ofInt minY).toInt = minY := abh_int32_ofInt_toInt (by omega) (by omega)
    have h2p30 : (2 : Int) ^ 30 = 1073741824 := by decide
    refine ⟨by change 4 ≤ _; rw [hdep]; exact hlv4,
      by change _ ≤ D; rw [hdep]; exact hlvLeD,
      by change Algorithm.WFd _ _; rw [hdep]; exact hwfLv,
      Algorithm.isWellFormed_of_WFd hwfLv, hok, ?_, ?_, ?_⟩
    · unfold Algorithm.windowCenter Algorithm.HashLifeStepState.toCellState
      dsimp only
      change -2 ^ 30 ≤ (Int32.ofInt minX).toInt + (2 : Int) ^ (_ - 1) ∧
             (Int32.ofInt minX).toInt + (2 : Int) ^ (_ - 1) ≤ 2 ^ 30
      rw [hdep, hox]
      omega
    · unfold Algorithm.windowCenter Algorithm.HashLifeStepState.toCellState
      dsimp only
      change -2 ^ 30 ≤ (Int32.ofInt minY).toInt + (2 : Int) ^ (_ - 1) ∧
             (Int32.ofInt minY).toInt + (2 : Int) ^ (_ - 1) ≤ 2 ^ 30
      rw [hdep, hoy]
      omega
    · apply (abh_gridOfCells_eq_iff_mem _ _).mpr
      intro ⟨x, y⟩
      unfold Algorithm.hashLifeToGrid Algorithm.HashLifeStepState.toCellState
      dsimp only
      change (x, y) ∈ Algorithm.macroCellToGrid (Int32.ofInt minX).toInt (Int32.ofInt minY).toInt _ ↔ _
      rw [hox, hoy, Algorithm.mem_macroCellToGrid_iff hwfLv (by omega) minX minY (x, y)]
      rw [hcell (x - minX) (y - minY), abh_cellAt_emptyNode lv hlv4]
      have hsub1 : x - minX + minX = x := by omega
      have hsub2 : y - minY + minY = y := by omega
      rw [hsub1, hsub2]
      simp

private theorem abh_unpackIntOffsetX_packCoord32 (x y : Int32) :
    unpackIntOffsetX (packCoord32 x y) = x.toUInt32 := by
  have h := congrArg Prod.fst (unpackCoord_packCoord32 x y)
  unfold unpackCoord at h
  unfold unpackIntOffsetX
  have heq : ((packCoord32 x y) >>> 32).toUInt32.toInt32 = x := Int32.toInt_inj.mp h
  have := congrArg Int32.toUInt32 heq
  simpa using this

private theorem abh_unpackIntOffsetY_packCoord32 (x y : Int32) :
    unpackIntOffsetY (packCoord32 x y) = y.toUInt32 := by
  have h := congrArg Prod.snd (unpackCoord_packCoord32 x y)
  unfold unpackCoord at h
  unfold unpackIntOffsetY
  have heq : (packCoord32 x y).toUInt32.toInt32 = y := Int32.toInt_inj.mp h
  have := congrArg Int32.toUInt32 heq
  simpa using this

private theorem abh_packIntOffset_eq_packCoord32 (x y : Int32) :
    packIntOffset x.toUInt32 y.toUInt32 = packCoord32 x y := by
  unfold packIntOffset packCoord32
  rw [u32_toUInt64_and_low32]

/-- Explicit bridge connecting `algSwToHashLifeModel` to real lifted
`HashLifeCellStateKt_toHashLifeCellState_prog` via `HashLifeBridgeInductive.lean`'s
`hashLifeCellState_toHashLife_nonEmpty_forall_equiv`: for any non-empty bounded coordinate list
`c0 :: cs`, real lifted `HashLifeCellStateKt_toHashLifeCellState_prog` computes the EXACT same
`(offset, level)` as `algSwToHashLifeModel (c0 :: cs)`. -/
theorem algSwToHashLifeModel_matches_bridge {D : Nat} (hD4 : 4 ≤ D) (hD28 : D ≤ 28)
    (c0 : Coord) (cs : List Coord) (hlen : (c0 :: cs).length < 2 ^ 31)
    (hbounds : ∀ c ∈ c0 :: cs, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                               -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int))
    (sizeFn : List UInt64 → UInt64 → UInt32 → UInt64)
    (tagFn : List UInt64 → UInt64 → UInt32 → Nat) :
    let packed0 := packCoord32 (Int32.ofInt c0.1) (Int32.ofInt c0.2)
    let packedRest := cs.map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)
    let modelSt := algSwToHashLifeModel (c0 :: cs)
    let modelOff := packCoord32 modelSt.offsetX modelSt.offsetY
    let modelLv := UInt32.ofNat modelSt.macroCell.depth
    let hp : HLBridgeHeap :=
      { minMacroLevel := Algorithm.minimumMacroCellLevel, createNodeSize := sizeFn, createNodeTag := tagFn }
    ∃ addr endSt,
      Jvm.runJvmRes hlBridgeHooks (44 * (packed0 :: packedRest).length + 160)
        HashLifeCellStateKt_toHashLifeCellState_prog
        (initHLState [(0, .ext (.cellState (packed0 :: packedRest)))] hp {}) =
        some (.heapRef addr, endSt) ∧
      hlGetField? endSt.jvmHeap addr "offset" = some (.i64 modelOff) ∧
      hlGetField? endSt.jvmHeap addr "macroCell" =
        some (.ext (.macroCell modelLv (sizeFn (packed0 :: packedRest) modelOff modelLv)
          (tagFn (packed0 :: packedRest) modelOff modelLv))) := by
  dsimp only
  let packed0 := packCoord32 (Int32.ofInt c0.1) (Int32.ofInt c0.2)
  let packedRest := cs.map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)
  have hlenP : (packed0 :: packedRest).length < 2 ^ 31 := by
    simp only [packedRest, List.length_cons, List.length_map]
    exact hlen
  have hbr := hashLifeCellState_toHashLife_nonEmpty_forall_equiv packed0 packedRest hlenP
    Algorithm.minimumMacroCellLevel sizeFn tagFn
  have hhalfD_le : (2 : Int) ^ (D - 1) ≤ (2 : Int) ^ 27 := abh_pow2_le_of_le (by omega)
  have h27 : (2 : Int) ^ 27 = 134217728 := by decide
  have hc0 := hbounds c0 (List.mem_cons_self ..)
  have hcs : ∀ c ∈ cs, -(2 ^ (D - 1) : Int) ≤ c.1 ∧ c.1 < (2 ^ (D - 1) : Int) ∧
                       -(2 ^ (D - 1) : Int) ≤ c.2 ∧ c.2 < (2 ^ (D - 1) : Int) :=
    fun c hc => hbounds c (List.mem_cons_of_mem c0 hc)
  have hmapX : packedRest.map unpackIntOffsetX =
      (cs.map Prod.fst).map (fun x => (Int32.ofInt x).toUInt32) := by
    dsimp only [packedRest]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    exact abh_unpackIntOffsetX_packCoord32 _ _
  have hmapY : packedRest.map unpackIntOffsetY =
      (cs.map Prod.snd).map (fun y => (Int32.ofInt y).toUInt32) := by
    dsimp only [packedRest]
    rw [List.map_map, List.map_map]
    apply List.map_congr_left
    intro c _
    exact abh_unpackIntOffsetY_packCoord32 _ _
  have hminXEq : hlMinU32 (unpackIntOffsetX packed0) (packedRest.map unpackIntOffsetX) =
      (Int32.ofInt (algSwMinInt c0.1 (cs.map Prod.fst))).toUInt32 := by
    rw [abh_unpackIntOffsetX_packCoord32, hmapX]
    exact abh_hlMinU32_eq_minInt c0.1 (cs.map Prod.fst) ⟨by omega, by omega⟩
      (fun x hx => by rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; have := hcs c hc; omega)
  have hmaxXEq : hlMaxU32 (unpackIntOffsetX packed0) (packedRest.map unpackIntOffsetX) =
      (Int32.ofInt (algSwMaxInt c0.1 (cs.map Prod.fst))).toUInt32 := by
    rw [abh_unpackIntOffsetX_packCoord32, hmapX]
    exact abh_hlMaxU32_eq_maxInt c0.1 (cs.map Prod.fst) ⟨by omega, by omega⟩
      (fun x hx => by rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; have := hcs c hc; omega)
  have hminYEq : hlMinU32 (unpackIntOffsetY packed0) (packedRest.map unpackIntOffsetY) =
      (Int32.ofInt (algSwMinInt c0.2 (cs.map Prod.snd))).toUInt32 := by
    rw [abh_unpackIntOffsetY_packCoord32, hmapY]
    exact abh_hlMinU32_eq_minInt c0.2 (cs.map Prod.snd) ⟨by omega, by omega⟩
      (fun y hy => by rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; have := hcs c hc; omega)
  have hmaxYEq : hlMaxU32 (unpackIntOffsetY packed0) (packedRest.map unpackIntOffsetY) =
      (Int32.ofInt (algSwMaxInt c0.2 (cs.map Prod.snd))).toUInt32 := by
    rw [abh_unpackIntOffsetY_packCoord32, hmapY]
    exact abh_hlMaxU32_eq_maxInt c0.2 (cs.map Prod.snd) ⟨by omega, by omega⟩
      (fun y hy => by rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; have := hcs c hc; omega)
  let minX := algSwMinInt c0.1 (cs.map Prod.fst)
  let maxX := algSwMaxInt c0.1 (cs.map Prod.fst)
  let minY := algSwMinInt c0.2 (cs.map Prod.snd)
  let maxY := algSwMaxInt c0.2 (cs.map Prod.snd)
  have hminX_lo : -(2 ^ (D - 1) : Int) ≤ minX :=
    abh_le_minInt _ _ _ hc0.1 (fun x hx => by rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact (hcs c hc).1)
  have hminX_le_maxX : minX ≤ maxX := Int.le_trans (abh_minInt_le_acc _ _) (abh_acc_le_maxInt _ _)
  have hmaxX_hi : maxX < (2 ^ (D - 1) : Int) :=
    abh_maxInt_lt _ _ _ hc0.2.1 (fun x hx => by rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩; exact (hcs c hc).2.1)
  have hminY_lo : -(2 ^ (D - 1) : Int) ≤ minY :=
    abh_le_minInt _ _ _ hc0.2.2.1 (fun y hy => by rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; exact (hcs c hc).2.2.1)
  have hminY_le_maxY : minY ≤ maxY := Int.le_trans (abh_minInt_le_acc _ _) (abh_acc_le_maxInt _ _)
  have hmaxY_hi : maxY < (2 ^ (D - 1) : Int) :=
    abh_maxInt_lt _ _ _ hc0.2.2.2 (fun y hy => by rcases List.mem_map.mp hy with ⟨c, hc, rfl⟩; exact (hcs c hc).2.2.2)
  have hspanXEq : (Int32.ofInt maxX).toUInt32 + 1 - (Int32.ofInt minX).toUInt32 =
      (Int32.ofInt (maxX + 1 - minX)).toUInt32 := by
    have h1 : (Int32.ofInt maxX).toInt = maxX := abh_int32_ofInt_toInt (by omega) (by omega)
    have h2 : (Int32.ofInt minX).toInt = minX := abh_int32_ofInt_toInt (by omega) (by omega)
    have h3 : (Int32.ofInt (maxX + 1 - minX)).toInt = maxX + 1 - minX :=
      abh_int32_ofInt_toInt (by omega) (by omega)
    have hi : (Int32.ofInt maxX) + 1 - (Int32.ofInt minX) = Int32.ofInt (maxX + 1 - minX) := by
      apply Int32.toInt_inj.mp
      rw [Int32.toInt_sub, Int32.toInt_add, h1, h2, h3]
      unfold Int.bmod; dsimp only
      have h1i : (1 : Int32).toInt = 1 := rfl
      rw [h1i]; omega
    exact congrArg Int32.toUInt32 hi
  have hspanYEq : (Int32.ofInt maxY).toUInt32 + 1 - (Int32.ofInt minY).toUInt32 =
      (Int32.ofInt (maxY + 1 - minY)).toUInt32 := by
    have h1 : (Int32.ofInt maxY).toInt = maxY := abh_int32_ofInt_toInt (by omega) (by omega)
    have h2 : (Int32.ofInt minY).toInt = minY := abh_int32_ofInt_toInt (by omega) (by omega)
    have h3 : (Int32.ofInt (maxY + 1 - minY)).toInt = maxY + 1 - minY :=
      abh_int32_ofInt_toInt (by omega) (by omega)
    have hi : (Int32.ofInt maxY) + 1 - (Int32.ofInt minY) = Int32.ofInt (maxY + 1 - minY) := by
      apply Int32.toInt_inj.mp
      rw [Int32.toInt_sub, Int32.toInt_add, h1, h2, h3]
      unfold Int.bmod; dsimp only
      have h1i : (1 : Int32).toInt = 1 := rfl
      rw [h1i]; omega
    exact congrArg Int32.toUInt32 hi
  have hspanEq :
      (if ((Int32.ofInt (maxX + 1 - minX)).toUInt32).toBitVec.slt
            ((Int32.ofInt (maxY + 1 - minY)).toUInt32).toBitVec
       then (Int32.ofInt (maxY + 1 - minY)).toUInt32
       else (Int32.ofInt (maxX + 1 - minX)).toUInt32) =
      UInt32.ofNat (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat := by
    rw [abh_u32_slt_iff_i32_lt,
      abh_int32_ofInt_toInt (by omega) (by omega),
      abh_int32_ofInt_toInt (by omega) (by omega)]
    have htoU32 : ∀ z : Int, 0 ≤ z → z ≤ 2147483647 → (Int32.ofInt z).toUInt32 = UInt32.ofNat z.toNat := by
      intro z hz1 hz2
      apply UInt32.toNat_inj.mp
      have h1 : (Int32.ofInt z).toInt = z := abh_int32_ofInt_toInt (by omega) hz2
      have h2 : (Int32.ofInt z).toInt = (Int32.ofInt z).toBitVec.toInt := rfl
      rw [BitVec.toInt_eq_toNat_cond] at h2
      have h3 : (Int32.ofInt z).toBitVec.toNat = (Int32.ofInt z).toUInt32.toNat := rfl
      rw [h1, h3] at h2
      rw [UInt32.toNat_ofNat_of_lt' (by change z.toNat < 4294967296; omega)]
      split at h2 <;> omega
    by_cases hlt : maxX + 1 - minX < maxY + 1 - minY
    · simp only [hlt, decide_true, ↓reduceIte]
      have hmax : max (maxX + 1 - minX) (maxY + 1 - minY) = maxY + 1 - minY := Int.max_eq_right (by omega)
      rw [hmax]
      exact htoU32 _ (by omega) (by omega)
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hmax : max (maxX + 1 - minX) (maxY + 1 - minY) = maxX + 1 - minX := Int.max_eq_left (by omega)
      rw [hmax]
      exact htoU32 _ (by omega) (by omega)
  have hdepEq : (algSwToHashLifeModel (c0 :: cs)).macroCell.depth =
      (Algorithm.minimumMacroCellLevel (UInt32.ofNat (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat)).toNat := by
    unfold algSwToHashLifeModel
    dsimp only
    let sp := UInt32.ofNat (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat
    have hpow2D : (2 : Int) ^ D = 2 * (2 : Int) ^ (D - 1) := by
      have h1 : D = (D - 1) + 1 := by omega
      have h2 : (2 : Int) ^ ((D - 1) + 1) = (2 : Int) ^ (D - 1) * 2 := Int.pow_succ 2 (D - 1)
      rw [← h1] at h2; omega
    have hspToNat : sp.toNat = (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat :=
      UInt32.toNat_ofNat_of_lt' (by change (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat < 4294967296; omega)
    have hspLe : sp.toNat ≤ 2 ^ D := by
      rw [hspToNat]
      have : ((max (maxX + 1 - minX) (maxY + 1 - minY)).toNat : Int) ≤ (2 : Int) ^ D := by omega
      exact_mod_cast this
    obtain ⟨hlv4, hlvLeD, hspCov⟩ := abh_minMacroLevel_le hD4 hspLe
    have hspCovInt : max (maxX + 1 - minX) (maxY + 1 - minY) ≤ (2 : Int) ^ (Algorithm.minimumMacroCellLevel sp).toNat := by
      have h1 : (sp.toNat : Int) ≤ (2 : Int) ^ (Algorithm.minimumMacroCellLevel sp).toNat := by exact_mod_cast hspCov
      rw [hspToNat] at h1; omega
    have hf := abh_foldl_macroCellWithCell_offset hlv4 (by omega) minX minY (c0 :: cs)
      (Algorithm.emptyNode (Algorithm.minimumMacroCellLevel sp).toNat)
      (abh_emptyNode_WFd _ hlv4) (abh_emptyNode_HashOK _ hlv4) (by
        intro c hc
        have hcx_lo : minX ≤ c.1 := by
          rcases List.mem_cons.mp hc with rfl | hm
          · exact abh_minInt_le_acc _ _
          · exact abh_minInt_le_mem _ _ c.1 (List.mem_map_of_mem hm)
        have hcx_hi : c.1 ≤ maxX := by
          rcases List.mem_cons.mp hc with rfl | hm
          · exact abh_acc_le_maxInt _ _
          · exact abh_mem_le_maxInt _ _ c.1 (List.mem_map_of_mem hm)
        have hcy_lo : minY ≤ c.2 := by
          rcases List.mem_cons.mp hc with rfl | hm
          · exact abh_minInt_le_acc _ _
          · exact abh_minInt_le_mem _ _ c.2 (List.mem_map_of_mem hm)
        have hcy_hi : c.2 ≤ maxY := by
          rcases List.mem_cons.mp hc with rfl | hm
          · exact abh_acc_le_maxInt _ _
          · exact abh_mem_le_maxInt _ _ c.2 (List.mem_map_of_mem hm)
        have h1 : maxX + 1 - minX ≤ max (maxX + 1 - minX) (maxY + 1 - minY) := Int.le_max_left _ _
        have h2 : maxY + 1 - minY ≤ max (maxX + 1 - minX) (maxY + 1 - minY) := Int.le_max_right _ _
        exact ⟨by omega, by omega, by omega, by omega⟩)
    exact Algorithm.WFd_depth hf.1
  have hlvEq :
      Algorithm.minimumMacroCellLevel (UInt32.ofNat (max (maxX + 1 - minX) (maxY + 1 - minY)).toNat) =
      UInt32.ofNat (algSwToHashLifeModel (c0 :: cs)).macroCell.depth := by
    rw [hdepEq]
    exact UInt32.ofNat_toNat.symm
  dsimp only at hbr
  rw [hminXEq, hmaxXEq, hminYEq, hmaxYEq, hspanXEq, hspanYEq, hspanEq, hlvEq,
    abh_packIntOffset_eq_packCoord32] at hbr
  exact hbr

/-! ### Section 3: Real `initEmptyNodes`-Initialized `FlatHashLifeArena`, DAG Interning, and `rootFitsInIntRange` -/

private def abhBlankArena (capPow2 : UInt32) : Algorithm.FlatHashLifeArena :=
  let p := min (max capPow2.toNat 6) 18
  let cap := (1 : Nat) <<< p
  let mask : UInt32 := UInt32.ofNat (cap - 1)
  { l4Nw := Array.replicate cap 0,
    l4Ne := Array.replicate cap 0,
    l4Sw := Array.replicate cap 0,
    l4Se := Array.replicate cap 0,
    l4StepRes := Array.replicate cap 0,
    l4HasRes := Array.replicate cap 0,
    l4Buckets := Array.replicate cap Algorithm.UNCOMPUTED,
    l4Next := Array.replicate cap Algorithm.UNCOMPUTED,
    l4Count := 0,
    l4Mask := mask,
    cellNw := Array.replicate cap 0,
    cellNe := Array.replicate cap 0,
    cellSw := Array.replicate cap 0,
    cellSe := Array.replicate cap 0,
    cellLevel := Array.replicate cap 0,
    cellPop := Array.replicate cap 0,
    cellStepRes := Array.replicate cap Algorithm.UNCOMPUTED,
    cellBuckets := Array.replicate cap Algorithm.UNCOMPUTED,
    cellNext := Array.replicate cap Algorithm.UNCOMPUTED,
    cellCount := 0,
    cellMask := mask,
    remapL4 := Array.replicate (max 256 cap) 0,
    remapCell := Array.replicate (cap + 256) 0,
    overflow := 0 }

/-- Exact `FlatHashLifeArena` created by `FlatHashLifeCellStateKt.createFlatArena(capPow2)`:
allocates arrays of size `cap = 1 <<< capPow2` (clamped to `[6, 18]` for safety) with
`mask = cap - 1`, and calls the real Lean `Algorithm.FlatHashLifeArena.initEmptyNodes`,
producing a verified `ArenaWF` arena with **`l4Count = 1, cellCount = 56, overflow = 0`**! -/
def algSwFreshFlatArena (capPow2 : UInt32) : Algorithm.FlatHashLifeArena :=
  (abhBlankArena capPow2).initEmptyNodes

/-- Symbolic specification of `algSwFreshFlatArena capPow2` via `Algorithm.flat_initEmptyNodes_wf`:
for EVERY `capPow2`, `algSwFreshFlatArena capPow2` is well-formed (`ArenaWF`), has `overflow = 0`,
`l4Count = 1`, and `cellCount = 56` (NEVER needing kernel reduction of `2^18`-element arrays!). -/
theorem algSwFreshFlatArena_spec (capPow2 : UInt32) :
    let a := algSwFreshFlatArena capPow2
    let p := min (max capPow2.toNat 6) 18
    Algorithm.ArenaWF a ∧
    a.overflow = 0 ∧
    a.l4Count = 1 ∧
    a.cellCount = 56 ∧
    a.l4Mask = UInt32.ofNat ((1 <<< p) - 1) ∧
    a.cellMask = UInt32.ofNat ((1 <<< p) - 1) := by
  dsimp only [algSwFreshFlatArena, abhBlankArena]
  let p := min (max capPow2.toNat 6) 18
  have hp6 : 6 ≤ p := by omega
  have hp18 : p ≤ 18 := by omega
  have hcapEq : (1 : Nat) <<< p = 2 ^ p := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hcapLo : 64 ≤ (1 : Nat) <<< p := by
    rw [hcapEq]
    exact Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) hp6)
  have hcapHi : (1 : Nat) <<< p ≤ 262144 := by
    rw [hcapEq]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hp18) (by decide : 2 ^ 18 ≤ 262144)
  have hmaskNat : (UInt32.ofNat ((1 <<< p) - 1)).toNat = (1 <<< p) - 1 :=
    UInt32.toNat_ofNat_of_lt' (by change (1 <<< p) - 1 < 4294967296; omega)
  have hwf := Algorithm.flat_initEmptyNodes_wf (a := abhBlankArena capPow2)
    (by
      dsimp only [abhBlankArena]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Array.size_replicate]; change (UInt32.ofNat ((1 <<< p) - 1)).toNat + 1 ≤ 1 <<< p; rw [hmaskNat]; omega))
    (by
      dsimp only [abhBlankArena]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Array.size_replicate]; change (UInt32.ofNat ((1 <<< p) - 1)).toNat + 1 ≤ 1 <<< p; rw [hmaskNat]; omega))
    (by dsimp only [abhBlankArena]; change 55 ≤ (UInt32.ofNat ((1 <<< p) - 1)).toNat; rw [hmaskNat]; omega)
  exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1⟩

theorem algSwFreshFlatArena_wf (capPow2 : UInt32) :
    Algorithm.ArenaWF (algSwFreshFlatArena capPow2) :=
  (algSwFreshFlatArena_spec capPow2).1

theorem algSwFreshFlatArena_overflow (capPow2 : UInt32) :
    (algSwFreshFlatArena capPow2).overflow = 0 :=
  (algSwFreshFlatArena_spec capPow2).2.1

theorem algSwFreshFlatArena_l4Count (capPow2 : UInt32) :
    (algSwFreshFlatArena capPow2).l4Count = 1 :=
  (algSwFreshFlatArena_spec capPow2).2.2.1

theorem algSwFreshFlatArena_cellCount (capPow2 : UInt32) :
    (algSwFreshFlatArena capPow2).cellCount = 56 :=
  (algSwFreshFlatArena_spec capPow2).2.2.2.1

private theorem abh_initEmptyNodesLoop_remapL4 (a : Algorithm.FlatHashLifeArena) (fuel i : UInt32) :
    (a.initEmptyNodesLoop fuel i).remapL4 = a.remapL4 := by
  induction hf : fuel.toNat generalizing a fuel i with
  | zero =>
    rw [Algorithm.FlatHashLifeArena.initEmptyNodesLoop.eq_1]
    have h0 : fuel = 0 := UInt32.toNat_inj.mp hf
    simp only [h0, ↓reduceDIte]
  | succ k ih =>
    rw [Algorithm.FlatHashLifeArena.initEmptyNodesLoop.eq_1]
    have hne : fuel ≠ 0 := by intro h0; rw [h0] at hf; simp at hf
    simp only [hne, ↓reduceDIte]
    split
    · rfl
    · exact ih _ (fuel - 1) (i + 1) (by
        rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega)),
          UInt32.toNat_one]; omega)

theorem algSwFreshFlatArena_remapL4_size (capPow2 : UInt32) :
    (algSwFreshFlatArena capPow2).remapL4.size = max 256 (1 <<< min (max capPow2.toNat 6) 18) := by
  unfold algSwFreshFlatArena Algorithm.FlatHashLifeArena.initEmptyNodes
  dsimp only
  rw [abh_initEmptyNodesLoop_remapL4]
  dsimp only [abhBlankArena]
  rw [Array.size_replicate]

private theorem abh_freshArena_emptySlot (capPow2 : UInt32) (k : Nat) (hk : k < 56) :
    Algorithm.EmptySlot (algSwFreshFlatArena capPow2) k := by
  let p := min (max capPow2.toNat 6) 18
  have hp6 : 6 ≤ p := by omega
  have hcapEq : (1 : Nat) <<< p = 2 ^ p := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hcapLo : 64 ≤ (1 : Nat) <<< p := by
    rw [hcapEq]; exact Nat.le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by omega) hp6)
  unfold algSwFreshFlatArena Algorithm.FlatHashLifeArena.initEmptyNodes
  dsimp only
  have hloop := Algorithm.initEmptyNodesLoop_spec 60
    { abhBlankArena capPow2 with
      l4Nw := (abhBlankArena capPow2).l4Nw.set! 0 0,
      l4Ne := (abhBlankArena capPow2).l4Ne.set! 0 0,
      l4Sw := (abhBlankArena capPow2).l4Sw.set! 0 0,
      l4Se := (abhBlankArena capPow2).l4Se.set! 0 0,
      l4StepRes := (abhBlankArena capPow2).l4StepRes.set! 0 0,
      l4HasRes := (abhBlankArena capPow2).l4HasRes.set! 0 1,
      l4Count := 1,
      cellNw := (abhBlankArena capPow2).cellNw.set! 0 0,
      cellNe := (abhBlankArena capPow2).cellNe.set! 0 0,
      cellSw := (abhBlankArena capPow2).cellSw.set! 0 0,
      cellSe := (abhBlankArena capPow2).cellSe.set! 0 0,
      cellLevel := (abhBlankArena capPow2).cellLevel.set! 0 5,
      cellPop := (abhBlankArena capPow2).cellPop.set! 0 0,
      cellStepRes := (abhBlankArena capPow2).cellStepRes.set! 0 0,
      cellCount := 56,
      overflow := 0 }
    60 1 (by decide) (by decide) (by decide) (by decide)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by dsimp only [abhBlankArena]; rw [Algorithm.size_set!, Array.size_replicate]; change 56 ≤ 1 <<< p; omega)
    (by
      intro j hj
      have hj0 : j = 0 := by
        have : (1 : UInt32).toNat = 1 := rfl
        omega
      subst hj0
      unfold Algorithm.EmptySlot abhBlankArena
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rw [Algorithm.getElem!_set!_self _ 0 _ (by rw [Array.size_replicate]; change 0 < 1 <<< p; omega)]; try rfl))
  rcases hloop with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslots⟩
  exact hslots k hk

/-- Executable memoized DAG interning mirroring `FlatHashLifeCellStateKt.internMacroCellDag`'s
recursive `intern(node)` helper (calling `FlatHashLifeArena.importMacroCellNode`). -/
def algSwDagInternAux (memo : List (Algorithm.MacroCell × UInt32)) (a : Algorithm.FlatHashLifeArena)
    (m : Algorithm.MacroCell) :
    UInt32 × List (Algorithm.MacroCell × UInt32) × Algorithm.FlatHashLifeArena :=
  match memo.find? (fun p => p.1 == m) with
  | some (_, id) => (id, memo, a)
  | none =>
    match m with
    | .level4Node _ _ _ _ _ =>
      let res := a.importMacroCellNode m Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED
        Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED
      (res.1, (m, res.1) :: memo, res.2)
    | .cellNode hh nw ne sw se =>
      if Algorithm.importNeedsChildren (.cellNode hh nw ne sw se) then
        let (i1, memo1, a1) := algSwDagInternAux memo a nw
        let (i2, memo2, a2) := algSwDagInternAux memo1 a1 ne
        let (i3, memo3, a3) := algSwDagInternAux memo2 a2 sw
        let (i4, memo4, a4) := algSwDagInternAux memo3 a3 se
        let res := a4.importMacroCellNode (.cellNode hh nw ne sw se) i1 i2 i3 i4
        (res.1, (.cellNode hh nw ne sw se, res.1) :: memo4, res.2)
      else
        let res := a.importMacroCellNode (.cellNode hh nw ne sw se) Algorithm.UNCOMPUTED
          Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED
        (res.1, (.cellNode hh nw ne sw se, res.1) :: memo, res.2)

/-- `algSwDagInternAux` ALWAYS constructs a valid `Algorithm.DagIntern` derivation. -/
theorem algSwDagInternAux_dagIntern (m : Algorithm.MacroCell)
    (memo : List (Algorithm.MacroCell × UInt32)) (a : Algorithm.FlatHashLifeArena) :
    let r := algSwDagInternAux memo a m
    Algorithm.DagIntern memo a m r.1 r.2.1 r.2.2 := by
  induction m generalizing memo a with
  | level4Node hh nw ne sw se =>
    unfold algSwDagInternAux
    cases hfind : memo.find? (fun p => p.1 == Algorithm.MacroCell.level4Node hh nw ne sw se) with
    | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      have heq : p.1 = Algorithm.MacroCell.level4Node hh nw ne sw se := by simpa using hpred
      rcases p with ⟨k, v⟩
      dsimp only at heq
      subst heq
      exact Algorithm.DagIntern.hit hmem
    | none =>
      exact Algorithm.DagIntern.leaf rfl
  | cellNode hh nw ne sw se ihnw ihne ihsw ihse =>
    unfold algSwDagInternAux
    cases hfind : memo.find? (fun p => p.1 == Algorithm.MacroCell.cellNode hh nw ne sw se) with
    | some p =>
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      have heq : p.1 = Algorithm.MacroCell.cellNode hh nw ne sw se := by simpa using hpred
      rcases p with ⟨k, v⟩
      dsimp only at heq
      subst heq
      exact Algorithm.DagIntern.hit hmem
    | none =>
      dsimp only
      cases hneeds : Algorithm.importNeedsChildren (.cellNode hh nw ne sw se) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Algorithm.DagIntern.leaf hneeds
      | true =>
        simp only [↓reduceIte]
        let r1 := algSwDagInternAux memo a nw
        let r2 := algSwDagInternAux r1.2.1 r1.2.2 ne
        let r3 := algSwDagInternAux r2.2.1 r2.2.2 sw
        let r4 := algSwDagInternAux r3.2.1 r3.2.2 se
        have h1 := ihnw memo a
        have h2 := ihne r1.2.1 r1.2.2
        have h3 := ihsw r2.2.1 r2.2.2
        have h4 := ihse r3.2.1 r3.2.2
        exact Algorithm.DagIntern.node hneeds h1 h2 h3 h4

/-- Faithful Lean model of `FlatHashLifeCellStateKt.internMacroCellDag(cellState, arena)`:
handles both `Level4Node` (via `importLevel4Root`) and `CellNode` (via `algSwDagInternAux`). -/
def algSwInternMacroCell (ox oy : Int32) (mc : Algorithm.MacroCell) (a : Algorithm.FlatHashLifeArena) :
    Option (Int32 × Int32 × UInt32) × Algorithm.FlatHashLifeArena :=
  match mc with
  | .level4Node _ nw ne sw se =>
    let ((rx, ry, rid), a') := a.importLevel4Root ox oy nw ne sw se
    if rid != Algorithm.UNCOMPUTED then
      (some (rx, ry, rid), a')
    else
      (none, a')
  | .cellNode _ _ _ _ _ =>
    let (rid, _, a') := algSwDagInternAux [] a mc
    if rid != Algorithm.UNCOMPUTED then
      (some (ox, oy, rid), a')
    else
      (none, a')

/-- Faithful Lean model of `FlatHashLifeCellStateKt.buildQuadtreeBottomUp(cellState, arena)`:
converts `cells` to keys via `cellKeyOfModel`, calls `Algorithm.cellsToMacroCell`, decodes the
bounding-box corner `(ox, oy)`, and imports into `arena` via `algSwInternMacroCell`. -/
def algSwBuildQuadtree (cells : List Coord) (a : Algorithm.FlatHashLifeArena) :
    Option (Int32 × Int32 × UInt32) × Algorithm.FlatHashLifeArena :=
  let keys : Array UInt64 := (cells.map fun c =>
    cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))).toArray
  let (cx, cy, mc) := Algorithm.cellsToMacroCell keys
  let ox : Int32 := (keyCoordinateModel cx).toInt32
  let oy : Int32 := (keyCoordinateModel cy).toInt32
  algSwInternMacroCell ox oy mc a

private theorem abh_i64_toInt_eq_cond (x : Int64) :
    x.toInt = if x.toUInt64.toNat < 2 ^ 63 then (x.toUInt64.toNat : Int)
              else (x.toUInt64.toNat : Int) - 2 ^ 64 := by
  have h0 : x.toInt = x.toBitVec.toInt := rfl
  rw [h0, BitVec.toInt_eq_toNat_cond]
  have h1 : x.toBitVec.toNat = x.toUInt64.toNat := rfl
  rw [h1]
  have h2 : 2 * x.toUInt64.toNat < 2 ^ 64 ↔ x.toUInt64.toNat < 2 ^ 63 := by omega
  by_cases hc : x.toUInt64.toNat < 2 ^ 63
  · have hc' : 2 * x.toUInt64.toNat < 2 ^ 64 := h2.mpr hc
    simp [hc, hc']
  · have hc' : ¬ 2 * x.toUInt64.toNat < 2 ^ 64 := fun h => hc (h2.mp h)
    simp [hc, hc']

private theorem abh_keyCoordinateModel_toInt (k : UInt64) (hlt : k.toNat < 2 ^ 32) :
    (keyCoordinateModel k).toInt32.toInt = (k.toNat : Int) - 2 ^ 31 := by
  unfold keyCoordinateModel
  have hsub : (k - 2147483648).toInt64.toInt = (k.toNat : Int) - 2147483648 := by
    by_cases hge : 2147483648 ≤ k.toNat
    · have htoNat : (k - 2147483648).toNat = k.toNat - 2147483648 := by
        rw [UInt64.toNat_sub_of_le]
        · rfl
        · exact UInt64.le_iff_toNat_le.mpr hge
      have hif := abh_i64_toInt_eq_cond (k - 2147483648).toInt64
      have h1 : (k - 2147483648).toInt64.toUInt64 = k - 2147483648 := rfl
      rw [h1, htoNat] at hif
      have hlt' : k.toNat - 2147483648 < 2 ^ 63 := by omega
      simp only [hlt', ↓reduceIte] at hif
      omega
    · have htoNat : (k - 2147483648).toNat = 2 ^ 64 + k.toNat - 2147483648 := by
        rw [UInt64.toNat_sub]
        have h231 : (2147483648 : UInt64).toNat = 2147483648 := rfl
        rw [h231]
        have : (2 ^ 64 - 2147483648 + k.toNat) % 2 ^ 64 = 2 ^ 64 + k.toNat - 2147483648 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        omega
      have hif := abh_i64_toInt_eq_cond (k - 2147483648).toInt64
      have h1 : (k - 2147483648).toInt64.toUInt64 = k - 2147483648 := rfl
      rw [h1, htoNat] at hif
      have hge' : ¬ 2 ^ 64 + k.toNat - 2147483648 < 2 ^ 63 := by omega
      simp only [hge', ↓reduceIte] at hif
      omega
  have hi32 := Algorithm.i64_toInt32_toInt (x := (k - 2147483648).toInt64)
    (by rw [hsub]; omega) (by rw [hsub]; omega)
  have heq : (k - flatKeyBias).toUInt32.toInt32 = (k - 2147483648).toInt64.toInt32 := by
    unfold flatKeyBias
    have hcast : ∀ x : UInt64, x.toUInt32.toInt32 = x.toInt64.toInt32 := fun x => by
      cases x with | ofBitVec bv =>
        apply Int32.toBitVec_inj.mp
        apply BitVec.eq_of_toNat_eq
        change (bv.toNat.toUInt32).toBitVec.toNat = (BitVec.signExtend 32 bv).toNat
        rw [BitVec.signExtend_eq_setWidth_of_le bv (by omega : 32 ≤ 64), BitVec.toNat_setWidth]
        change bv.toNat % 2 ^ 32 = bv.toNat % 2 ^ 32
        rfl
    exact hcast (k - 2147483648)
  rw [heq, hi32, hsub]
  omega

private theorem abh_keyCoord_cellKeyOfModel (c : Coord)
    (hlo1 : -2147483648 ≤ c.1) (hhi1 : c.1 ≤ 2147483647)
    (hlo2 : -2147483648 ≤ c.2) (hhi2 : c.2 ≤ 2147483647) :
    Algorithm.keyCoord (cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))) = c := by
  have h1 : cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)) =
      Algorithm.coordKey c := by
    unfold cellKeyOfModel Algorithm.coordKey sext32To64 flatKeyBias
    rw [abh_unpackIntOffsetX_packCoord32, abh_unpackIntOffsetY_packCoord32]
    dsimp only
    have hse : ∀ z : Int, -2147483648 ≤ z → z ≤ 2147483647 →
        (Int64.ofInt (Int32.ofBitVec (Int32.ofInt z).toUInt32.toBitVec).toInt).toUInt64 + 2147483648 =
        UInt64.ofNat (z + 2 ^ 31).toNat := by
      intro z hz1 hz2
      have hzi : (Int32.ofInt z).toInt = z := abh_int32_ofInt_toInt hz1 hz2
      have hbv : (Int32.ofBitVec (Int32.ofInt z).toUInt32.toBitVec) = Int32.ofInt z := rfl
      rw [hbv, hzi]
      have h64 : (Int64.ofInt z).toInt = z := by
        rw [Int64.toInt_ofInt]; unfold Int.bmod Int64.size; dsimp only; omega
      apply UInt64.toNat_inj.mp
      have hif := abh_i64_toInt_eq_cond (Int64.ofInt z)
      rw [h64] at hif
      rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' (by change (z + 2 ^ 31).toNat < 18446744073709551616; omega)]
      have h231 : (2147483648 : UInt64).toNat = 2147483648 := rfl
      rw [h231]
      split at hif <;> omega
    rw [hse c.1 hlo1 hhi1, hse c.2 hlo2 hhi2]
    apply UInt64.toNat_inj.mp
    have hlt1 : (c.1 + 2 ^ 31).toNat < 2 ^ 32 := by omega
    have hlt2 : (c.2 + 2 ^ 31).toNat < 2 ^ 32 := by omega
    have hor : UInt64.ofNat (c.1 + 2 ^ 31).toNat <<< 32 ||| UInt64.ofNat (c.2 + 2 ^ 31).toNat =
        UInt64.ofNat ((c.1 + 2 ^ 31).toNat * 2 ^ 32 + (c.2 + 2 ^ 31).toNat) := by
      let x : UInt64 := UInt64.ofNat (c.1 + 2 ^ 31).toNat
      let y : UInt64 := UInt64.ofNat (c.2 + 2 ^ 31).toNat
      have hx : x.toNat = (c.1 + 2 ^ 31).toNat :=
        UInt64.toNat_ofNat_of_lt' (by change (c.1 + 2 ^ 31).toNat < 18446744073709551616; omega)
      have hy : y.toNat = (c.2 + 2 ^ 31).toNat :=
        UInt64.toNat_ofNat_of_lt' (by change (c.2 + 2 ^ 31).toNat < 18446744073709551616; omega)
      have hxy : (x <<< 32 ||| y).toNat = x.toNat * 2 ^ 32 + y.toNat := by
        have hlt1' : x.toBitVec.toNat < 2 ^ 32 := by change x.toNat < 2 ^ 32; omega
        have hlt2' : y.toBitVec.toNat < 2 ^ 32 := by change y.toNat < 2 ^ 32; omega
        have hbv : (x <<< 32 ||| y) = x * 4294967296 + y := by
          apply UInt64.eq_of_toBitVec_eq
          have h1 : (x <<< 32 ||| y).toBitVec = (x.toBitVec <<< 32) ||| y.toBitVec := rfl
          have h2 : (x * 4294967296 + y).toBitVec = x.toBitVec * (4294967296 : BitVec 64) + y.toBitVec := rfl
          rw [h1, h2]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul]
          have hsh : x.toBitVec.toNat <<< 32 = x.toBitVec.toNat * 2 ^ 32 := by rw [Nat.shiftLeft_eq]
          have hmul4 : (4294967296 : BitVec 64).toNat = 2 ^ 32 := rfl
          rw [hmul4, hsh, Nat.mod_eq_of_lt (by omega : x.toBitVec.toNat * 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : x.toBitVec.toNat * 2 ^ 32 + y.toBitVec.toNat < 2 ^ 64)]
          have hdisj : (x.toBitVec.toNat * 2 ^ 32) ||| y.toBitVec.toNat =
              x.toBitVec.toNat * 2 ^ 32 + y.toBitVec.toNat := by
            let a := x.toBitVec.toNat
            let b := y.toBitVec.toNat
            have hb : b < 2 ^ 32 := hlt2'
            change (a * 2 ^ 32) ||| b = a * 2 ^ 32 + b
            apply Nat.eq_of_testBit_eq
            intro i
            rw [Nat.testBit_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
              Nat.testBit_eq_decide_div_mod_eq]
            by_cases hi : i < 32
            · have hpow : 2 ^ 32 = 2 ^ i * 2 ^ (32 - i) := by
                rw [← Nat.pow_add, show i + (32 - i) = 32 by omega]
              have heven : 2 ∣ 2 ^ (32 - i) := by
                have hsub : 32 - i = (32 - i - 1) + 1 := by omega
                rw [hsub, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
              have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
              have hdiv1 : a * 2 ^ 32 / 2 ^ i = a * 2 ^ (32 - i) := by
                rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
                  Nat.mul_div_cancel_left _ hpos]
              have hdiv2 : (a * 2 ^ 32 + b) / 2 ^ i = a * 2 ^ (32 - i) + b / 2 ^ i := by
                rw [hpow, ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
                  Nat.mul_add_div hpos]
              rw [hdiv1, hdiv2]
              obtain ⟨q, hq⟩ := heven
              rw [hq]
              have hmod1 : (a * (2 * q)) % 2 = 0 := by
                rw [Nat.mul_left_comm]; exact Nat.mul_mod_right 2 (a * q)
              have hmod2 : (a * (2 * q) + b / 2 ^ i) % 2 = (b / 2 ^ i) % 2 := by
                rw [Nat.mul_left_comm, Nat.mul_add_mod]
              rw [hmod1, hmod2]; simp
            · have hpow : 2 ^ i = 2 ^ 32 * 2 ^ (i - 32) := by
                rw [← Nat.pow_add, show 32 + (i - 32) = i by omega]
              have hyle : b < 2 ^ i :=
                Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
              have hy0 : b / 2 ^ i = 0 := Nat.div_eq_of_lt hyle
              have hpos32 : 0 < 2 ^ 32 := Nat.two_pow_pos 32
              have hdiv1 : a * 2 ^ 32 / 2 ^ i = a / 2 ^ (i - 32) := by
                rw [hpow, Nat.mul_comm a (2 ^ 32), Nat.mul_div_mul_left _ _ hpos32]
              have hdiv2 : (a * 2 ^ 32 + b) / 2 ^ i = a / 2 ^ (i - 32) := by
                rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm a (2 ^ 32),
                  Nat.mul_add_div hpos32, Nat.div_eq_of_lt hb, Nat.add_zero]
              rw [hy0, hdiv1, hdiv2]; simp
          exact hdisj
        rw [hbv, UInt64.toNat_add, UInt64.toNat_mul]
        change ((x.toNat * 4294967296) % 18446744073709551616 + y.toNat) % 18446744073709551616 = _
        omega
      apply UInt64.toNat_inj.mp
      change (x <<< 32 ||| y).toNat = _
      rw [hxy, hx, hy, UInt64.toNat_ofNat_of_lt' (by change (c.1 + 2 ^ 31).toNat * 2 ^ 32 + (c.2 + 2 ^ 31).toNat < 18446744073709551616; omega)]
    rw [hor]
  rw [h1]
  exact Algorithm.flat_keyCoord_coordKey ⟨hlo1, by omega, hlo2, by omega⟩

/-- Correctness of `algSwBuildQuadtree` derived directly from `Algorithm.flat_buildQuadtree_correct`:
for ANY bounded coordinate list `cells` (`cells.length < 2^32`) and ANY well-formed non-overflowed
arena `a`, whenever `algSwBuildQuadtree cells a` succeeds with `(some (ox, oy, rootId), a')`:
- `ArenaWF a'`, `NodesPreserved a a'`, `rootId < a'.cellCount`,
- `gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a' ox oy rootId)) = gridOfCells cells`! -/
theorem algSwBuildQuadtree_correct {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) (hov : a.overflow = 0)
    (cells : List Coord) (hlen : cells.length < 2 ^ 32)
    (hbounds : ∀ c ∈ cells, -2147483648 ≤ c.1 ∧ c.1 ≤ 2147483647 ∧
                            -2147483648 ≤ c.2 ∧ c.2 ≤ 2147483647)
    {ox oy : Int32} {rootId : UInt32} {a' : Algorithm.FlatHashLifeArena}
    (hres : algSwBuildQuadtree cells a = (some (ox, oy, rootId), a')) :
    Algorithm.ArenaWF a' ∧
    Algorithm.NodesPreserved a a' ∧
    rootId < a'.cellCount ∧
    Algorithm.cellLevelOf a' rootId ≤ 32 ∧
    gridOfCells (Algorithm.hashLifeToGrid (Algorithm.flatState a' ox oy rootId)) = gridOfCells cells := by
  unfold algSwBuildQuadtree at hres
  dsimp only at hres
  let keys : Array UInt64 := (cells.map fun c =>
    cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))).toArray
  have hkeysSz : keys.size < 2 ^ 32 := by
    simp only [keys, List.size_toArray, List.length_map]; exact hlen
  obtain ⟨L, hL5, hL32, hwfMc, hokMc, hmemMc⟩ := Algorithm.flat_cellsToMacroCell_correct keys hkeysSz
  have hcellNode : ∃ hh nw ne sw se, (Algorithm.cellsToMacroCell keys).2.2 = .cellNode hh nw ne sw se := by
    cases hmc : (Algorithm.cellsToMacroCell keys).2.2 with
    | level4Node _ _ _ _ _ =>
      rw [hmc, Algorithm.WFd_level4Node_iff] at hwfMc; omega
    | cellNode hh nw ne sw se => exact ⟨hh, nw, ne, sw, se, rfl⟩
  obtain ⟨hh, nw, ne, sw, se, hmcEq⟩ := hcellNode
  have hlimLe : keys.size.toUInt32.toNat ≤ keys.size := by
    rw [Algorithm.u32_ofNat_toNat hkeysSz]; exact Nat.le_refl _
  have hcxLt : (Algorithm.cellsToMacroCell keys).1.toNat < 2 ^ 32 := by
    unfold Algorithm.cellsToMacroCell
    dsimp only
    split
    · decide
    · dsimp only
      have h0 : (Algorithm.keyHi (keys[0]!)).toNat < 2 ^ 32 := Algorithm.keyX_lt _
      have hspec := Algorithm.cellBoundsLoop_spec keys keys.size.toUInt32 (keys.size.toUInt32.toNat - 1) 1
        (Algorithm.keyHi (keys[0]!)) (Algorithm.keyLo (keys[0]!))
        (Algorithm.keyHi (keys[0]!)) (Algorithm.keyLo (keys[0]!)) rfl
      have hle := hspec.1
      omega
  have hcyLt : (Algorithm.cellsToMacroCell keys).2.1.toNat < 2 ^ 32 := by
    unfold Algorithm.cellsToMacroCell
    dsimp only
    split
    · decide
    · dsimp only
      have h0 : (Algorithm.keyLo (keys[0]!)).toNat < 2 ^ 32 := Algorithm.keyY_lt _
      have hspec := Algorithm.cellBoundsLoop_spec keys keys.size.toUInt32 (keys.size.toUInt32.toNat - 1) 1
        (Algorithm.keyHi (keys[0]!)) (Algorithm.keyLo (keys[0]!))
        (Algorithm.keyHi (keys[0]!)) (Algorithm.keyLo (keys[0]!)) rfl
      have hle := hspec.2.1
      exact Nat.lt_of_le_of_lt hle h0
  let ox0 : Int32 := (keyCoordinateModel (Algorithm.cellsToMacroCell keys).1).toInt32
  let oy0 : Int32 := (keyCoordinateModel (Algorithm.cellsToMacroCell keys).2.1).toInt32
  have hoxInt : ox0.toInt = ((Algorithm.cellsToMacroCell keys).1.toNat : Int) - 2 ^ 31 :=
    abh_keyCoordinateModel_toInt _ hcxLt
  have hoyInt : oy0.toInt = ((Algorithm.cellsToMacroCell keys).2.1.toNat : Int) - 2 ^ 31 :=
    abh_keyCoordinateModel_toInt _ hcyLt
  have hres' : algSwInternMacroCell ox0 oy0 (Algorithm.cellsToMacroCell keys).2.2 a =
      (some (ox, oy, rootId), a') := hres
  unfold algSwInternMacroCell at hres'
  rw [hmcEq] at hres'
  dsimp only at hres'
  split at hres'
  · rename_i hne
    have hne' : (algSwDagInternAux [] a (.cellNode hh nw ne sw se)).1 ≠ Algorithm.UNCOMPUTED := by
      simpa using hne
    injection hres' with hOpt hAEq
    injection hOpt with hTup
    rcases Prod.mk.inj hTup with ⟨rfl, hTup2⟩
    rcases Prod.mk.inj hTup2 with ⟨rfl, rfl⟩
    subst hAEq
    have hdag := algSwDagInternAux_dagIntern (Algorithm.cellsToMacroCell keys).2.2 [] a
    have hcorr := Algorithm.flat_buildQuadtree_correct hwf hov keys hkeysSz ox0 oy0 hoxInt hoyInt hdag
    rw [hmcEq] at hcorr
    obtain ⟨hwf', hpres, hok', _⟩ := hcorr
    obtain ⟨hid, hlv, hgrid⟩ := hok' hne'
    refine ⟨hwf', hpres, hid, hlv, ?_⟩
    apply (abh_gridOfCells_eq_iff_mem _ _).mpr
    intro c
    rw [hgrid c]
    have hkeysMap : keys.toList.map Algorithm.keyCoord = cells := by
      change (cells.map fun c => cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))).map Algorithm.keyCoord = cells
      rw [List.map_map]
      have hcongr : ∀ p ∈ cells,
          (Algorithm.keyCoord ∘ fun c => cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))) p = p := by
        intro p hp
        rcases hbounds p hp with ⟨h1, h2, h3, h4⟩
        exact abh_keyCoord_cellKeyOfModel p h1 h2 h3 h4
      rw [List.map_congr_left hcongr, List.map_id']
    rw [hkeysMap]
  · cases hres'

/-- Explicit composition connecting `algSwBuildQuadtree` to real lifted
`FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog` via `FlatHashLifeBridge.lean`'s
`flat_buildQuadtreeBottomUp_inductive_equiv`: proves the exact `ULongArray` of keys,
`cellsToMacroCell` call, bounding-box `IntOffset` packing, and `internMacroCellDag` delegation
performed by the real JVM bytecode match `algSwBuildQuadtree`! -/
theorem algSwBuildQuadtree_matches_bridge (arId : Nat) (a : Algorithm.FlatHashLifeArena)
    (cells : List Coord) (hlen : cells.length < 2147483647) :
    let packed := cells.map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)
    let keys := (packed.map cellKeyOfModel).toArray
    let mcRes := Algorithm.cellsToMacroCell keys
    let cellsFn : Array UInt64 → UInt64 × UInt64 × Nat := fun arr =>
      let r := Algorithm.cellsToMacroCell arr
      (r.1, r.2.1, r.2.2.depth)
    let dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32) := fun _ off _ =>
      let ox := (unpackIntOffsetX off).toInt32
      let oy := (unpackIntOffsetY off).toInt32
      match (algSwInternMacroCell ox oy mcRes.2.2 a).1 with
      | some (rx, ry, rid) => some (packCoord32 rx ry, rid)
      | none => none
    let expected : FBVal :=
      match (algSwBuildQuadtree cells a).1 with
      | some (rx, ry, rid) => .ext (.pairVal (.boxedOffset (packCoord32 rx ry)) (.boxedUInt rid))
      | none => .null
    ∃ endSt,
      Jvm.runJvmRes fbHooks (27 * packed.length + 96) FlatHashLifeCellStateKt_buildQuadtreeBottomUp_prog
        (initFBState [(0, .ext (.cellState packed none)), (1, .ext (.arena arId))]
          { internDagFn := dagFn, cellsToMacroCellFn := cellsFn }) =
        some (expected, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.longArray keys) := by
  dsimp only
  let packed := cells.map fun c => packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2)
  have hlenP : packed.length < 2147483647 := by simp [packed, hlen]
  let keys := (packed.map cellKeyOfModel).toArray
  let cellsFn : Array UInt64 → UInt64 × UInt64 × Nat := fun arr =>
    let r := Algorithm.cellsToMacroCell arr; (r.1, r.2.1, r.2.2.depth)
  let dagFn : Nat → UInt64 → FlatBridgeExt → Option (UInt64 × UInt32) := fun _ off _ =>
    let ox := (unpackIntOffsetX off).toInt32
    let oy := (unpackIntOffsetY off).toInt32
    match (algSwInternMacroCell ox oy (Algorithm.cellsToMacroCell keys).2.2 a).1 with
    | some (rx, ry, rid) => some (packCoord32 rx ry, rid)
    | none => none
  have hbr := flat_buildQuadtreeBottomUp_inductive_equiv arId packed hlenP cellsFn dagFn
  have hkeysEq : keys =
      (cells.map fun c => cellKeyOfModel (packCoord32 (Int32.ofInt c.1) (Int32.ofInt c.2))).toArray := by
    simp [keys, packed, List.map_map]
  have hoxEq : ∀ x y : UInt32, (unpackIntOffsetX (packIntOffset x y)).toInt32 = x.toInt32 := by
    intro x y
    have h1 := abh_unpackIntOffsetX_packCoord32 x.toInt32 y.toInt32
    have h2 : packIntOffset x y = packCoord32 x.toInt32 y.toInt32 := by
      rw [← abh_packIntOffset_eq_packCoord32]; rfl
    rw [h2, h1]; rfl
  have hoyEq : ∀ x y : UInt32, (unpackIntOffsetY (packIntOffset x y)).toInt32 = y.toInt32 := by
    intro x y
    have h1 := abh_unpackIntOffsetY_packCoord32 x.toInt32 y.toInt32
    have h2 : packIntOffset x y = packCoord32 x.toInt32 y.toInt32 := by
      rw [← abh_packIntOffset_eq_packCoord32]; rfl
    rw [h2, h1]; rfl
  have hdagEq :
      dagFn arId (packIntOffset (keyCoordinateModel (Algorithm.cellsToMacroCell keys).1)
        (keyCoordinateModel (Algorithm.cellsToMacroCell keys).2.1))
        (.macroCell (Algorithm.cellsToMacroCell keys).2.2.depth) =
      (match (algSwBuildQuadtree cells a).1 with
       | some (rx, ry, rid) => some (packCoord32 rx ry, rid)
       | none => none) := by
    dsimp only [dagFn]
    rw [hoxEq, hoyEq]
    unfold algSwBuildQuadtree
    dsimp only
    rw [← hkeysEq]
  have hvalEq :
      (match dagFn arId (packIntOffset (keyCoordinateModel (cellsFn keys).1)
        (keyCoordinateModel (cellsFn keys).2.1)) (.macroCell (cellsFn keys).2.2) with
       | some (outOff, rid) => Jvm.JvmVal.ext (FlatBridgeExt.pairVal (FlatBridgeExt.boxedOffset outOff) (FlatBridgeExt.boxedUInt rid))
       | none => Jvm.JvmVal.null) =
      (match (algSwBuildQuadtree cells a).1 with
       | some (rx, ry, rid) => Jvm.JvmVal.ext (FlatBridgeExt.pairVal (FlatBridgeExt.boxedOffset (packCoord32 rx ry)) (FlatBridgeExt.boxedUInt rid))
       | none => Jvm.JvmVal.null) := by
    change (match dagFn arId (packIntOffset (keyCoordinateModel (Algorithm.cellsToMacroCell keys).1)
        (keyCoordinateModel (Algorithm.cellsToMacroCell keys).2.1))
        (FlatBridgeExt.macroCell (Algorithm.cellsToMacroCell keys).2.2.depth) with
       | some (outOff, rid) => Jvm.JvmVal.ext (FlatBridgeExt.pairVal (FlatBridgeExt.boxedOffset outOff) (FlatBridgeExt.boxedUInt rid))
       | none => Jvm.JvmVal.null) = _
    rw [hdagEq]
    cases (algSwBuildQuadtree cells a).1 <;> rfl
  rcases hbr with ⟨endSt, hrun, hheap⟩
  refine ⟨endSt, ?_, hheap⟩
  rw [← hvalEq]
  exact hrun

/-! ### Section 4: `rootFitsInIntRange` Sufficiency & Constructive Normal-Mode Flat Arena Witnesses -/

/-- Exact arithmetic sufficiency for `FlatHashLifeArena.rootFitsInIntRange`:
for EVERY well-formed flat state `(a, ox, oy, rootId)` with `depth ≤ 29` and
`windowCenter ∈ [-2^30, 2^30]^2`, the O(1) fast-path `a.rootFitsInIntRange rootId ox oy`
evaluates to `true`! -/
theorem algSw_rootFitsInIntRange_of_bound {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) {ox oy : Int32} {rootId : UInt32}
    (hid : rootId < a.cellCount)
    (hdepth : (Algorithm.flatState a ox oy rootId).macroCell.depth ≤ 29)
    (hcx : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 ≤ 2 ^ 30)
    (hcy : -2 ^ 30 ≤ (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ∧
           (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 ≤ 2 ^ 30) :
    a.rootFitsInIntRange rootId ox oy = true := by
  unfold Algorithm.FlatHashLifeArena.rootFitsInIntRange
  have hnotGe : ¬ (rootId ≥ a.cellCount) := by
    intro hge
    have h1 := UInt32.lt_iff_toNat_lt.mp hid
    have h2 := UInt32.le_iff_toNat_le.mp hge
    omega
  simp only [hnotGe, ↓reduceIte]
  obtain ⟨h, _, hni⟩ := Algorithm.NodeIs.of_lt' hwf hid
  have hden := hni.denoteCell_eq
  have hwfMc := Algorithm.NodeIs.WFd hni
  have hdepEq : (Algorithm.flatState a ox oy rootId).macroCell.depth = h + 5 := by
    unfold Algorithm.flatState; dsimp only; rw [hden]
    exact Algorithm.WFd_depth hwfMc
  have hlvEq : a.cellLevel[rootId.toNat]!.toNat = h + 5 := hni.level
  have hlvU32 : (a.cellLevel[rootId.toNat]!.toUInt32).toNat = h + 5 := by
    rw [UInt8.toNat_toUInt32]; exact hlvEq
  have hh24 : h ≤ 24 := by omega
  have hle31 : a.cellLevel[rootId.toNat]!.toUInt32 ≤ 31 :=
    UInt32.le_iff_toNat_le.mpr (by rw [hlvU32]; change h + 5 ≤ 31; omega)
  have hpowInt64 : (Algorithm.pow2Int64 a.cellLevel[rootId.toNat]!.toUInt32).toInt = (2 : Int) ^ (h + 5) := by
    unfold Algorithm.pow2Int64
    have hshl : ((1 : UInt64) <<< a.cellLevel[rootId.toNat]!.toUInt32.toUInt64).toNat = 2 ^ (h + 5) := by
      have h1 : a.cellLevel[rootId.toNat]!.toUInt32.toUInt64.toNat = h + 5 := by
        rw [UInt32.toNat_toUInt64]; exact hlvU32
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl, h1]
      rw [Nat.mod_eq_of_lt (by omega : h + 5 < 64), Nat.shiftLeft_eq, Nat.one_mul]
      have hpowLt : 2 ^ (h + 5) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : h + 5 ≤ 29)) (by decide)
      exact Nat.mod_eq_of_lt hpowLt
    have hif := abh_i64_toInt_eq_cond ((1 : UInt64) <<< a.cellLevel[rootId.toNat]!.toUInt32.toUInt64).toInt64
    have hraw : ((1 : UInt64) <<< a.cellLevel[rootId.toNat]!.toUInt32.toUInt64).toInt64.toUInt64 =
        ((1 : UInt64) <<< a.cellLevel[rootId.toNat]!.toUInt32.toUInt64) := rfl
    rw [hraw, hshl] at hif
    have hlt63 : 2 ^ (h + 5) < 2 ^ 63 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega : h + 5 ≤ 29)) (by decide)
    simp only [hlt63, ↓reduceIte] at hif
    exact_mod_cast hif
  have hwcX : (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).1 =
      ox.toInt + (2 : Int) ^ (h + 4) := by
    unfold Algorithm.windowCenter Algorithm.flatState
    dsimp only; rw [hden, Algorithm.WFd_depth hwfMc]
    have : h + 1 + 4 - 1 = h + 4 := by omega
    rw [this]
  have hwcY : (Algorithm.windowCenter (Algorithm.flatState a ox oy rootId)).2 =
      oy.toInt + (2 : Int) ^ (h + 4) := by
    unfold Algorithm.windowCenter Algorithm.flatState
    dsimp only; rw [hden, Algorithm.WFd_depth hwfMc]
    have : h + 1 + 4 - 1 = h + 4 := by omega
    rw [this]
  have hpowSplit : (2 : Int) ^ (h + 5) = (2 : Int) ^ (h + 4) + (2 : Int) ^ (h + 4) := by
    have : h + 5 = (h + 4) + 1 := by omega
    rw [this, Int.pow_succ]; omega
  have hpow4Le : (2 : Int) ^ (h + 4) ≤ (2 : Int) ^ 28 := abh_pow2_le_of_le (by omega)
  have h28 : (2 : Int) ^ 28 = 268435456 := by decide
  have h30 : (2 : Int) ^ 30 = 1073741824 := by decide
  have hoxB : -2147483648 ≤ ox.toInt ∧ ox.toInt ≤ 2147483647 :=
    ⟨Int32.le_toInt ox, by have := Int32.toInt_lt ox; omega⟩
  have hoyB : -2147483648 ≤ oy.toInt ∧ oy.toInt ≤ 2147483647 :=
    ⟨Int32.le_toInt oy, by have := Int32.toInt_lt oy; omega⟩
  have haddX : (ox.toInt64 + Algorithm.pow2Int64 a.cellLevel[rootId.toNat]!.toUInt32).toInt =
      ox.toInt + (2 : Int) ^ (h + 5) := by
    rw [Int64.toInt_add, Int32.toInt_toInt64, hpowInt64]
    unfold Int.bmod; dsimp only; omega
  have haddY : (oy.toInt64 + Algorithm.pow2Int64 a.cellLevel[rootId.toNat]!.toUInt32).toInt =
      oy.toInt + (2 : Int) ^ (h + 5) := by
    rw [Int64.toInt_add, Int32.toInt_toInt64, hpowInt64]
    unfold Int.bmod; dsimp only; omega
  have hleX : ox.toInt64 + Algorithm.pow2Int64 a.cellLevel[rootId.toNat]!.toUInt32 ≤ 2147483648 := by
    rw [Int64.le_iff_toInt_le, haddX]
    change ox.toInt + (2 : Int) ^ (h + 5) ≤ 2147483648
    omega
  have hleY : oy.toInt64 + Algorithm.pow2Int64 a.cellLevel[rootId.toNat]!.toUInt32 ≤ 2147483648 := by
    rw [Int64.le_iff_toInt_le, haddY]
    change oy.toInt + (2 : Int) ^ (h + 5) ≤ 2147483648
    omega
  simp only [hle31, hleX, hleY, decide_true, Bool.and_self]

private theorem abh_expandCentered_empty5 {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) (hov : a.overflow = 0) :
    a.expandCentered 0 = (2, a) := by
  have h56 : 56 ≤ a.cellCount.toNat := hwf.cellEmptyCount
  have h0lt : (0 : UInt32) < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by change 0 < a.cellCount.toNat; omega)
  have hnotge : ¬ ((0 : UInt32) ≥ a.cellCount) := by
    intro hge; have := UInt32.lt_iff_toNat_lt.mp h0lt; have := UInt32.le_iff_toNat_le.mp hge; omega
  have hcell0 := hwf.cellEmpty 0 (by omega)
  have hlv0 : a.cellLevel[0]! = 5 := UInt8.toNat_inj.mp (by simpa [Algorithm.cellLevelOf] using hcell0.1)
  have hnw0 : a.cellNw[0]! = 0 := hcell0.2.1
  have hne0 : a.cellNe[0]! = 0 := hcell0.2.2.1
  have hsw0 : a.cellSw[0]! = 0 := hcell0.2.2.2.1
  have hse0 : a.cellSe[0]! = 0 := hcell0.2.2.2.2
  have hintern0 : ∀ (lvl : UInt8) (h : Nat), lvl.toNat = h + 5 → h < 56 →
      a.internCellNode lvl (Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1))
        (Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1))
        (Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1))
        (Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1)) =
      (Algorithm.emptyNodeForLevel lvl.toUInt32, a) := by
    intro lvl h hl hh
    unfold Algorithm.FlatHashLifeArena.internCellNode
    have hge5 : (lvl ≥ 5) := UInt8.le_iff_toNat_le.mpr (by change 5 ≤ lvl.toNat; omega)
    have hle60 : (lvl ≤ 60) := UInt8.le_iff_toNat_le.mpr (by change lvl.toNat ≤ 60; omega)
    have hcc56 : (a.cellCount ≥ 56) := UInt32.le_iff_toNat_le.mpr (by change 56 ≤ a.cellCount.toNat; omega)
    rw [hov]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hge5, hle60, hcc56,
      decide_true, beq_self_eq_true, Bool.and_self]
  unfold Algorithm.FlatHashLifeArena.expandCentered
  simp only [hnotge, ↓reduceIte]
  have hi5 : a.internCellNode 5 0 0 0 0 = (0, a) := hintern0 5 0 rfl (by omega)
  have hi6 : a.internCellNode 6 0 0 0 0 = (1, a) := hintern0 6 1 rfl (by omega)
  have hi7 : a.internCellNode 7 1 1 1 1 = (2, a) := hintern0 7 2 rfl (by omega)
  have he4 : Algorithm.emptyNodeForLevel ((5 : UInt8).toUInt32 - 1) = 0 := rfl
  have he5 : Algorithm.emptyNodeForLevel (5 : UInt8).toUInt32 = 0 := rfl
  rw [show (0 : UInt32).toNat = 0 from rfl, hlv0, he4, he5, hnw0, hi5]
  dsimp only
  rw [hne0, hi5]; dsimp only
  rw [hsw0, hi5]; dsimp only
  rw [hse0, hi5]; dsimp only
  rw [show (5 : UInt8) + 1 = 6 from rfl, show (5 : UInt8) + 2 = 7 from rfl]
  rw [hi6]; dsimp only
  rw [hi6]; dsimp only
  rw [hi6]; dsimp only
  rw [hi6]; dsimp only
  exact hi7

private theorem abh_stepCellSerial_memo {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0)
    (hmaskLe : a.cellMask.toNat + 1 ≤ 262144)
    (hrem : 5 ≤ a.remapL4.size) (hrem32 : a.remapL4.size < 2 ^ 32)
    {id : UInt32} (hid : id < a.cellCount)
    (hmemo : a.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED) :
    let a1 := (a.setRemapL4 0 id).setRemapL4 1 Algorithm.UNCOMPUTED
    a.stepCellSerial id = (a.cellStepRes[id.toNat]!, a1) := by
  unfold Algorithm.FlatHashLifeArena.stepCellSerial
  have hsz32 : a.remapL4.size.toUInt32.toNat = a.remapL4.size :=
    Algorithm.u32_ofNat_toNat hrem32
  have hlimPos : 1 ≤ (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth).toNat := by
    rw [UInt32.toNat_div, hsz32, Algorithm.stepFrameWidth_toNat]; omega
  have hlimNe0 : ((a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth) == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro heq
    have := congrArg UInt32.toNat heq
    change (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth).toNat = 0 at this
    omega
  simp only [hlimNe0, Bool.false_eq_true, ↓reduceIte]
  let a0 := (a.setRemapL4 0 id).setRemapL4 1 Algorithm.UNCOMPUTED
  let stackLimit := a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth
  let maxSteps := (a.cellMask + 1) * 8 + 1024
  have hmaxPos : 1 ≤ maxSteps.toNat := by
    dsimp only [maxSteps]
    have hadd : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.cellMask.toNat + 1 < 4294967296; omega)]
    have hmul : ((a.cellMask + 1) * 8).toNat = (a.cellMask.toNat + 1) * 8 := by
      rw [UInt32.toNat_mul, hadd]; change ((a.cellMask.toNat + 1) * 8) % 4294967296 = _; omega
    rw [UInt32.toNat_add, hmul]
    change ((a.cellMask.toNat + 1) * 8 + 1024) % 4294967296 ≥ 1
    omega
  have hmaxNe0 : maxSteps ≠ 0 := by
    intro h0; have := congrArg UInt32.toNat h0; change maxSteps.toNat = 0 at this; omega
  have hloop : a0.stepCellSerialLoop 1 stackLimit maxSteps = a0 := by
    rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
    simp only [hmaxNe0, ↓reduceDIte]
    have hov0 : a0.overflow = 0 := hov
    have hsp1 : ((1 : UInt32) == 0 || a0.overflow != 0) = false := by
      rw [hov0]; rfl
    simp only [hsp1, Bool.false_eq_true, ↓reduceIte]
    have hbase0 : ((1 : UInt32) - 1) * Algorithm.stepFrameWidth = 0 := rfl
    rw [hbase0]
    have hget0 : a0.remapL4[(0 : UInt32).toNat]! = id := by
      dsimp only [a0, Algorithm.FlatHashLifeArena.setRemapL4]
      rw [getElem!_set!_ne _ _ _ _ (by decide)]
      rw [show (0 : UInt32).toNat = 0 from rfl]
      rw [getElem!_set!_self _ _ _ (by omega)]
    rw [hget0]
    have hcc0 : a0.cellCount = a.cellCount := rfl
    have hnotge : ¬ (id ≥ a0.cellCount) := by
      rw [hcc0]; intro hge
      have := UInt32.lt_iff_toNat_lt.mp hid; have := UInt32.le_iff_toNat_le.mp hge; omega
    have hcsr0 : a0.cellStepRes[id.toNat]! = a.cellStepRes[id.toNat]! := rfl
    have hneUnc : (a0.cellStepRes[id.toNat]! != Algorithm.UNCOMPUTED) = true := by
      rw [hcsr0]; simp only [bne_iff_ne]; exact hmemo
    simp only [hnotge, ↓reduceIte, hneUnc]
    have hsub1 : (1 : UInt32) - 1 = 0 := rfl
    rw [hsub1]
    rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
    split
    · rfl
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  change (let a1 := a0.stepCellSerialLoop 1 stackLimit maxSteps
          let res := Algorithm.getCellStepRes a1 id
          if a1.overflow != 0 || res == Algorithm.UNCOMPUTED then (Algorithm.UNCOMPUTED, a1.setOverflow)
          else (res, a1)) = (a.cellStepRes[id.toNat]!, a0)
  rw [hloop]
  have hgetRes : Algorithm.getCellStepRes a0 id = a.cellStepRes[id.toNat]! := by
    unfold Algorithm.getCellStepRes
    have : id < a0.cellCount := hid
    simp only [this, ↓reduceIte]; rfl
  have hov0 : a0.overflow = 0 := hov
  have hcond : (a0.overflow != 0 || Algorithm.getCellStepRes a0 id == Algorithm.UNCOMPUTED) = false := by
    rw [hov0, hgetRes]
    simp only [bne_self_eq_false, Bool.false_or, beq_eq_false_iff_ne]
    exact hmemo
  dsimp only
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte, hgetRes]

private theorem abh_stepOneGen_empty_01 (a : Algorithm.FlatHashLifeArena)
    (hwf : Algorithm.ArenaWF a) (hov : a.overflow = 0)
    (hmaskLe : a.cellMask.toNat + 1 ≤ 262144)
    (hrem : 5 ≤ a.remapL4.size) (hrem32 : a.remapL4.size < 2 ^ 32)
    (hsr1 : a.cellStepRes[1]! = 0) (hsr2 : a.cellStepRes[2]! = 1)
    (id : UInt32) (hid01 : id = 0 ∨ id = 1) (ox oy : Int32)
    (hox : -2 ^ 29 ≤ ox.toInt ∧ ox.toInt ≤ 2 ^ 29)
    (hoy : -2 ^ 29 ≤ oy.toInt ∧ oy.toInt ≤ 2 ^ 29) :
    let r := a.stepOneGeneration ox oy id
    (r.2.l4Count = a.l4Count ∧ r.2.cellCount = a.cellCount ∧
     r.2.l4Mask = a.l4Mask ∧ r.2.cellMask = a.cellMask ∧
     r.2.overflow = 0 ∧ Algorithm.ArenaWF r.2 ∧
     r.2.remapL4.size = a.remapL4.size ∧
     r.2.cellStepRes = a.cellStepRes) ∧
    (r.1.2.2 = 0 ∨ r.1.2.2 = 1) ∧
    (ox.toInt - 64 ≤ r.1.1.toInt ∧ r.1.1.toInt ≤ ox.toInt + 64) ∧
    (oy.toInt - 64 ≤ r.1.2.1.toInt ∧ r.1.2.1.toInt ≤ oy.toInt + 64) := by
  have h56 : 56 ≤ a.cellCount.toNat := hwf.cellEmptyCount
  have h29 : (2 : Int) ^ 29 = 536870912 := by decide
  have hlo : (-2147483648 : Int64).toInt = -2147483648 := by decide
  have hhi : (2147483647 : Int64).toInt = 2147483647 := by decide
  rcases hid01 with rfl | rfl
  · -- id = 0 (empty Level 5 → expands to 2 (Level 7) → steps to 1 (Level 6))
    have h0lt : (0 : UInt32) < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by change 0 < a.cellCount.toNat; omega)
    have hnotge : ¬ ((0 : UInt32) ≥ a.cellCount) := by
      intro hge; have := UInt32.lt_iff_toNat_lt.mp h0lt; have := UInt32.le_iff_toNat_le.mp hge; omega
    have h2lt : (2 : UInt32) < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by change 2 < a.cellCount.toNat; omega)
    have hlv0 : a.cellLevel[0]! = 5 := UInt8.toNat_inj.mp (by simpa [Algorithm.cellLevelOf] using (hwf.cellEmpty 0 (by omega)).1)
    have hexp := abh_expandCentered_empty5 hwf hov
    have hsr2Ne : a.cellStepRes[2]! ≠ Algorithm.UNCOMPUTED := by rw [hsr2]; decide
    have hstep2 := abh_stepCellSerial_memo hov hmaskLe hrem hrem32 h2lt hsr2Ne
    rw [show (2 : UInt32).toNat = 2 from rfl, hsr2] at hstep2
    dsimp only
    unfold Algorithm.FlatHashLifeArena.stepOneGeneration
    simp only [hnotge, ↓reduceIte]
    have hdelta : (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2) : Int64).toInt = -16 := by
      decide
    have hnx : (ox.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2))).toInt =
        ox.toInt - 16 := by
      rw [Int64.toInt_add, Int32.toInt_toInt64, hdelta]
      unfold Int.bmod; dsimp only; omega
    have hny : (oy.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2))).toInt =
        oy.toInt - 16 := by
      rw [Int64.toInt_add, Int32.toInt_toInt64, hdelta]
      unfold Int.bmod; dsimp only; omega
    have hrange :
        (ox.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)) < -2147483648 ||
         ox.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)) > 2147483647 ||
         oy.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)) < -2147483648 ||
         oy.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)) > 2147483647) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
        Int64.lt_iff_toInt_lt, hnx, hny, hlo, hhi]
      omega
    have h5u32 : (5 : UInt8).toUInt32 = 5 := rfl
    have hnotGt30 : ¬ ((5 : UInt32) + 2 > 30) := by decide
    have hle5 : ((5 : UInt32) ≤ 5) := by decide
    have hov2 : ((a.setRemapL4 0 2).setRemapL4 1 Algorithm.UNCOMPUTED).overflow = 0 := hov
    rw [show (0 : UInt32).toNat = 0 from rfl, hlv0, h5u32]
    simp only [hle5, decide_true, Bool.true_or, ↓reduceIte, hnotGt30, hrange, Bool.false_eq_true, hexp, hov, hov2,
      bne_self_eq_false, hstep2]
    have hwf2 : Algorithm.ArenaWF ((a.setRemapL4 0 2).setRemapL4 1 Algorithm.UNCOMPUTED) :=
      (hwf.setRemapL4 0 2).setRemapL4 1 Algorithm.UNCOMPUTED
    have hsz2 : ((a.setRemapL4 0 2).setRemapL4 1 Algorithm.UNCOMPUTED).remapL4.size = a.remapL4.size := by
      simp [Algorithm.FlatHashLifeArena.setRemapL4]
    refine ⟨⟨rfl, rfl, rfl, rfl, trivial, hwf2, hsz2, rfl⟩, Or.inr trivial, ?_, ?_⟩
    · have := Algorithm.i64_toInt32_toInt (x := ox.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)))
        (by rw [hnx]; omega) (by rw [hnx]; omega)
      rw [this, hnx]; omega
    · have := Algorithm.i64_toInt32_toInt (x := oy.toInt64 + (-(3 * Algorithm.pow2Int64 (5 - 1)) + Algorithm.pow2Int64 (5 + 2 - 2)))
        (by rw [hny]; omega) (by rw [hny]; omega)
      rw [this, hny]; omega
  · -- id = 1 (empty Level 6 → no expand → steps to 0 (Level 5))
    have h1lt : (1 : UInt32) < a.cellCount := UInt32.lt_iff_toNat_lt.mpr (by change 1 < a.cellCount.toNat; omega)
    have h1notge : ¬ ((1 : UInt32) ≥ a.cellCount) := by
      intro hge; have := UInt32.lt_iff_toNat_lt.mp h1lt; have := UInt32.le_iff_toNat_le.mp hge; omega
    have hlv1 : a.cellLevel[1]! = 6 := UInt8.toNat_inj.mp (by simpa [Algorithm.cellLevelOf] using (hwf.cellEmpty 1 (by omega)).1)
    have hpop1 : a.cellPop[1]! = 0 := by
      have hp := hwf.cellPop 1 h1lt
      rw [show (1 : UInt32).toNat = 1 from rfl] at hp
      have hden1 := (Algorithm.NodeIs.emptyCell hwf 1 (by omega)).denoteCell_eq
      rw [show (1 : Nat).toUInt32 = 1 from rfl] at hden1
      rw [hden1] at hp
      exact hp
    have hneed1 : a.needToExpandCell 1 = false := by
      unfold Algorithm.FlatHashLifeArena.needToExpandCell
      simp only [h1notge, ↓reduceIte]
      have hss0 : Algorithm.centeredSubSubnodeSizeCell a 1 = 0 := by
        unfold Algorithm.centeredSubSubnodeSizeCell
        simp only [h1notge, ↓reduceIte]
        rw [show (1 : UInt32).toNat = 1 from rfl, hlv1]
        have hch := hwf.cellEmpty 1 (by omega)
        have hnw1 : a.cellNw[1]! = 0 := hch.2.1
        have hne1 : a.cellNe[1]! = 0 := hch.2.2.1
        have hsw1 : a.cellSw[1]! = 0 := hch.2.2.2.1
        have hse1 : a.cellSe[1]! = 0 := hch.2.2.2.2
        have hch0 := hwf.cellEmpty 0 (by omega)
        have hl40 := hwf.l4Empty
        have hnw0 : a.cellNw[0]! = 0 := hch0.2.1
        have hne0 : a.cellNe[0]! = 0 := hch0.2.2.1
        have hsw0 : a.cellSw[0]! = 0 := hch0.2.2.2.1
        have hse0 : a.cellSe[0]! = 0 := hch0.2.2.2.2
        rw [hnw1, hne1, hsw1, hse1]
        simp only [show ((6 : UInt8) == 5) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          show ((6 : UInt8) == 6) = true from rfl,
          show (0 : UInt32).toNat = 0 from rfl, hnw0, hne0, hsw0, hse0]
        rw [hl40.2.1, hl40.2.2.1, hl40.2.2.2.1, hl40.2.2.2.2]
        rfl
      rw [hss0, show (1 : UInt32).toNat = 1 from rfl, hpop1]
      rfl
    have hsr1Ne : a.cellStepRes[1]! ≠ Algorithm.UNCOMPUTED := by rw [hsr1]; decide
    have hstep1 := abh_stepCellSerial_memo hov hmaskLe hrem hrem32 h1lt hsr1Ne
    rw [show (1 : UInt32).toNat = 1 from rfl, hsr1] at hstep1
    dsimp only
    unfold Algorithm.FlatHashLifeArena.stepOneGeneration
    simp only [h1notge, hneed1, ↓reduceIte]
    have h6u32 : (6 : UInt8).toUInt32 = 6 := rfl
    have hle5 : ¬ ((6 : UInt32) ≤ 5) := by decide
    have hnotGt30 : ¬ ((6 : UInt32) > 30) := by decide
    have hdelta : ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)).toInt = 16 := by decide
    have hnx : (ox.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2))).toInt = ox.toInt + 16 := by
      rw [Int64.toInt_add, Int32.toInt_toInt64, hdelta]
      unfold Int.bmod; dsimp only; omega
    have hny : (oy.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2))).toInt = oy.toInt + 16 := by
      rw [Int64.toInt_add, Int32.toInt_toInt64, hdelta]
      unfold Int.bmod; dsimp only; omega
    have hrange :
        (ox.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)) < -2147483648 ||
         ox.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)) > 2147483647 ||
         oy.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)) < -2147483648 ||
         oy.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)) > 2147483647) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
        Int64.lt_iff_toInt_lt, hnx, hny, hlo, hhi]
      omega
    have hov1 : ((a.setRemapL4 0 1).setRemapL4 1 Algorithm.UNCOMPUTED).overflow = 0 := hov
    rw [show (1 : UInt32).toNat = 1 from rfl, hlv1, h6u32]
    simp only [hle5, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnotGt30, hrange, hov, hov1,
      bne_self_eq_false, hstep1]
    have hwf1 : Algorithm.ArenaWF ((a.setRemapL4 0 1).setRemapL4 1 Algorithm.UNCOMPUTED) :=
      (hwf.setRemapL4 0 1).setRemapL4 1 Algorithm.UNCOMPUTED
    have hsz1 : ((a.setRemapL4 0 1).setRemapL4 1 Algorithm.UNCOMPUTED).remapL4.size = a.remapL4.size := by
      simp [Algorithm.FlatHashLifeArena.setRemapL4]
    refine ⟨⟨rfl, rfl, rfl, rfl, trivial, hwf1, hsz1, rfl⟩, Or.inl trivial, ?_, ?_⟩
    · have := Algorithm.i64_toInt32_toInt (x := ox.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)))
        (by rw [hnx]; omega) (by rw [hnx]; omega)
      rw [this, hnx]; omega
    · have := Algorithm.i64_toInt32_toInt (x := oy.toInt64 + ((0 : Int64) + Algorithm.pow2Int64 (6 - 2)))
        (by rw [hny]; omega) (by rw [hny]; omega)
      rw [this, hny]; omega

/-- For ANY `n ≤ 24` and ANY freshly initialized `algSwFreshFlatArena capPow2` (`7 ≤ capPow2.toNat`,
e.g. default `capPow2 = 14`), stepping the empty root `rootId = 0` at `(0, 0)` for `n` generations
performs **ZERO** node allocations (`l4Count = 1, cellCount = 56`), never overflows (`overflow = 0`),
and never approaches capacity (`isNearCapacity = false` at every step `j < n`)! -/
theorem algSw_freshArena_empty_stepN (capPow2 : UInt32) (hcap : 7 ≤ capPow2.toNat)
    (n : Nat) (hn : n ≤ 24) :
    let a := algSwFreshFlatArena capPow2
    (a.stepOneGenerationN n 0 0 0).2.overflow = 0 ∧
    (a.stepOneGenerationN n 0 0 0).2.l4Count = 1 ∧
    (a.stepOneGenerationN n 0 0 0).2.cellCount = 56 ∧
    (∀ j < n, (a.stepOneGenerationN j 0 0 0).2.isNearCapacity = false) := by
  let a := algSwFreshFlatArena capPow2
  obtain ⟨hwf0, hov0, hl40, hcell0, hl4m0, hcellm0⟩ := algSwFreshFlatArena_spec capPow2
  have hp7 : 7 ≤ min (max capPow2.toNat 6) 18 := by omega
  have hp18 : min (max capPow2.toNat 6) 18 ≤ 18 := by omega
  have hcapEq : (1 : Nat) <<< min (max capPow2.toNat 6) 18 = 2 ^ min (max capPow2.toNat 6) 18 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hcapLo : 128 ≤ (1 : Nat) <<< min (max capPow2.toNat 6) 18 := by
    rw [hcapEq]; exact Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by omega) hp7)
  have hcapHi : (1 : Nat) <<< min (max capPow2.toNat 6) 18 ≤ 262144 := by
    rw [hcapEq]; exact Nat.le_trans (Nat.pow_le_pow_right (by omega) hp18) (by decide : 2 ^ 18 ≤ 262144)
  have hmNat : (UInt32.ofNat ((1 <<< min (max capPow2.toNat 6) 18) - 1)).toNat =
      (1 <<< min (max capPow2.toNat 6) 18) - 1 :=
    UInt32.toNat_ofNat_of_lt' (by change (1 <<< min (max capPow2.toNat 6) 18) - 1 < 4294967296; omega)
  have hnotNearOf : ∀ b : Algorithm.FlatHashLifeArena,
      b.l4Count = 1 → b.cellCount = 56 →
      b.l4Mask = UInt32.ofNat ((1 <<< min (max capPow2.toNat 6) 18) - 1) →
      b.cellMask = UInt32.ofNat ((1 <<< min (max capPow2.toNat 6) 18) - 1) →
      b.isNearCapacity = false := by
    intro b hbl4 hbcell hbl4m hbcellm
    unfold Algorithm.FlatHashLifeArena.isNearCapacity
    rw [hbl4, hbcell, hbl4m, hbcellm]
    have hmAdd : (UInt32.ofNat ((1 <<< min (max capPow2.toNat 6) 18) - 1) + 1).toNat =
        1 <<< min (max capPow2.toNat 6) 18 := by
      rw [UInt32.toNat_add, hmNat, UInt32.toNat_one,
        Nat.mod_eq_of_lt (by change (1 <<< min (max capPow2.toNat 6) 18) - 1 + 1 < 4294967296; omega)]
      omega
    have hmul3 : ((UInt32.ofNat ((1 <<< min (max capPow2.toNat 6) 18) - 1) + 1) * 3).toNat =
        (1 <<< min (max capPow2.toNat 6) 18) * 3 := by
      rw [UInt32.toNat_mul, hmAdd]
      change ((1 <<< min (max capPow2.toNat 6) 18) * 3) % 4294967296 = (1 <<< min (max capPow2.toNat 6) 18) * 3
      omega
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le,
      UInt32.le_iff_toNat_le, hmul3]
    constructor
    · change ¬ (1 <<< min (max capPow2.toNat 6) 18) * 3 ≤ (1 * 4 : UInt32).toNat
      have : (1 * 4 : UInt32).toNat = 4 := rfl
      omega
    · change ¬ (1 <<< min (max capPow2.toNat 6) 18) * 3 ≤ (56 * 4 : UInt32).toNat
      have : (56 * 4 : UInt32).toNat = 224 := rfl
      omega
  have hrem0 : 5 ≤ a.remapL4.size ∧ a.remapL4.size < 2 ^ 32 := by
    have hsz := algSwFreshFlatArena_remapL4_size capPow2
    change 5 ≤ (algSwFreshFlatArena capPow2).remapL4.size ∧ (algSwFreshFlatArena capPow2).remapL4.size < 2 ^ 32
    rw [hsz]; omega
  have hmaskLe0 : a.cellMask.toNat + 1 ≤ 262144 := by
    change (algSwFreshFlatArena capPow2).cellMask.toNat + 1 ≤ 262144
    rw [hcellm0, hmNat]; omega
  have hgen : ∀ k : Nat, k ≤ 24 → ∀ (b : Algorithm.FlatHashLifeArena) (ox oy : Int32) (id : UInt32),
      Algorithm.ArenaWF b → b.overflow = 0 →
      b.l4Count = 1 → b.cellCount = 56 →
      b.l4Mask = a.l4Mask → b.cellMask = a.cellMask →
      5 ≤ b.remapL4.size → b.remapL4.size < 2 ^ 32 →
      b.cellStepRes[1]! = 0 → b.cellStepRes[2]! = 1 →
      (id = 0 ∨ id = 1) →
      (-(2 ^ 29 : Int) + 64 * (k : Int) ≤ ox.toInt ∧ ox.toInt ≤ (2 ^ 29 : Int) - 64 * (k : Int)) →
      (-(2 ^ 29 : Int) + 64 * (k : Int) ≤ oy.toInt ∧ oy.toInt ≤ (2 ^ 29 : Int) - 64 * (k : Int)) →
      (b.stepOneGenerationN k ox oy id).2.overflow = 0 ∧
      (b.stepOneGenerationN k ox oy id).2.l4Count = 1 ∧
      (b.stepOneGenerationN k ox oy id).2.cellCount = 56 ∧
      (b.stepOneGenerationN k ox oy id).2.l4Mask = a.l4Mask ∧
      (b.stepOneGenerationN k ox oy id).2.cellMask = a.cellMask := by
    intro k
    induction k with
    | zero =>
      intro _ b _ _ _ _ hov bl4 bcell bl4m bcellm _ _ _ _ _ _ _
      exact ⟨hov, bl4, bcell, bl4m, bcellm⟩
    | succ m ih =>
      intro hm b ox oy id bwf bov bl4 bcell bl4m bcellm brem brem32 bsr1 bsr2 hid hox hoy
      have hbmaskLe : b.cellMask.toNat + 1 ≤ 262144 := by rw [bcellm]; exact hmaskLe0
      have hstep := abh_stepOneGen_empty_01 b bwf bov hbmaskLe brem brem32 bsr1 bsr2 id hid ox oy
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      dsimp only at hstep
      unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
      dsimp only
      rcases hres : b.stepOneGeneration ox oy id with ⟨⟨ox', oy', id'⟩, b'⟩
      rw [hres] at hstep
      dsimp only at hstep
      have hneUnc : (id' == Algorithm.UNCOMPUTED) = false := by
        rcases hstep.2.1 with h0 | h1
        · rw [h0]; rfl
        · rw [h1]; rfl
      simp only [hneUnc, Bool.false_eq_true, ↓reduceIte]
      have hs := hstep.1
      have hox' := hstep.2.2.1
      have hoy' := hstep.2.2.2
      exact ih (by omega) b' ox' oy' id' hs.2.2.2.2.2.1 hs.2.2.2.2.1
        (hs.1.trans bl4) (hs.2.1.trans bcell) (hs.2.2.1.trans bl4m) (hs.2.2.2.1.trans bcellm)
        (by rw [hs.2.2.2.2.2.2.1]; exact brem) (by rw [hs.2.2.2.2.2.2.1]; exact brem32)
        (by rw [hs.2.2.2.2.2.2.2]; exact bsr1) (by rw [hs.2.2.2.2.2.2.2]; exact bsr2)
        hstep.2.1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  have h29 : (2 : Int) ^ 29 = 536870912 := by decide
  have h0x : (0 : Int32).toInt = 0 := rfl
  have hsr1 : a.cellStepRes[1]! = 0 := (abh_freshArena_emptySlot capPow2 1 (by omega)).2.2.2.2.2.2
  have hsr2 : a.cellStepRes[2]! = 1 := (abh_freshArena_emptySlot capPow2 2 (by omega)).2.2.2.2.2.2
  have hfin : ∀ j ≤ 24,
      (a.stepOneGenerationN j 0 0 0).2.overflow = 0 ∧
      (a.stepOneGenerationN j 0 0 0).2.l4Count = 1 ∧
      (a.stepOneGenerationN j 0 0 0).2.cellCount = 56 ∧
      (a.stepOneGenerationN j 0 0 0).2.l4Mask = a.l4Mask ∧
      (a.stepOneGenerationN j 0 0 0).2.cellMask = a.cellMask := fun j hj =>
    hgen j hj a 0 0 0 hwf0 hov0 hl40 hcell0 rfl rfl hrem0.1 hrem0.2 hsr1 hsr2 (Or.inl rfl)
      ⟨by rw [h0x]; omega, by rw [h0x]; omega⟩ ⟨by rw [h0x]; omega, by rw [h0x]; omega⟩
  refine ⟨(hfin n hn).1, (hfin n hn).2.1, (hfin n hn).2.2.1, fun j hj => ?_⟩
  have hf := hfin j (by omega)
  exact hnotNearOf _ hf.2.1 hf.2.2.1 (hf.2.2.2.1.trans hl4m0) (hf.2.2.2.2.trans hcellm0)

/-- `algSwBuildQuadtree [] (algSwFreshFlatArena capPow2)` returns `(some (0, 0, 0), algSwFreshFlatArena capPow2)`
symbolically for EVERY `capPow2` (zero allocations, exact pre-interned Level-5 empty node!). -/
theorem algSwBuildQuadtree_nil_fresh (capPow2 : UInt32) :
    algSwBuildQuadtree [] (algSwFreshFlatArena capPow2) = (some (0, 0, 0), algSwFreshFlatArena capPow2) := by
  unfold algSwBuildQuadtree
  simp only [List.map_nil]
  have hmc : Algorithm.cellsToMacroCell (#[] : Array UInt64) = (2147483648, 2147483648, Algorithm.emptyAtHeight 1) := rfl
  have hkc : (keyCoordinateModel 2147483648).toInt32 = 0 := rfl
  change algSwInternMacroCell (keyCoordinateModel (Algorithm.cellsToMacroCell #[]).1).toInt32
    (keyCoordinateModel (Algorithm.cellsToMacroCell #[]).2.1).toInt32
    (Algorithm.cellsToMacroCell #[]).2.2 (algSwFreshFlatArena capPow2) = _
  rw [hmc, hkc]
  dsimp only
  have he1 : Algorithm.emptyAtHeight 1 =
      Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
        (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0) := by
    rw [Algorithm.emptyAtHeight.eq_1, dite_eq_right (fun h => absurd h (by decide : (1 : UInt32) ≠ 0))]
    change Algorithm.makeCellNode (Algorithm.emptyAtHeight 0) (Algorithm.emptyAtHeight 0)
      (Algorithm.emptyAtHeight 0) (Algorithm.emptyAtHeight 0) = _
    rw [Algorithm.emptyAtHeight.eq_1]
    rfl
  rw [he1]
  unfold algSwInternMacroCell
  dsimp only [Algorithm.makeCellNode]
  have hdag0 : algSwDagInternAux [] (algSwFreshFlatArena capPow2)
      (Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
        (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)) =
      (0, [(Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
        (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0), 0)], algSwFreshFlatArena capPow2) := by
    unfold algSwDagInternAux
    dsimp only [List.find?, Algorithm.makeCellNode]
    have hneeds : Algorithm.importNeedsChildren
        (Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
          (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)) = false := by decide
    have himp : (algSwFreshFlatArena capPow2).importMacroCellNode
        (Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
          (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0))
        Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED Algorithm.UNCOMPUTED =
        (0, algSwFreshFlatArena capPow2) := by
      unfold Algorithm.FlatHashLifeArena.importMacroCellNode
      have hemp : Algorithm.importsAsEmpty
          (Algorithm.makeCellNode (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)
            (Algorithm.makeLevel4Node 0 0 0 0) (Algorithm.makeLevel4Node 0 0 0 0)) = true := by decide
      simp only [Algorithm.makeCellNode] at hemp ⊢
      simp only [hemp, ↓reduceIte]
      rfl
    dsimp only [Algorithm.makeCellNode] at hneeds himp ⊢
    simp only [hneeds, Bool.false_eq_true, ↓reduceIte, himp]
  dsimp only [Algorithm.makeCellNode] at hdag0
  rw [hdag0]
  rfl

/-- Concrete blinker pattern `[(0, -1), (0, 0), (0, 1)]` (period-2 Conway oscillator). -/
def algSwBlinkerCells : List Coord := [(0, -1), (0, 0), (0, 1)]

/-- Concrete block pattern `[(0, 0), (1, 0), (0, 1), (1, 1)]` (period-1 Conway still life). -/
def algSwBlockCells : List Coord := [(0, 0), (1, 0), (0, 1), (1, 1)]

/-! ### Section 4b: Symbolic Node-Count Budget & Universal Non-Empty Normal-Mode Flat Arena Witnesses -/

private structure AbhArenaBounds (a b : Algorithm.FlatHashLifeArena) (dl4 dcell : Nat) : Prop where
  ovf : b.overflow = 0
  l4 : b.l4Count.toNat ≤ a.l4Count.toNat + dl4
  cell : b.cellCount.toNat ≤ a.cellCount.toNat + dcell
  l4Mask : b.l4Mask = a.l4Mask
  cellMask : b.cellMask = a.cellMask
  remapSz : b.remapL4.size = a.remapL4.size

private theorem abh_bounds_refl {a : Algorithm.FlatHashLifeArena} (hov : a.overflow = 0) :
    AbhArenaBounds a a 0 0 :=
  ⟨hov, by omega, by omega, rfl, rfl, rfl⟩

private theorem abh_bounds_trans {a b c : Algorithm.FlatHashLifeArena} {dl1 dc1 dl2 dc2 : Nat}
    (h1 : AbhArenaBounds a b dl1 dc1) (h2 : AbhArenaBounds b c dl2 dc2) :
    AbhArenaBounds a c (dl1 + dl2) (dc1 + dc2) :=
  ⟨h2.ovf, by have := h1.l4; have := h2.l4; omega, by have := h1.cell; have := h2.cell; omega,
   h2.l4Mask.trans h1.l4Mask, h2.cellMask.trans h1.cellMask, h2.remapSz.trans h1.remapSz⟩

private theorem abh_bounds_mono {a b : Algorithm.FlatHashLifeArena} {dl1 dc1 dl2 dc2 : Nat}
    (h : AbhArenaBounds a b dl1 dc1) (hdl : dl1 ≤ dl2) (hdc : dc1 ≤ dc2) :
    AbhArenaBounds a b dl2 dc2 :=
  ⟨h.ovf, by have := h.l4; omega, by have := h.cell; omega, h.l4Mask, h.cellMask, h.remapSz⟩

private theorem abh_bounds_setRemapL4 {a : Algorithm.FlatHashLifeArena} (hov : a.overflow = 0)
    (i v : UInt32) : AbhArenaBounds a (a.setRemapL4 i v) 0 0 :=
  ⟨hov, by simp [Algorithm.FlatHashLifeArena.setRemapL4],
   by simp [Algorithm.FlatHashLifeArena.setRemapL4], rfl, rfl,
   by simp [Algorithm.FlatHashLifeArena.setRemapL4]⟩

private theorem abh_bounds_setCellStepRes {a : Algorithm.FlatHashLifeArena} (hov : a.overflow = 0)
    (i v : UInt32) : AbhArenaBounds a (a.setCellStepRes i v) 0 0 :=
  ⟨hov, by simp [Algorithm.FlatHashLifeArena.setCellStepRes],
   by simp [Algorithm.FlatHashLifeArena.setCellStepRes], rfl, rfl, rfl⟩

private theorem abh_bounds_stepLevel4 {a : Algorithm.FlatHashLifeArena} (hov : a.overflow = 0)
    (id : UInt32) : AbhArenaBounds a (a.stepLevel4 id).2 0 0 := by
  unfold Algorithm.FlatHashLifeArena.stepLevel4
  split
  · exact abh_bounds_refl hov
  · dsimp only
    split
    · exact abh_bounds_refl hov
    · exact ⟨hov, by simp [Algorithm.FlatHashLifeArena.setL4StepRes],
             by simp [Algorithm.FlatHashLifeArena.setL4StepRes], rfl, rfl, rfl⟩

private theorem abh_internLevel4_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hm : a.l4Mask.toNat + 1 < 2 ^ 32)
    (hroom : a.l4Count.toNat + 1 ≤ a.l4Mask.toNat + 1)
    (nw ne sw se : UInt64) :
    AbhArenaBounds a (a.internLevel4 nw ne sw se).2 1 0 := by
  unfold Algorithm.FlatHashLifeArena.internLevel4
  rw [hov]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · split
    · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
    · have hnotge : ¬ (a.l4Count ≥ a.l4Mask + 1) := by
        intro hge
        have hle := UInt32.le_iff_toNat_le.mp hge
        have hadd : (a.l4Mask + 1).toNat = a.l4Mask.toNat + 1 := by
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.l4Mask.toNat + 1 < 4294967296; omega)]
        rw [hadd] at hle; omega
      simp only [hnotge, ↓reduceIte]
      have hinc : (a.l4Count + 1).toNat = a.l4Count.toNat + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.l4Count.toNat + 1 < 4294967296; omega)]
      exact ⟨rfl, by dsimp only; rw [hinc]; exact Nat.le_refl _, by dsimp only; omega, rfl, rfl, rfl⟩

private theorem abh_internCellNode_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hroom : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (lvl : UInt8) (nw ne sw se : UInt32) :
    AbhArenaBounds a (a.internCellNode lvl nw ne sw se).2 0 1 := by
  unfold Algorithm.FlatHashLifeArena.internCellNode
  rw [hov]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · split
    · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
    · have hnotge : ¬ (a.cellCount ≥ a.cellMask + 1) := by
        intro hge
        have hle := UInt32.le_iff_toNat_le.mp hge
        have hadd : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := by
          rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.cellMask.toNat + 1 < 4294967296; omega)]
        rw [hadd] at hle; omega
      simp only [hnotge, ↓reduceIte]
      have hinc : (a.cellCount + 1).toNat = a.cellCount.toNat + 1 := by
        rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.cellCount.toNat + 1 < 4294967296; omega)]
      exact ⟨rfl, by dsimp only; omega, by dsimp only; rw [hinc]; exact Nat.le_refl _, rfl, rfl, rfl⟩

private theorem abh_centeredSubnode_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 1 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (id : UInt32) : AbhArenaBounds a (a.centeredSubnode id).2 1 1 := by
  unfold Algorithm.FlatHashLifeArena.centeredSubnode
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    split
    · exact abh_bounds_mono (abh_internLevel4_budget hov hlm hl _ _ _ _) (by omega) (by omega)
    · exact abh_bounds_mono (abh_internCellNode_budget hov hcm hc _ _ _ _ _) (by omega) (by omega)

private theorem abh_centeredHorizontal_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 1 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (w e : UInt32) : AbhArenaBounds a (a.centeredHorizontal w e).2 1 1 := by
  unfold Algorithm.FlatHashLifeArena.centeredHorizontal
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    split
    · exact abh_bounds_mono (abh_internLevel4_budget hov hlm hl _ _ _ _) (by omega) (by omega)
    · exact abh_bounds_mono (abh_internCellNode_budget hov hcm hc _ _ _ _ _) (by omega) (by omega)

private theorem abh_centeredVertical_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 1 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (n s : UInt32) : AbhArenaBounds a (a.centeredVertical n s).2 1 1 := by
  unfold Algorithm.FlatHashLifeArena.centeredVertical
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    split
    · exact abh_bounds_mono (abh_internLevel4_budget hov hlm hl _ _ _ _) (by omega) (by omega)
    · exact abh_bounds_mono (abh_internCellNode_budget hov hcm hc _ _ _ _ _) (by omega) (by omega)

private theorem abh_centeredSubSubnode_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 1 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (id : UInt32) : AbhArenaBounds a (a.centeredSubSubnode id).2 1 1 := by
  unfold Algorithm.FlatHashLifeArena.centeredSubSubnode
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    split
    · exact abh_bounds_mono (abh_internLevel4_budget hov hlm hl _ _ _ _) (by omega) (by omega)
    · exact abh_bounds_mono (abh_internCellNode_budget hov hcm hc _ _ _ _ _) (by omega) (by omega)

private theorem abh_expandLevel4Centered_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 4 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 5 ≤ a.cellMask.toNat + 1)
    (id : UInt32) : AbhArenaBounds a (a.expandLevel4Centered id).2 4 5 := by
  unfold Algorithm.FlatHashLifeArena.expandLevel4Centered
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    rcases e1 : a.internLevel4 0 0 0 a.l4Nw[id.toNat]! with ⟨x1, a1⟩
    have b1 := abh_internLevel4_budget hov hlm (by omega) 0 0 0 a.l4Nw[id.toNat]!; rw [e1] at b1; dsimp only at b1
    rcases e2 : a1.internLevel4 0 0 a1.l4Ne[id.toNat]! 0 with ⟨x2, a2⟩
    have b2' := abh_internLevel4_budget b1.ovf (by rw [b1.l4Mask]; exact hlm) (by have := b1.l4; rw [b1.l4Mask]; omega) 0 0 a1.l4Ne[id.toNat]! 0
    rw [e2] at b2'; dsimp only at b2'; have b2 := abh_bounds_trans b1 b2'
    rcases e3 : a2.internLevel4 0 a2.l4Sw[id.toNat]! 0 0 with ⟨x3, a3⟩
    have b3' := abh_internLevel4_budget b2.ovf (by rw [b2.l4Mask]; exact hlm) (by have := b2.l4; rw [b2.l4Mask]; omega) 0 a2.l4Sw[id.toNat]! 0 0
    rw [e3] at b3'; dsimp only at b3'; have b3 := abh_bounds_trans b2 b3'
    rcases e4 : a3.internLevel4 a3.l4Se[id.toNat]! 0 0 0 with ⟨x4, a4⟩
    have b4' := abh_internLevel4_budget b3.ovf (by rw [b3.l4Mask]; exact hlm) (by have := b3.l4; rw [b3.l4Mask]; omega) a3.l4Se[id.toNat]! 0 0 0
    rw [e4] at b4'; dsimp only at b4'; have b4 := abh_bounds_trans b3 b4'
    rcases e5 : a4.internCellNode 5 0 0 0 x1 with ⟨q1, a5⟩
    have b5' := abh_internCellNode_budget b4.ovf (by rw [b4.cellMask]; exact hcm) (by have := b4.cell; rw [b4.cellMask]; omega) 5 0 0 0 x1
    rw [e5] at b5'; dsimp only at b5'; have b5 := abh_bounds_trans b4 b5'
    rcases e6 : a5.internCellNode 5 0 0 x2 0 with ⟨q2, a6⟩
    have b6' := abh_internCellNode_budget b5.ovf (by rw [b5.cellMask]; exact hcm) (by have := b5.cell; rw [b5.cellMask]; omega) 5 0 0 x2 0
    rw [e6] at b6'; dsimp only at b6'; have b6 := abh_bounds_trans b5 b6'
    rcases e7 : a6.internCellNode 5 0 x3 0 0 with ⟨q3, a7⟩
    have b7' := abh_internCellNode_budget b6.ovf (by rw [b6.cellMask]; exact hcm) (by have := b6.cell; rw [b6.cellMask]; omega) 5 0 x3 0 0
    rw [e7] at b7'; dsimp only at b7'; have b7 := abh_bounds_trans b6 b7'
    rcases e8 : a7.internCellNode 5 x4 0 0 0 with ⟨q4, a8⟩
    have b8' := abh_internCellNode_budget b7.ovf (by rw [b7.cellMask]; exact hcm) (by have := b7.cell; rw [b7.cellMask]; omega) 5 x4 0 0 0
    rw [e8] at b8'; dsimp only at b8'; have b8 := abh_bounds_trans b7 b8'
    have b9' := abh_internCellNode_budget b8.ovf (by rw [b8.cellMask]; exact hcm) (by have := b8.cell; rw [b8.cellMask]; omega) 6 q1 q2 q3 q4
    exact abh_bounds_mono (abh_bounds_trans b8 b9') (by omega) (by omega)

private theorem abh_expandCentered_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hc : a.cellCount.toNat + 9 ≤ a.cellMask.toNat + 1)
    (id : UInt32) : AbhArenaBounds a (a.expandCentered id).2 0 9 := by
  unfold Algorithm.FlatHashLifeArena.expandCentered
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    let lvl := a.cellLevel[id.toNat]!
    let ek := Algorithm.emptyNodeForLevel (lvl.toUInt32 - 1)
    let ek1 := Algorithm.emptyNodeForLevel lvl.toUInt32
    rcases e1 : a.internCellNode lvl ek ek ek a.cellNw[id.toNat]! with ⟨x1, a1⟩
    have b1 := abh_internCellNode_budget hov hcm (by omega) lvl ek ek ek a.cellNw[id.toNat]!; rw [e1] at b1; dsimp only at b1
    rcases e2 : a1.internCellNode lvl ek ek a1.cellNe[id.toNat]! ek with ⟨x2, a2⟩
    have b2' := abh_internCellNode_budget b1.ovf (by rw [b1.cellMask]; exact hcm) (by have := b1.cell; rw [b1.cellMask]; omega) lvl ek ek a1.cellNe[id.toNat]! ek
    rw [e2] at b2'; dsimp only at b2'; have b2 := abh_bounds_trans b1 b2'
    rcases e3 : a2.internCellNode lvl ek a2.cellSw[id.toNat]! ek ek with ⟨x3, a3⟩
    have b3' := abh_internCellNode_budget b2.ovf (by rw [b2.cellMask]; exact hcm) (by have := b2.cell; rw [b2.cellMask]; omega) lvl ek a2.cellSw[id.toNat]! ek ek
    rw [e3] at b3'; dsimp only at b3'; have b3 := abh_bounds_trans b2 b3'
    rcases e4 : a3.internCellNode lvl a3.cellSe[id.toNat]! ek ek ek with ⟨x4, a4⟩
    have b4' := abh_internCellNode_budget b3.ovf (by rw [b3.cellMask]; exact hcm) (by have := b3.cell; rw [b3.cellMask]; omega) lvl a3.cellSe[id.toNat]! ek ek ek
    rw [e4] at b4'; dsimp only at b4'; have b4 := abh_bounds_trans b3 b4'
    rcases e5 : a4.internCellNode (lvl + 1) ek1 ek1 ek1 x1 with ⟨q1, a5⟩
    have b5' := abh_internCellNode_budget b4.ovf (by rw [b4.cellMask]; exact hcm) (by have := b4.cell; rw [b4.cellMask]; omega) (lvl + 1) ek1 ek1 ek1 x1
    rw [e5] at b5'; dsimp only at b5'; have b5 := abh_bounds_trans b4 b5'
    rcases e6 : a5.internCellNode (lvl + 1) ek1 ek1 x2 ek1 with ⟨q2, a6⟩
    have b6' := abh_internCellNode_budget b5.ovf (by rw [b5.cellMask]; exact hcm) (by have := b5.cell; rw [b5.cellMask]; omega) (lvl + 1) ek1 ek1 x2 ek1
    rw [e6] at b6'; dsimp only at b6'; have b6 := abh_bounds_trans b5 b6'
    rcases e7 : a6.internCellNode (lvl + 1) ek1 x3 ek1 ek1 with ⟨q3, a7⟩
    have b7' := abh_internCellNode_budget b6.ovf (by rw [b6.cellMask]; exact hcm) (by have := b6.cell; rw [b6.cellMask]; omega) (lvl + 1) ek1 x3 ek1 ek1
    rw [e7] at b7'; dsimp only at b7'; have b7 := abh_bounds_trans b6 b7'
    rcases e8 : a7.internCellNode (lvl + 1) x4 ek1 ek1 ek1 with ⟨q4, a8⟩
    have b8' := abh_internCellNode_budget b7.ovf (by rw [b7.cellMask]; exact hcm) (by have := b7.cell; rw [b7.cellMask]; omega) (lvl + 1) x4 ek1 ek1 ek1
    rw [e8] at b8'; dsimp only at b8'; have b8 := abh_bounds_trans b7 b8'
    have b9' := abh_internCellNode_budget b8.ovf (by rw [b8.cellMask]; exact hcm) (by have := b8.cell; rw [b8.cellMask]; omega) (lvl + 2) q1 q2 q3 q4
    exact abh_bounds_mono (abh_bounds_trans b8 b9') (by omega) (by omega)

private theorem abh_stepLevel5_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 5 ≤ a.l4Mask.toNat + 1)
    {id : UInt32} (hlv5 : a.cellLevel[id.toNat]! = 5) :
    AbhArenaBounds a (a.stepLevel5 id).2 5 0 := by
  have hq : ∀ (b : Algorithm.FlatHashLifeArena), b.overflow = 0 → b.l4Mask = a.l4Mask →
      b.l4Count.toNat + 1 ≤ b.l4Mask.toNat + 1 → b.cellLevel[id.toNat]! = 5 →
      AbhArenaBounds b (b.quadrantNW id).2 1 0 ∧
      AbhArenaBounds b (b.quadrantNE id).2 1 0 ∧
      AbhArenaBounds b (b.quadrantSW id).2 1 0 ∧
      AbhArenaBounds b (b.quadrantSE id).2 1 0 := by
    intro b hbov hbm hbr hblv
    have hbm' : b.l4Mask.toNat + 1 < 2 ^ 32 := by rw [hbm]; exact hlm
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Algorithm.FlatHashLifeArena.quadrantNW
      split
      · exact abh_bounds_mono (abh_bounds_refl hbov) (by omega) (by omega)
      · dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]
        exact abh_internLevel4_budget hbov hbm' hbr _ _ _ _
    · unfold Algorithm.FlatHashLifeArena.quadrantNE
      split
      · exact abh_bounds_mono (abh_bounds_refl hbov) (by omega) (by omega)
      · dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]
        exact abh_internLevel4_budget hbov hbm' hbr _ _ _ _
    · unfold Algorithm.FlatHashLifeArena.quadrantSW
      split
      · exact abh_bounds_mono (abh_bounds_refl hbov) (by omega) (by omega)
      · dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]
        exact abh_internLevel4_budget hbov hbm' hbr _ _ _ _
    · unfold Algorithm.FlatHashLifeArena.quadrantSE
      split
      · exact abh_bounds_mono (abh_bounds_refl hbov) (by omega) (by omega)
      · dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]
        exact abh_internLevel4_budget hbov hbm' hbr _ _ _ _
  have hqCellLv : ∀ (b : Algorithm.FlatHashLifeArena), b.cellLevel[id.toNat]! = 5 →
      (b.quadrantNW id).2.cellLevel = b.cellLevel ∧
      (b.quadrantNE id).2.cellLevel = b.cellLevel ∧
      (b.quadrantSW id).2.cellLevel = b.cellLevel := by
    intro b hblv
    have hil : ∀ nw ne sw se, (b.internLevel4 nw ne sw se).2.cellLevel = b.cellLevel := by
      intro nw ne sw se; unfold Algorithm.FlatHashLifeArena.internLevel4
      split
      · rfl
      · split
        · rfl
        · dsimp only
          split
          · rfl
          · split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · unfold Algorithm.FlatHashLifeArena.quadrantNW; split; · rfl
      dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]; exact hil _ _ _ _
    · unfold Algorithm.FlatHashLifeArena.quadrantNE; split; · rfl
      dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]; exact hil _ _ _ _
    · unfold Algorithm.FlatHashLifeArena.quadrantSW; split; · rfl
      dsimp only; rw [hblv]; simp only [beq_self_eq_true, ↓reduceIte]; exact hil _ _ _ _
  unfold Algorithm.FlatHashLifeArena.stepLevel5
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    split
    · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
    · rcases e1 : a.quadrantNW id with ⟨q1, a1⟩
      have b1 := (hq a hov rfl (by omega) hlv5).1; rw [e1] at b1; dsimp only at b1
      have hlv1 : a1.cellLevel[id.toNat]! = 5 := by
        have := (hqCellLv a hlv5).1; rw [e1] at this; dsimp only at this; rw [this]; exact hlv5
      rcases e2 : a1.quadrantNE id with ⟨q2, a2⟩
      have b2' := (hq a1 b1.ovf b1.l4Mask (by have := b1.l4; rw [b1.l4Mask]; omega) hlv1).2.1; rw [e2] at b2'; dsimp only at b2'
      have b2 := abh_bounds_trans b1 b2'
      have hlv2 : a2.cellLevel[id.toNat]! = 5 := by
        have := (hqCellLv a1 hlv1).2.1; rw [e2] at this; dsimp only at this; rw [this]; exact hlv1
      rcases e3 : a2.quadrantSW id with ⟨q3, a3⟩
      have b3' := (hq a2 b2.ovf b2.l4Mask (by have := b2.l4; rw [b2.l4Mask]; omega) hlv2).2.2.1; rw [e3] at b3'; dsimp only at b3'
      have b3 := abh_bounds_trans b2 b3'
      have hlv3 : a3.cellLevel[id.toNat]! = 5 := by
        have := (hqCellLv a2 hlv2).2.2; rw [e3] at this; dsimp only at this; rw [this]; exact hlv2
      rcases e4 : a3.quadrantSE id with ⟨q4, a4⟩
      have b4' := (hq a3 b3.ovf b3.l4Mask (by have := b3.l4; rw [b3.l4Mask]; omega) hlv3).2.2.2; rw [e4] at b4'; dsimp only at b4'
      have b4 := abh_bounds_trans b3 b4'
      have hov4 : a4.overflow = 0 := b4.ovf
      simp only [hov4, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rcases e5 : a4.stepLevel4 q1 with ⟨r1, a5⟩
      have b5' := abh_bounds_stepLevel4 b4.ovf q1; rw [e5] at b5'; dsimp only at b5'
      have b5 := abh_bounds_trans b4 b5'
      rcases e6 : a5.stepLevel4 q2 with ⟨r2, a6⟩
      have b6' := abh_bounds_stepLevel4 b5.ovf q2; rw [e6] at b6'; dsimp only at b6'
      have b6 := abh_bounds_trans b5 b6'
      rcases e7 : a6.stepLevel4 q3 with ⟨r3, a7⟩
      have b7' := abh_bounds_stepLevel4 b6.ovf q3; rw [e7] at b7'; dsimp only at b7'
      have b7 := abh_bounds_trans b6 b7'
      rcases e8 : a7.stepLevel4 q4 with ⟨r4, a8⟩
      have b8' := abh_bounds_stepLevel4 b7.ovf q4; rw [e8] at b8'; dsimp only at b8'
      have b8 := abh_bounds_trans b7 b8'
      rcases e9 : a8.internLevel4 r1 r2 r3 r4 with ⟨resId, a9⟩
      have b9' := abh_internLevel4_budget b8.ovf (by rw [b8.l4Mask]; exact hlm)
        (by have := b8.l4; rw [b8.l4Mask]; omega) r1 r2 r3 r4
      rw [e9] at b9'; dsimp only at b9'
      have b9 := abh_bounds_trans b8 b9'
      have hov9 : a9.overflow = 0 := b9.ovf
      simp only [hov9, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact abh_bounds_mono (abh_bounds_trans b9 (abh_bounds_setCellStepRes b9.ovf id resId)) (by omega) (by omega)

private theorem abh_expandFrame_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hlm : a.l4Mask.toNat + 1 < 2 ^ 32) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hl : a.l4Count.toNat + 9 ≤ a.l4Mask.toNat + 1) (hc : a.cellCount.toNat + 13 ≤ a.cellMask.toNat + 1)
    (id base : UInt32) : AbhArenaBounds a (a.expandFrame id base) 9 13 := by
  unfold Algorithm.FlatHashLifeArena.expandFrame
  split
  · exact abh_bounds_mono (abh_bounds_refl hov) (by omega) (by omega)
  · dsimp only
    rcases e1 : a.centeredSubnode a.cellNw[id.toNat]! with ⟨n00, a1⟩
    have b1 := abh_centeredSubnode_budget hov hlm hcm (by omega) (by omega) a.cellNw[id.toNat]!; rw [e1] at b1; dsimp only at b1
    rcases e2 : a1.centeredHorizontal a1.cellNw[id.toNat]! a1.cellNe[id.toNat]! with ⟨n01, a2⟩
    have b2' := abh_centeredHorizontal_budget b1.ovf (by rw [b1.l4Mask]; exact hlm) (by rw [b1.cellMask]; exact hcm)
      (by have := b1.l4; rw [b1.l4Mask]; omega) (by have := b1.cell; rw [b1.cellMask]; omega) a1.cellNw[id.toNat]! a1.cellNe[id.toNat]!
    rw [e2] at b2'; dsimp only at b2'; have b2 := abh_bounds_trans b1 b2'
    rcases e3 : a2.centeredSubnode a2.cellNe[id.toNat]! with ⟨n02, a3⟩
    have b3' := abh_centeredSubnode_budget b2.ovf (by rw [b2.l4Mask]; exact hlm) (by rw [b2.cellMask]; exact hcm)
      (by have := b2.l4; rw [b2.l4Mask]; omega) (by have := b2.cell; rw [b2.cellMask]; omega) a2.cellNe[id.toNat]!
    rw [e3] at b3'; dsimp only at b3'; have b3 := abh_bounds_trans b2 b3'
    rcases e4 : a3.centeredVertical a3.cellNw[id.toNat]! a3.cellSw[id.toNat]! with ⟨n10, a4⟩
    have b4' := abh_centeredVertical_budget b3.ovf (by rw [b3.l4Mask]; exact hlm) (by rw [b3.cellMask]; exact hcm)
      (by have := b3.l4; rw [b3.l4Mask]; omega) (by have := b3.cell; rw [b3.cellMask]; omega) a3.cellNw[id.toNat]! a3.cellSw[id.toNat]!
    rw [e4] at b4'; dsimp only at b4'; have b4 := abh_bounds_trans b3 b4'
    rcases e5 : a4.centeredSubSubnode id with ⟨n11, a5⟩
    have b5' := abh_centeredSubSubnode_budget b4.ovf (by rw [b4.l4Mask]; exact hlm) (by rw [b4.cellMask]; exact hcm)
      (by have := b4.l4; rw [b4.l4Mask]; omega) (by have := b4.cell; rw [b4.cellMask]; omega) id
    rw [e5] at b5'; dsimp only at b5'; have b5 := abh_bounds_trans b4 b5'
    rcases e6 : a5.centeredVertical a5.cellNe[id.toNat]! a5.cellSe[id.toNat]! with ⟨n12, a6⟩
    have b6' := abh_centeredVertical_budget b5.ovf (by rw [b5.l4Mask]; exact hlm) (by rw [b5.cellMask]; exact hcm)
      (by have := b5.l4; rw [b5.l4Mask]; omega) (by have := b5.cell; rw [b5.cellMask]; omega) a5.cellNe[id.toNat]! a5.cellSe[id.toNat]!
    rw [e6] at b6'; dsimp only at b6'; have b6 := abh_bounds_trans b5 b6'
    rcases e7 : a6.centeredSubnode a6.cellSw[id.toNat]! with ⟨n20, a7⟩
    have b7' := abh_centeredSubnode_budget b6.ovf (by rw [b6.l4Mask]; exact hlm) (by rw [b6.cellMask]; exact hcm)
      (by have := b6.l4; rw [b6.l4Mask]; omega) (by have := b6.cell; rw [b6.cellMask]; omega) a6.cellSw[id.toNat]!
    rw [e7] at b7'; dsimp only at b7'; have b7 := abh_bounds_trans b6 b7'
    rcases e8 : a7.centeredHorizontal a7.cellSw[id.toNat]! a7.cellSe[id.toNat]! with ⟨n21, a8⟩
    have b8' := abh_centeredHorizontal_budget b7.ovf (by rw [b7.l4Mask]; exact hlm) (by rw [b7.cellMask]; exact hcm)
      (by have := b7.l4; rw [b7.l4Mask]; omega) (by have := b7.cell; rw [b7.cellMask]; omega) a7.cellSw[id.toNat]! a7.cellSe[id.toNat]!
    rw [e8] at b8'; dsimp only at b8'; have b8 := abh_bounds_trans b7 b8'
    rcases e9 : a8.centeredSubnode a8.cellSe[id.toNat]! with ⟨n22, a9⟩
    have b9' := abh_centeredSubnode_budget b8.ovf (by rw [b8.l4Mask]; exact hlm) (by rw [b8.cellMask]; exact hcm)
      (by have := b8.l4; rw [b8.l4Mask]; omega) (by have := b8.cell; rw [b8.cellMask]; omega) a8.cellSe[id.toNat]!
    rw [e9] at b9'; dsimp only at b9'; have b9 := abh_bounds_trans b8 b9'
    let sub := a9.cellLevel[id.toNat]! - 1
    rcases f1 : a9.internCellNode sub n00 n01 n10 n11 with ⟨q1, c1⟩
    have b10' := abh_internCellNode_budget b9.ovf (by rw [b9.cellMask]; exact hcm)
      (by have := b9.cell; rw [b9.cellMask]; omega) sub n00 n01 n10 n11
    rw [f1] at b10'; dsimp only at b10'; have b10 := abh_bounds_trans b9 b10'
    rcases f2 : c1.internCellNode sub n01 n02 n11 n12 with ⟨q2, c2⟩
    have b11' := abh_internCellNode_budget b10.ovf (by rw [b10.cellMask]; exact hcm)
      (by have := b10.cell; rw [b10.cellMask]; omega) sub n01 n02 n11 n12
    rw [f2] at b11'; dsimp only at b11'; have b11 := abh_bounds_trans b10 b11'
    rcases f3 : c2.internCellNode sub n10 n11 n20 n21 with ⟨q3, c3⟩
    have b12' := abh_internCellNode_budget b11.ovf (by rw [b11.cellMask]; exact hcm)
      (by have := b11.cell; rw [b11.cellMask]; omega) sub n10 n11 n20 n21
    rw [f3] at b12'; dsimp only at b12'; have b12 := abh_bounds_trans b11 b12'
    rcases f4 : c3.internCellNode sub n11 n12 n21 n22 with ⟨q4, c4⟩
    have b13' := abh_internCellNode_budget b12.ovf (by rw [b12.cellMask]; exact hcm)
      (by have := b12.cell; rw [b12.cellMask]; omega) sub n11 n12 n21 n22
    rw [f4] at b13'; dsimp only at b13'; have b13 := abh_bounds_trans b12 b13'
    have hov13 := b13.ovf
    simp only [hov13, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have s1 := abh_bounds_trans b13 (abh_bounds_setRemapL4 b13.ovf (base + 1) q1)
    have s2 := abh_bounds_trans s1 (abh_bounds_setRemapL4 s1.ovf (base + 2) q2)
    have s3 := abh_bounds_trans s2 (abh_bounds_setRemapL4 s2.ovf (base + 3) q3)
    have s4 := abh_bounds_trans s3 (abh_bounds_setRemapL4 s3.ovf (base + 4) q4)
    exact abh_bounds_mono s4 (by omega) (by omega)

private theorem abh_combineQuadrants_budget {a : Algorithm.FlatHashLifeArena}
    (hov : a.overflow = 0) (hcm : a.cellMask.toNat + 1 < 2 ^ 32)
    (hc : a.cellCount.toNat + 1 ≤ a.cellMask.toNat + 1)
    (id : UInt32) (lvl : UInt8) (r1 r2 r3 r4 : UInt32) :
    AbhArenaBounds a (a.combineQuadrants id lvl r1 r2 r3 r4).2 0 1 := by
  unfold Algorithm.FlatHashLifeArena.combineQuadrants
  dsimp only
  rcases e1 : a.internCellNode (lvl - 1) r1 r2 r3 r4 with ⟨resId, a1⟩
  have b1 := abh_internCellNode_budget hov hcm hc (lvl - 1) r1 r2 r3 r4
  rw [e1] at b1; dsimp only at b1
  split
  · exact abh_bounds_mono (abh_bounds_trans b1 (abh_bounds_setCellStepRes b1.ovf id resId)) (by omega) (by omega)
  · exact b1

/-- Worst-case Level-4 allocations for `stepCellSerial` on a height-`(h+1)` node (level `h+5`). -/
def abhL4Need : Nat → Nat
  | 0 => 5
  | h + 1 => 9 + 4 * abhL4Need h

/-- Worst-case CellNode allocations for `stepCellSerial` on a height-`(h+1)` node (level `h+5`). -/
def abhCellNeed : Nat → Nat
  | 0 => 0
  | h + 1 => 14 + 4 * abhCellNeed h

/-- Worst-case loop iterations for `stepCellSerialLoop` to pop a height-`(h+1)` frame. -/
def abhFuelNeed : Nat → Nat
  | 0 => 1
  | h + 1 => 5 + 4 * abhFuelNeed h

private def abhUncompCount (a : Algorithm.FlatHashLifeArena) (q1 q2 q3 q4 : UInt32) : Nat :=
  (if Algorithm.getCellStepRes a q1 == Algorithm.UNCOMPUTED then 1 else 0) +
  (if Algorithm.getCellStepRes a q2 == Algorithm.UNCOMPUTED then 1 else 0) +
  (if Algorithm.getCellStepRes a q3 == Algorithm.UNCOMPUTED then 1 else 0) +
  (if Algorithm.getCellStepRes a q4 == Algorithm.UNCOMPUTED then 1 else 0)

private theorem abh_getCellStepRes_ne_of_memo {a b : Algorithm.FlatHashLifeArena} {lo : Nat}
    (g : Algorithm.GrowsAbove a b lo) {q : UInt32} (hq : q < a.cellCount)
    (hmem : Algorithm.getCellStepRes a q ≠ Algorithm.UNCOMPUTED) :
    Algorithm.getCellStepRes b q ≠ Algorithm.UNCOMPUTED := by
  unfold Algorithm.getCellStepRes at hmem ⊢
  simp only [hq, ↓reduceIte] at hmem
  have hqb : q < b.cellCount := g.ext.cell_lt hq
  simp only [hqb, ↓reduceIte]
  exact g.memo q.toNat (UInt32.lt_iff_toNat_lt.mp hq) hmem

private theorem abh_internLevel4_cellStepRes_old (a : Algorithm.FlatHashLifeArena) (nw ne sw se : UInt64) :
    (a.internLevel4 nw ne sw se).2.cellStepRes = a.cellStepRes ∧
    (a.internLevel4 nw ne sw se).2.cellCount = a.cellCount := by
  unfold Algorithm.FlatHashLifeArena.internLevel4
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · dsimp only; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩

private theorem abh_internCellNode_cellStepRes_old (a : Algorithm.FlatHashLifeArena)
    (lvl : UInt8) (nw ne sw se : UInt32) (i : Nat) (hi : i < a.cellCount.toNat) :
    (a.internCellNode lvl nw ne sw se).2.cellStepRes[i]! = a.cellStepRes[i]! ∧
    a.cellCount.toNat ≤ (a.internCellNode lvl nw ne sw se).2.cellCount.toNat := by
  unfold Algorithm.FlatHashLifeArena.internCellNode
  split
  · exact ⟨rfl, Nat.le_refl _⟩
  · dsimp only; split
    · exact ⟨rfl, Nat.le_refl _⟩
    · split
      · exact ⟨rfl, Nat.le_refl _⟩
      · split
        · exact ⟨rfl, Nat.le_refl _⟩
        · rename_i hlt
          have hlt' : a.cellCount.toNat < (a.cellMask + 1).toNat := by
            have := mt UInt32.le_iff_toNat_le.mpr hlt; omega
          have hinc : (a.cellCount + 1).toNat = a.cellCount.toNat + 1 := by
            rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by
              have hsz : (a.cellMask + 1).toNat < 4294967296 := (a.cellMask + 1).toNat_lt_size
              change a.cellCount.toNat + 1 < 4294967296; omega)]
          exact ⟨Algorithm.getElem!_set!_ne _ _ _ _ (by omega), by dsimp only; rw [hinc]; omega⟩

private theorem abh_centered_cellStepRes_old (a : Algorithm.FlatHashLifeArena) (i : Nat) (hi : i < a.cellCount.toNat) :
    (∀ id, (a.centeredSubnode id).2.cellStepRes[i]! = a.cellStepRes[i]! ∧ a.cellCount.toNat ≤ (a.centeredSubnode id).2.cellCount.toNat) ∧
    (∀ w e, (a.centeredHorizontal w e).2.cellStepRes[i]! = a.cellStepRes[i]! ∧ a.cellCount.toNat ≤ (a.centeredHorizontal w e).2.cellCount.toNat) ∧
    (∀ n s, (a.centeredVertical n s).2.cellStepRes[i]! = a.cellStepRes[i]! ∧ a.cellCount.toNat ≤ (a.centeredVertical n s).2.cellCount.toNat) ∧
    (∀ id, (a.centeredSubSubnode id).2.cellStepRes[i]! = a.cellStepRes[i]! ∧ a.cellCount.toNat ≤ (a.centeredSubSubnode id).2.cellCount.toNat) := by
  have hl4 : ∀ nw ne sw se, (a.internLevel4 nw ne sw se).2.cellStepRes[i]! = a.cellStepRes[i]! ∧
      a.cellCount.toNat ≤ (a.internLevel4 nw ne sw se).2.cellCount.toNat := fun nw ne sw se => by
    have h := abh_internLevel4_cellStepRes_old a nw ne sw se
    exact ⟨by rw [h.1], by rw [h.2]; exact Nat.le_refl _⟩
  refine ⟨fun id => ?_, fun w e => ?_, fun n s => ?_, fun id => ?_⟩
  · unfold Algorithm.FlatHashLifeArena.centeredSubnode
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · dsimp only; split
      · exact hl4 _ _ _ _
      · exact abh_internCellNode_cellStepRes_old a _ _ _ _ _ i hi
  · unfold Algorithm.FlatHashLifeArena.centeredHorizontal
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · dsimp only; split
      · exact hl4 _ _ _ _
      · exact abh_internCellNode_cellStepRes_old a _ _ _ _ _ i hi
  · unfold Algorithm.FlatHashLifeArena.centeredVertical
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · dsimp only; split
      · exact hl4 _ _ _ _
      · exact abh_internCellNode_cellStepRes_old a _ _ _ _ _ i hi
  · unfold Algorithm.FlatHashLifeArena.centeredSubSubnode
    split
    · exact ⟨rfl, Nat.le_refl _⟩
    · dsimp only; split
      · exact hl4 _ _ _ _
      · exact abh_internCellNode_cellStepRes_old a _ _ _ _ _ i hi

private theorem abh_expandFrame_cellStepRes_old (a : Algorithm.FlatHashLifeArena) (id base : UInt32)
    (i : Nat) (hi : i < a.cellCount.toNat) :
    (a.expandFrame id base).cellStepRes[i]! = a.cellStepRes[i]! := by
  unfold Algorithm.FlatHashLifeArena.expandFrame
  split
  · rfl
  · dsimp only
    rcases e1 : a.centeredSubnode a.cellNw[id.toNat]! with ⟨n00, a1⟩
    have h1 := (abh_centered_cellStepRes_old a i hi).1 a.cellNw[id.toNat]!; rw [e1] at h1; dsimp only at h1
    rcases e2 : a1.centeredHorizontal a1.cellNw[id.toNat]! a1.cellNe[id.toNat]! with ⟨n01, a2⟩
    have h2 := (abh_centered_cellStepRes_old a1 i (Nat.lt_of_lt_of_le hi h1.2)).2.1 a1.cellNw[id.toNat]! a1.cellNe[id.toNat]!
    rw [e2] at h2; dsimp only at h2
    rcases e3 : a2.centeredSubnode a2.cellNe[id.toNat]! with ⟨n02, a3⟩
    have h3 := (abh_centered_cellStepRes_old a2 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 h2.2))).1 a2.cellNe[id.toNat]!
    rw [e3] at h3; dsimp only at h3
    rcases e4 : a3.centeredVertical a3.cellNw[id.toNat]! a3.cellSw[id.toNat]! with ⟨n10, a4⟩
    have h4 := (abh_centered_cellStepRes_old a3 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 h3.2)))).2.2.1 a3.cellNw[id.toNat]! a3.cellSw[id.toNat]!
    rw [e4] at h4; dsimp only at h4
    rcases e5 : a4.centeredSubSubnode id with ⟨n11, a5⟩
    have h5 := (abh_centered_cellStepRes_old a4 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 h4.2))))).2.2.2 id
    rw [e5] at h5; dsimp only at h5
    rcases e6 : a5.centeredVertical a5.cellNe[id.toNat]! a5.cellSe[id.toNat]! with ⟨n12, a6⟩
    have h6 := (abh_centered_cellStepRes_old a5 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 h5.2)))))).2.2.1 a5.cellNe[id.toNat]! a5.cellSe[id.toNat]!
    rw [e6] at h6; dsimp only at h6
    rcases e7 : a6.centeredSubnode a6.cellSw[id.toNat]! with ⟨n20, a7⟩
    have h7 := (abh_centered_cellStepRes_old a6 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 h6.2))))))).1 a6.cellSw[id.toNat]!
    rw [e7] at h7; dsimp only at h7
    rcases e8 : a7.centeredHorizontal a7.cellSw[id.toNat]! a7.cellSe[id.toNat]! with ⟨n21, a8⟩
    have h8 := (abh_centered_cellStepRes_old a7 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 h7.2)))))))).2.1 a7.cellSw[id.toNat]! a7.cellSe[id.toNat]!
    rw [e8] at h8; dsimp only at h8
    rcases e9 : a8.centeredSubnode a8.cellSe[id.toNat]! with ⟨n22, a9⟩
    have h9 := (abh_centered_cellStepRes_old a8 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 (Nat.le_trans h7.2 h8.2))))))))).1 a8.cellSe[id.toNat]!
    rw [e9] at h9; dsimp only at h9
    let sub := a9.cellLevel[id.toNat]! - 1
    rcases f1 : a9.internCellNode sub n00 n01 n10 n11 with ⟨q1, c1⟩
    have h10 := abh_internCellNode_cellStepRes_old a9 sub n00 n01 n10 n11 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 (Nat.le_trans h7.2 (Nat.le_trans h8.2 h9.2)))))))))
    rw [f1] at h10; dsimp only at h10
    rcases f2 : c1.internCellNode sub n01 n02 n11 n12 with ⟨q2, c2⟩
    have h11 := abh_internCellNode_cellStepRes_old c1 sub n01 n02 n11 n12 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 (Nat.le_trans h7.2 (Nat.le_trans h8.2 (Nat.le_trans h9.2 h10.2))))))))))
    rw [f2] at h11; dsimp only at h11
    rcases f3 : c2.internCellNode sub n10 n11 n20 n21 with ⟨q3, c3⟩
    have h12 := abh_internCellNode_cellStepRes_old c2 sub n10 n11 n20 n21 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 (Nat.le_trans h7.2 (Nat.le_trans h8.2 (Nat.le_trans h9.2 (Nat.le_trans h10.2 h11.2)))))))))))
    rw [f3] at h12; dsimp only at h12
    rcases f4 : c3.internCellNode sub n11 n12 n21 n22 with ⟨q4, c4⟩
    have h13 := abh_internCellNode_cellStepRes_old c3 sub n11 n12 n21 n22 i (Nat.lt_of_lt_of_le hi (Nat.le_trans h1.2 (Nat.le_trans h2.2 (Nat.le_trans h3.2 (Nat.le_trans h4.2 (Nat.le_trans h5.2 (Nat.le_trans h6.2 (Nat.le_trans h7.2 (Nat.le_trans h8.2 (Nat.le_trans h9.2 (Nat.le_trans h10.2 (Nat.le_trans h11.2 h12.2))))))))))))
    rw [f4] at h13; dsimp only at h13
    have hall : c4.cellStepRes[i]! = a.cellStepRes[i]! :=
      h13.1.trans (h12.1.trans (h11.1.trans (h10.1.trans (h9.1.trans (h8.1.trans (h7.1.trans
        (h6.1.trans (h5.1.trans (h4.1.trans (h3.1.trans (h2.1.trans h1.1)))))))))))
    split
    · exact hall
    · simp only [Algorithm.FlatHashLifeArena.setRemapL4]; exact hall

private theorem abh_stepCellSerialLoop_pop_budget : ∀ (h : Nat)
    (a : Algorithm.FlatHashLifeArena) (sp stackLimit fuel id : UInt32) (m : Algorithm.MacroCell),
    Algorithm.ArenaWF a → a.overflow = 0 →
    a.l4Mask.toNat + 1 < 2 ^ 32 → a.cellMask.toNat + 1 < 2 ^ 32 →
    1 ≤ sp.toNat → sp.toNat + h ≤ stackLimit.toNat →
    5 * stackLimit.toNat ≤ a.remapL4.size → 5 * stackLimit.toNat < 2 ^ 32 →
    abhFuelNeed h ≤ fuel.toNat →
    a.l4Count.toNat + abhL4Need h ≤ a.l4Mask.toNat + 1 →
    a.cellCount.toNat + abhCellNeed h ≤ a.cellMask.toNat + 1 →
    Algorithm.NodeIs a (h + 1) id m →
    a.remapL4[5 * (sp.toNat - 1)]! = id →
    a.remapL4[5 * (sp.toNat - 1) + 1]! = Algorithm.UNCOMPUTED →
    ∃ (a' : Algorithm.FlatHashLifeArena) (fuel' : UInt32),
      a.stepCellSerialLoop sp stackLimit fuel = a'.stepCellSerialLoop (sp - 1) stackLimit fuel' ∧
      Algorithm.GrowsAbove a a' (5 * (sp.toNat - 1)) ∧
      AbhArenaBounds a a' (abhL4Need h) (abhCellNeed h) ∧
      a'.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED ∧
      fuel.toNat ≤ fuel'.toNat + abhFuelNeed h := by
  intro h
  induction h with
  | zero =>
    intro a sp stackLimit fuel id m hwf hov hlm hcm hsp1 hspLim hremSz hrem32 hfuel hl hc hni hslot0 _
    have hfuelPos : 1 ≤ fuel.toNat := by unfold abhFuelNeed at hfuel; omega
    have hfuelNe : fuel ≠ 0 := by intro h0; rw [h0] at hfuelPos; simp at hfuelPos
    have hspNe : (sp == 0 || a.overflow != 0) = false := by
      rw [hov]; simp only [bne_self_eq_false, Bool.or_false, beq_eq_false_iff_ne]
      intro h0; rw [h0] at hsp1; simp at hsp1
    have hbase := Algorithm.frame_pred_toNat hsp1 (by omega)
    have hnotge := Algorithm.node_not_ge hni
    have hfsub : (fuel - 1).toNat = fuel.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega)), UInt32.toNat_one]
    rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
    simp only [hfuelNe, ↓reduceDIte, hspNe, Bool.false_eq_true, ↓reduceIte, hbase, hslot0, hnotge]
    by_cases hmem : a.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED
    · have hmemB : (a.cellStepRes[id.toNat]! != Algorithm.UNCOMPUTED) = true := by simpa using hmem
      simp only [hmemB, ↓reduceIte]
      exact ⟨a, fuel - 1, rfl, Algorithm.GrowsAbove.refl hwf _,
        abh_bounds_mono (abh_bounds_refl hov) (by unfold abhL4Need; omega) (by unfold abhCellNeed; omega),
        hmem, by unfold abhFuelNeed; omega⟩
    · have hmemB : (a.cellStepRes[id.toNat]! != Algorithm.UNCOMPUTED) = false := by simpa using hmem
      have hlv5 : a.cellLevel[id.toNat]! = 5 := UInt8.toNat_inj.mp (by simpa [Algorithm.cellLevelOf] using hni.level)
      have hle5 : (a.cellLevel[id.toNat]! ≤ 5) := by rw [hlv5]; decide
      simp only [hmemB, Bool.false_eq_true, ↓reduceIte, hle5]
      rcases e1 : a.stepLevel5 id with ⟨r, a1⟩
      have hs := Algorithm.stepLevel5_spec hwf hni
      have hb := abh_stepLevel5_budget hov hlm (by unfold abhL4Need at hl; exact hl) hlv5
      rw [e1] at hs hb
      exact ⟨a1, fuel - 1, rfl, hs.1.above _, hb, hs.2.2 hb.ovf, by unfold abhFuelNeed; omega⟩
  | succ h ih =>
    intro a sp stackLimit fuel id m hwf hov hlm hcm hsp1 hspLim hremSz hrem32 hfuel hl hc hni hslot0 hslot1
    have hfuelPos : 1 ≤ fuel.toNat := by unfold abhFuelNeed at hfuel; omega
    have hfuelNe : fuel ≠ 0 := by intro h0; rw [h0] at hfuelPos; simp at hfuelPos
    have hspNe : (sp == 0 || a.overflow != 0) = false := by
      rw [hov]; simp only [bne_self_eq_false, Bool.or_false, beq_eq_false_iff_ne]
      intro h0; rw [h0] at hsp1; simp at hsp1
    have hbase := Algorithm.frame_pred_toNat hsp1 (by omega)
    have hnotge := Algorithm.node_not_ge hni
    have hfsub : (fuel - 1).toNat = fuel.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fuel.toNat; omega)), UInt32.toNat_one]
    by_cases hmem : a.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED
    · rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
      simp only [hfuelNe, ↓reduceDIte, hspNe, Bool.false_eq_true, ↓reduceIte, hbase, hslot0, hnotge]
      have hmemB : (a.cellStepRes[id.toNat]! != Algorithm.UNCOMPUTED) = true := by simpa using hmem
      simp only [hmemB, ↓reduceIte]
      exact ⟨a, fuel - 1, rfl, Algorithm.GrowsAbove.refl hwf _,
        abh_bounds_mono (abh_bounds_refl hov) (by unfold abhL4Need; omega) (by unfold abhCellNeed; omega),
        hmem, by unfold abhFuelNeed; omega⟩
    · -- First step expands the frame, then we finish the ≤ 4 uncomputed quadrants inductively!
      have hlvGt : ¬ (a.cellLevel[id.toNat]! ≤ 5) := by
        intro hle; have := UInt8.le_iff_toNat_le.mp hle
        have hlv := hni.level; unfold Algorithm.cellLevelOf at hlv; change a.cellLevel[id.toNat]!.toNat ≤ 5 at this; omega
      have hb1 : (((sp - 1) * Algorithm.stepFrameWidth) + 1).toNat = 5 * (sp.toNat - 1) + 1 := by
        rw [UInt32.toNat_add, hbase]; change (5 * (sp.toNat - 1) + 1) % 4294967296 = _; omega
      have hb2 : (((sp - 1) * Algorithm.stepFrameWidth) + 2).toNat = 5 * (sp.toNat - 1) + 2 := by
        rw [UInt32.toNat_add, hbase]; change (5 * (sp.toNat - 1) + 2) % 4294967296 = _; omega
      have hb3 : (((sp - 1) * Algorithm.stepFrameWidth) + 3).toNat = 5 * (sp.toNat - 1) + 3 := by
        rw [UInt32.toNat_add, hbase]; change (5 * (sp.toNat - 1) + 3) % 4294967296 = _; omega
      have hb4 : (((sp - 1) * Algorithm.stepFrameWidth) + 4).toNat = 5 * (sp.toNat - 1) + 4 := by
        rw [UInt32.toNat_add, hbase]; change (5 * (sp.toNat - 1) + 4) % 4294967296 = _; omega
      have hl1 : abhL4Need (h + 1) = 9 + 4 * abhL4Need h := rfl
      have hc1 : abhCellNeed (h + 1) = 14 + 4 * abhCellNeed h := rfl
      have hf1 : abhFuelNeed (h + 1) = 5 + 4 * abhFuelNeed h := rfl
      have hexpSpec := Algorithm.expandFrame_spec hwf hni
        (base := (sp - 1) * Algorithm.stepFrameWidth) (by rw [hbase]; omega) (by rw [hbase]; omega)
      have hexpBud := abh_expandFrame_budget hov hlm hcm
        (by omega) (by omega) id ((sp - 1) * Algorithm.stepFrameWidth)
      let a0 := a.expandFrame id ((sp - 1) * Algorithm.stepFrameWidth)
      have hexpEq : a.expandFrameIfNeeded id ((sp - 1) * Algorithm.stepFrameWidth) = a0 := by
        unfold Algorithm.FlatHashLifeArena.expandFrameIfNeeded
        rw [hb1, hslot1]; simp only [beq_self_eq_true, ↓reduceIte]; rfl
      have hg0 : Algorithm.GrowsAbove a a0 (5 * (sp.toNat - 1) + 1) := by
        have := hexpSpec.1; rw [hbase] at this; exact this
      obtain ⟨qn1, qn2, qn3, qn4⟩ := hexpSpec.2 hexpBud.ovf
      rw [hbase] at qn1 qn2 qn3 qn4
      have hslot0_a0 : a0.remapL4[5 * (sp.toNat - 1)]! = id := by
        rw [hg0.below _ (by omega), hslot0]
      -- Inner induction on k = number of remaining uncomputed quadrants (0 ≤ k ≤ 4)
      have hfinish : ∀ (k : Nat) (b : Algorithm.FlatHashLifeArena) (fcur : UInt32),
          Algorithm.GrowsAbove a0 b (5 * sp.toNat) →
          b.overflow = 0 →
          b.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED →
          b.l4Mask = a.l4Mask → b.cellMask = a.cellMask →
          b.remapL4.size = a.remapL4.size →
          abhUncompCount b a0.remapL4[5 * (sp.toNat - 1) + 1]! a0.remapL4[5 * (sp.toNat - 1) + 2]!
            a0.remapL4[5 * (sp.toNat - 1) + 3]! a0.remapL4[5 * (sp.toNat - 1) + 4]! ≤ k →
          1 + k * (1 + abhFuelNeed h) ≤ fcur.toNat →
          b.l4Count.toNat + k * abhL4Need h ≤ b.l4Mask.toNat + 1 →
          b.cellCount.toNat + (1 + k * abhCellNeed h) ≤ b.cellMask.toNat + 1 →
          ∃ (b' : Algorithm.FlatHashLifeArena) (f' : UInt32),
            b.stepCellSerialLoop sp stackLimit fcur = b'.stepCellSerialLoop (sp - 1) stackLimit f' ∧
            Algorithm.GrowsAbove b b' (5 * (sp.toNat - 1)) ∧
            AbhArenaBounds b b' (k * abhL4Need h) (1 + k * abhCellNeed h) ∧
            b'.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED ∧
            fcur.toNat ≤ f'.toNat + (1 + k * (1 + abhFuelNeed h)) := by
        intro k
        induction k with
        | zero =>
          intro b fcur hgb hbov hbunc hblm hbcm hbrem hcnt hfc hbl hbc
          have hq1 := hgb.below (5 * (sp.toNat - 1) + 1) (by omega)
          have hq2 := hgb.below (5 * (sp.toNat - 1) + 2) (by omega)
          have hq3 := hgb.below (5 * (sp.toNat - 1) + 3) (by omega)
          have hq4 := hgb.below (5 * (sp.toNat - 1) + 4) (by omega)
          have hq0 : b.remapL4[5 * (sp.toNat - 1)]! = id := by rw [hgb.below _ (by omega), hslot0_a0]
          have hq1Ne : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! ≠ Algorithm.UNCOMPUTED := by
            intro heq; unfold abhUncompCount at hcnt; rw [heq] at hcnt; simp at hcnt
          have hq2Ne : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! ≠ Algorithm.UNCOMPUTED := by
            intro heq; unfold abhUncompCount at hcnt; rw [heq] at hcnt; simp at hcnt
          have hq3Ne : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! ≠ Algorithm.UNCOMPUTED := by
            intro heq; unfold abhUncompCount at hcnt; rw [heq] at hcnt; simp at hcnt
          have hq4Ne : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! ≠ Algorithm.UNCOMPUTED := by
            intro heq; unfold abhUncompCount at hcnt; rw [heq] at hcnt; simp at hcnt
          have hniB := Algorithm.NodeIs.extend hwf (hg0.ext.trans hgb.ext) hni
          have hnotgeB := Algorithm.node_not_ge hniB
          have hlvB : b.cellLevel[id.toNat]! = a.cellLevel[id.toNat]! :=
            ((hg0.ext.trans hgb.ext).cell _ (UInt32.lt_iff_toNat_lt.mp hni.lt_cell)).2.2.2.2
          have hlvGtB : ¬ (b.cellLevel[id.toNat]! ≤ 5) := by rw [hlvB]; exact hlvGt
          have hq1NeU : a0.remapL4[5 * (sp.toNat - 1) + 1]! ≠ Algorithm.UNCOMPUTED := qn1.ne_uncomputed
          have hexpB : b.expandFrameIfNeeded id ((sp - 1) * Algorithm.stepFrameWidth) = b := by
            unfold Algorithm.FlatHashLifeArena.expandFrameIfNeeded
            rw [hb1, hq1]; simp only [beq_eq_false_iff_ne.mpr hq1NeU, Bool.false_eq_true, ↓reduceIte]
          have hfcNe : fcur ≠ 0 := by intro h0; rw [h0] at hfc; simp at hfc
          have hsp0 : (sp == 0) = false := by
            simp only [beq_eq_false_iff_ne]; intro h0; rw [h0] at hsp1; simp at hsp1
          have hfcsub : (fcur - 1).toNat = fcur.toNat - 1 := by
            rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fcur.toNat; omega)), UInt32.toNat_one]
          rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
          simp only [hfcNe, ↓reduceDIte, hsp0, hbov, bne_self_eq_false,
            Bool.false_eq_true, ↓reduceIte, hbase, hq0, hnotgeB,
            hbunc, hlvGtB, hexpB, hb1, hb2, hb3, hb4, hq1, hq2, hq3, hq4,
            beq_eq_false_iff_ne.mpr hq1Ne, beq_eq_false_iff_ne.mpr hq2Ne,
            beq_eq_false_iff_ne.mpr hq3Ne, beq_eq_false_iff_ne.mpr hq4Ne, Bool.or_self]
          have n1b := Algorithm.NodeIs.extend hg0.wf hgb.ext qn1
          have n2b := Algorithm.NodeIs.extend hg0.wf hgb.ext qn2
          have n3b := Algorithm.NodeIs.extend hg0.wf hgb.ext qn3
          have n4b := Algorithm.NodeIs.extend hg0.wf hgb.ext qn4
          have m1 := Algorithm.getCellStepRes_memo hgb.wf n1b hq1Ne
          have m2 := Algorithm.getCellStepRes_memo hgb.wf n2b hq2Ne
          have m3 := Algorithm.getCellStepRes_memo hgb.wf n3b hq3Ne
          have m4 := Algorithm.getCellStepRes_memo hgb.wf n4b hq4Ne
          have hcomb := Algorithm.combineQuadrants_spec hgb.wf hniB n1b n2b n3b n4b m1 m2 m3 m4
          have hcombB := abh_combineQuadrants_budget hbov (by rw [hbcm]; exact hcm) (by omega) id
            b.cellLevel[id.toNat]!
            (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]!)
            (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]!)
            (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]!)
            (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]!)
          rcases ec : b.combineQuadrants id b.cellLevel[id.toNat]!
              (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]!)
              (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]!)
              (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]!)
              (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]!) with ⟨resC, bC⟩
          rw [ec] at hcomb hcombB; dsimp only at hcomb hcombB
          exact ⟨bC, fcur - 1, rfl, hcomb.1.above _,
            abh_bounds_mono hcombB (by omega) (by omega),
            hcomb.2 hcombB.ovf, by omega⟩
        | succ k ihk =>
          intro b fcur hgb hbov hbunc hblm hbcm hbrem hcnt hfc hbl hbc
          by_cases hcnt0 : abhUncompCount b a0.remapL4[5 * (sp.toNat - 1) + 1]! a0.remapL4[5 * (sp.toNat - 1) + 2]!
              a0.remapL4[5 * (sp.toNat - 1) + 3]! a0.remapL4[5 * (sp.toNat - 1) + 4]! ≤ k
          · obtain ⟨b', f', hloop, hgb', hbd', hmem', hf'⟩ :=
              ihk b fcur hgb hbov hbunc hblm hbcm hbrem hcnt0
                (by simp only [Nat.succ_mul] at hfc; omega)
                (by simp only [Nat.succ_mul] at hbl; omega)
                (by simp only [Nat.succ_mul] at hbc; omega)
            exact ⟨b', f', hloop, hgb',
              abh_bounds_mono hbd' (by simp only [Nat.succ_mul]; omega) (by simp only [Nat.succ_mul]; omega),
              hmem', by simp only [Nat.succ_mul]; omega⟩
          · -- At least 1 quadrant is uncomputed → push it at `sp`, pop via `ih`, then finish `≤ k` via `ihk`!
            have hq1 := hgb.below (5 * (sp.toNat - 1) + 1) (by omega)
            have hq2 := hgb.below (5 * (sp.toNat - 1) + 2) (by omega)
            have hq3 := hgb.below (5 * (sp.toNat - 1) + 3) (by omega)
            have hq4 := hgb.below (5 * (sp.toNat - 1) + 4) (by omega)
            have hq0 : b.remapL4[5 * (sp.toNat - 1)]! = id := by rw [hgb.below _ (by omega), hslot0_a0]
            have hniB := Algorithm.NodeIs.extend hwf (hg0.ext.trans hgb.ext) hni
            have hnotgeB := Algorithm.node_not_ge hniB
            have hlvB : b.cellLevel[id.toNat]! = a.cellLevel[id.toNat]! :=
              ((hg0.ext.trans hgb.ext).cell _ (UInt32.lt_iff_toNat_lt.mp hni.lt_cell)).2.2.2.2
            have hlvGtB : ¬ (b.cellLevel[id.toNat]! ≤ 5) := by rw [hlvB]; exact hlvGt
            have hq1NeU : a0.remapL4[5 * (sp.toNat - 1) + 1]! ≠ Algorithm.UNCOMPUTED := qn1.ne_uncomputed
            have hexpB : b.expandFrameIfNeeded id ((sp - 1) * Algorithm.stepFrameWidth) = b := by
              unfold Algorithm.FlatHashLifeArena.expandFrameIfNeeded
              rw [hb1, hq1]; simp only [beq_eq_false_iff_ne.mpr hq1NeU, Bool.false_eq_true, ↓reduceIte]
            have hfcNe : fcur ≠ 0 := by intro h0; rw [h0] at hfc; simp at hfc
            have hsp0 : (sp == 0) = false := by
              simp only [beq_eq_false_iff_ne]; intro h0; rw [h0] at hsp1; simp at hsp1
            have hnotSpLim : ¬ (sp ≥ stackLimit) := by
              intro hge; have := UInt32.le_iff_toNat_le.mp hge; omega
            have hsomeUnc :
                (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED ||
                 Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED ||
                 Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED ||
                 Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! == Algorithm.UNCOMPUTED) = true := by
              by_cases hc1 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED
              · simp [hc1]
              · by_cases hc2 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED
                · simp [hc2]
                · by_cases hc3 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED
                  · simp [hc3]
                  · by_cases hc4 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! == Algorithm.UNCOMPUTED
                    · simp [hc4]
                    · exfalso; unfold abhUncompCount at hcnt0
                      simp only [hc1, hc2, hc3, hc4, Bool.false_eq_true, ↓reduceIte] at hcnt0; omega
            let child :=
              if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED then
                a0.remapL4[5 * (sp.toNat - 1) + 1]!
              else if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED then
                a0.remapL4[5 * (sp.toNat - 1) + 2]!
              else if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED then
                a0.remapL4[5 * (sp.toNat - 1) + 3]!
              else a0.remapL4[5 * (sp.toNat - 1) + 4]!
            have htop := Algorithm.frame_toNat (sp := sp) (by omega)
            have htop1 : (sp * Algorithm.stepFrameWidth + 1).toNat = 5 * sp.toNat + 1 := by
              rw [UInt32.toNat_add, htop, UInt32.toNat_one, Nat.mod_eq_of_lt (by change 5 * sp.toNat + 1 < 4294967296; omega)]
            let bPush := (b.setRemapL4 (sp * Algorithm.stepFrameWidth) child).setRemapL4
              (sp * Algorithm.stepFrameWidth + 1) Algorithm.UNCOMPUTED
            have hgPush : Algorithm.GrowsAbove b bPush (5 * sp.toNat) :=
              (Algorithm.GrowsAbove.setRemapL4 hgb.wf (lo := 5 * sp.toNat) (i := sp * Algorithm.stepFrameWidth)
                (by omega) child).trans
              (Algorithm.GrowsAbove.setRemapL4 (hgb.wf.setRemapL4 _ _) (lo := 5 * sp.toNat)
                (i := sp * Algorithm.stepFrameWidth + 1) (by omega) Algorithm.UNCOMPUTED)
            have hsp1Add : (sp + 1).toNat = sp.toNat + 1 := by
              rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change sp.toNat + 1 < 4294967296; omega)]
            have hfcsub : (fcur - 1).toNat = fcur.toNat - 1 := by
              rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ fcur.toNat; omega)), UInt32.toNat_one]
            have hchildNi : ∃ mc, Algorithm.NodeIs bPush (h + 1) child mc := by
              dsimp only [child]
              split
              · exact ⟨_, Algorithm.NodeIs.extend hg0.wf (hgb.ext.trans hgPush.ext) qn1⟩
              · split
                · exact ⟨_, Algorithm.NodeIs.extend hg0.wf (hgb.ext.trans hgPush.ext) qn2⟩
                · split
                  · exact ⟨_, Algorithm.NodeIs.extend hg0.wf (hgb.ext.trans hgPush.ext) qn3⟩
                  · exact ⟨_, Algorithm.NodeIs.extend hg0.wf (hgb.ext.trans hgPush.ext) qn4⟩
            obtain ⟨mc, hmc⟩ := hchildNi
            have hpushSlot0 : bPush.remapL4[5 * ((sp + 1).toNat - 1)]! = child := by
              rw [hsp1Add, show sp.toNat + 1 - 1 = sp.toNat by omega]
              dsimp only [bPush, Algorithm.FlatHashLifeArena.setRemapL4]
              rw [Algorithm.getElem!_set!_ne _ _ _ _ (by omega)]
              rw [htop, Algorithm.getElem!_set!_self _ _ _ (by omega)]
            have hpushSlot1 : bPush.remapL4[5 * ((sp + 1).toNat - 1) + 1]! = Algorithm.UNCOMPUTED := by
              rw [hsp1Add, show sp.toNat + 1 - 1 = sp.toNat by omega]
              dsimp only [bPush, Algorithm.FlatHashLifeArena.setRemapL4]
              rw [htop1, Algorithm.getElem!_set!_self _ _ _ (by rw [Algorithm.size_set!]; omega)]
            have hpushBud : AbhArenaBounds b bPush 0 0 :=
              abh_bounds_trans (abh_bounds_setRemapL4 hbov _ _)
                (abh_bounds_setRemapL4 (a := b.setRemapL4 (sp * Algorithm.stepFrameWidth) child) hbov _ _)
            obtain ⟨b1, f1, hloop1, hgb1, hbd1, hchildMem, hf1⟩ :=
              ih bPush (sp + 1) stackLimit (fcur - 1) child mc hgPush.wf hbov
                (by rw [hpushBud.l4Mask, hblm]; exact hlm) (by rw [hpushBud.cellMask, hbcm]; exact hcm)
                (by omega) (by omega) (by rw [hpushBud.remapSz, hbrem]; exact hremSz) hrem32
                (by simp [Nat.succ_mul] at hfc; omega)
                (by have := hpushBud.l4; rw [hpushBud.l4Mask]; simp [Nat.succ_mul] at hbl; omega)
                (by have := hpushBud.cell; rw [hpushBud.cellMask]; simp [Nat.succ_mul] at hbc; omega)
                hmc hpushSlot0 hpushSlot1
            have hspBack : (sp + 1) - 1 = sp := by
              apply UInt32.toNat_inj.mp
              rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hsp1Add]; change 1 ≤ sp.toNat + 1; omega)),
                hsp1Add, UInt32.toNat_one]; omega
            rw [hspBack] at hloop1
            have hgb1' : Algorithm.GrowsAbove b b1 (5 * sp.toNat) := by
              rw [hsp1Add, show sp.toNat + 1 - 1 = sp.toNat by omega] at hgb1
              exact hgPush.trans hgb1
            have hbd1' : AbhArenaBounds b b1 (abhL4Need h) (abhCellNeed h) := by
              have := abh_bounds_trans hpushBud hbd1; exact abh_bounds_mono this (by omega) (by omega)
            have hstepOne : b.stepCellSerialLoop sp stackLimit fcur = b1.stepCellSerialLoop sp stackLimit f1 := by
              rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
              simp only [hfcNe, ↓reduceDIte, hsp0, hbov, bne_self_eq_false, Bool.or_false,
                Bool.false_eq_true, ↓reduceIte, hbase, hq0, hnotgeB,
                hbunc, hlvGtB, hexpB, hb1, hb2, hb3, hb4, hq1, hq2, hq3, hq4,
                hsomeUnc, hnotSpLim]
              change bPush.stepCellSerialLoop (sp + 1) stackLimit (fcur - 1) = _
              exact hloop1
            -- Now `child` is computed in `b1`, so `abhUncompCount` strictly dropped to `≤ k`!
            have hcntDrop : abhUncompCount b1 a0.remapL4[5 * (sp.toNat - 1) + 1]! a0.remapL4[5 * (sp.toNat - 1) + 2]!
                a0.remapL4[5 * (sp.toNat - 1) + 3]! a0.remapL4[5 * (sp.toNat - 1) + 4]! ≤ k := by
              have hmono1 : (if Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED then 1 else 0) ≤
                  (if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED then 1 else 0) := by
                by_cases hc1 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! = Algorithm.UNCOMPUTED
                · simp only [hc1, beq_self_eq_true, ↓reduceIte]; split <;> omega
                · have hne : Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 1]! ≠ Algorithm.UNCOMPUTED :=
                    abh_getCellStepRes_ne_of_memo hgb1' (Algorithm.NodeIs.extend hg0.wf hgb.ext qn1).lt_cell hc1
                  simp only [beq_eq_false_iff_ne.mpr hc1, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.le_refl _
              have hmono2 : (if Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED then 1 else 0) ≤
                  (if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED then 1 else 0) := by
                by_cases hc2 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! = Algorithm.UNCOMPUTED
                · simp only [hc2, beq_self_eq_true, ↓reduceIte]; split <;> omega
                · have hne : Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 2]! ≠ Algorithm.UNCOMPUTED :=
                    abh_getCellStepRes_ne_of_memo hgb1' (Algorithm.NodeIs.extend hg0.wf hgb.ext qn2).lt_cell hc2
                  simp only [beq_eq_false_iff_ne.mpr hc2, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.le_refl _
              have hmono3 : (if Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED then 1 else 0) ≤
                  (if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED then 1 else 0) := by
                by_cases hc3 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! = Algorithm.UNCOMPUTED
                · simp only [hc3, beq_self_eq_true, ↓reduceIte]; split <;> omega
                · have hne : Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 3]! ≠ Algorithm.UNCOMPUTED :=
                    abh_getCellStepRes_ne_of_memo hgb1' (Algorithm.NodeIs.extend hg0.wf hgb.ext qn3).lt_cell hc3
                  simp only [beq_eq_false_iff_ne.mpr hc3, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.le_refl _
              have hmono4 : (if Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 4]! == Algorithm.UNCOMPUTED then 1 else 0) ≤
                  (if Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! == Algorithm.UNCOMPUTED then 1 else 0) := by
                by_cases hc4 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! = Algorithm.UNCOMPUTED
                · simp only [hc4, beq_self_eq_true, ↓reduceIte]; split <;> omega
                · have hne : Algorithm.getCellStepRes b1 a0.remapL4[5 * (sp.toNat - 1) + 4]! ≠ Algorithm.UNCOMPUTED :=
                    abh_getCellStepRes_ne_of_memo hgb1' (Algorithm.NodeIs.extend hg0.wf hgb.ext qn4).lt_cell hc4
                  simp only [beq_eq_false_iff_ne.mpr hc4, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte]
                  exact Nat.le_refl _
              have hchildGet : Algorithm.getCellStepRes b1 child ≠ Algorithm.UNCOMPUTED := by
                unfold Algorithm.getCellStepRes
                have hlt1 : child < b1.cellCount := hgb1.ext.cell_lt hmc.lt_cell
                simp only [hlt1, ↓reduceIte]; exact hchildMem
              unfold abhUncompCount at hcnt ⊢
              by_cases hc1 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 1]! == Algorithm.UNCOMPUTED
              · have hchEq : child = a0.remapL4[5 * (sp.toNat - 1) + 1]! := by dsimp only [child]; simp [hc1]
                rw [hchEq] at hchildGet
                simp only [hc1, ↓reduceIte] at hcnt
                simp only [beq_eq_false_iff_ne.mpr hchildGet, Bool.false_eq_true, ↓reduceIte]
                omega
              · by_cases hc2 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 2]! == Algorithm.UNCOMPUTED
                · have hchEq : child = a0.remapL4[5 * (sp.toNat - 1) + 2]! := by dsimp only [child]; simp [hc1, hc2]
                  rw [hchEq] at hchildGet
                  simp only [hc2, ↓reduceIte] at hcnt
                  simp only [beq_eq_false_iff_ne.mpr hchildGet, Bool.false_eq_true, ↓reduceIte]
                  omega
                · by_cases hc3 : Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 3]! == Algorithm.UNCOMPUTED
                  · have hchEq : child = a0.remapL4[5 * (sp.toNat - 1) + 3]! := by dsimp only [child]; simp [hc1, hc2, hc3]
                    rw [hchEq] at hchildGet
                    simp only [hc3, ↓reduceIte] at hcnt
                    simp only [beq_eq_false_iff_ne.mpr hchildGet, Bool.false_eq_true, ↓reduceIte]
                    omega
                  · have hc4 : (Algorithm.getCellStepRes b a0.remapL4[5 * (sp.toNat - 1) + 4]! == Algorithm.UNCOMPUTED) = true := by
                      simp only [hc1, hc2, hc3, Bool.false_or] at hsomeUnc; exact hsomeUnc
                    have hchEq : child = a0.remapL4[5 * (sp.toNat - 1) + 4]! := by dsimp only [child]; simp [hc1, hc2, hc3]
                    rw [hchEq] at hchildGet
                    simp only [hc4, ↓reduceIte] at hcnt
                    simp only [beq_eq_false_iff_ne.mpr hchildGet, Bool.false_eq_true, ↓reduceIte]
                    omega
            by_cases hb1Mem : b1.cellStepRes[id.toNat]! ≠ Algorithm.UNCOMPUTED
            · -- Rare cache-hit shortcut if `id` got memoized while stepping a quadrant!
              have hf1Pos : 1 ≤ f1.toNat := by simp [Nat.succ_mul] at hfc; omega
              have hf1Ne : f1 ≠ 0 := by intro h0; rw [h0] at hf1Pos; simp at hf1Pos
              have hf1sub : (f1 - 1).toNat = f1.toNat - 1 := by
                rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by change 1 ≤ f1.toNat; omega)), UInt32.toNat_one]
              have hspNe1 : (sp == 0 || b1.overflow != 0) = false := by
                rw [hbd1'.ovf]; simp only [bne_self_eq_false, Bool.or_false, beq_eq_false_iff_ne]
                intro h0; rw [h0] at hsp1; simp at hsp1
              have hq0_1 : b1.remapL4[5 * (sp.toNat - 1)]! = id := by rw [hgb1'.below _ (by omega), hq0]
              have hni1 := Algorithm.NodeIs.extend hgb.wf hgb1'.ext hniB
              have hpop1 : b1.stepCellSerialLoop sp stackLimit f1 = b1.stepCellSerialLoop (sp - 1) stackLimit (f1 - 1) := by
                rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
                simp only [hf1Ne, ↓reduceDIte, hspNe1, Bool.false_eq_true, ↓reduceIte, hbase, hq0_1,
                  Algorithm.node_not_ge hni1, bne_iff_ne.mpr hb1Mem]
              exact ⟨b1, f1 - 1, hstepOne.trans hpop1, hgb1'.mono (by omega),
                abh_bounds_mono hbd1' (by simp only [Nat.succ_mul]; omega) (by simp only [Nat.succ_mul]; omega),
                hb1Mem, by simp only [Nat.succ_mul]; omega⟩
            · have hb1Unc : b1.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED := by
                by_cases hh : b1.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED
                · exact hh
                · exact absurd hh hb1Mem
              obtain ⟨b', f', hloop2, hgb2, hbd2, hmem2, hf2⟩ :=
                ihk b1 f1 (hgb.trans hgb1') hbd1'.ovf hb1Unc
                  (hbd1'.l4Mask.trans hblm) (hbd1'.cellMask.trans hbcm) (hbd1'.remapSz.trans hbrem)
                  hcntDrop (by simp [Nat.succ_mul] at hfc; omega)
                  (by have := hbd1'.l4; rw [hbd1'.l4Mask]; simp [Nat.succ_mul] at hbl; omega)
                  (by have := hbd1'.cell; rw [hbd1'.cellMask]; simp [Nat.succ_mul] at hbc; omega)
              exact ⟨b', f', hstepOne.trans hloop2, (hgb1'.mono (by omega)).trans hgb2,
                abh_bounds_mono (abh_bounds_trans hbd1' hbd2)
                  (by simp [Nat.succ_mul]; omega) (by simp [Nat.succ_mul]; omega),
                hmem2, by simp [Nat.succ_mul]; omega⟩
      -- Now run `a.stepCellSerialLoop`: note `a` expands to `a0` inside the VERY FIRST iteration!
      -- Wait: `stepCellSerialLoop` on `a` computes `a0 = expandFrameIfNeeded` AND ALSO either pushes or combines in that same iteration!
      -- Equivalently, `a0.stepCellSerialLoop sp stackLimit fuel` does the EXACT SAME thing as `a.stepCellSerialLoop sp stackLimit fuel`
      -- because `a0` already has `expandFrameIfNeeded = a0`, `a0.remapL4[base] = id`, `a0.cellStepRes[id] = a.cellStepRes[id]`, `a0.cellLevel[id] = a.cellLevel[id]`!
      have ha0Unc : a0.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED := by
        have hmemEq : a.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED := by
          by_cases hh : a.cellStepRes[id.toNat]! = Algorithm.UNCOMPUTED
          · exact hh
          · exact absurd hh hmem
        have hcsr := abh_expandFrame_cellStepRes_old a id ((sp - 1) * Algorithm.stepFrameWidth)
          id.toNat (UInt32.lt_iff_toNat_lt.mp hni.lt_cell)
        exact hcsr.trans hmemEq
      have hcnt4 : abhUncompCount a0 a0.remapL4[5 * (sp.toNat - 1) + 1]! a0.remapL4[5 * (sp.toNat - 1) + 2]!
          a0.remapL4[5 * (sp.toNat - 1) + 3]! a0.remapL4[5 * (sp.toNat - 1) + 4]! ≤ 4 := by
        unfold abhUncompCount; split <;> split <;> split <;> split <;> omega
      have hsameLoop : a.stepCellSerialLoop sp stackLimit fuel = a0.stepCellSerialLoop sp stackLimit fuel := by
        have hspNe0 : (sp == 0 || a0.overflow != 0) = false := by
          rw [hexpBud.ovf]; simp only [bne_self_eq_false, Bool.or_false, beq_eq_false_iff_ne]
          intro h0; rw [h0] at hsp1; simp at hsp1
        have hnotge0 := Algorithm.node_not_ge (Algorithm.NodeIs.extend hwf hg0.ext hni)
        have hlv0 : a0.cellLevel[id.toNat]! = a.cellLevel[id.toNat]! :=
          (hg0.ext.cell _ (UInt32.lt_iff_toNat_lt.mp hni.lt_cell)).2.2.2.2
        have hlvGt0 : ¬ (a0.cellLevel[id.toNat]! ≤ 5) := by rw [hlv0]; exact hlvGt
        have hexp0 : a0.expandFrameIfNeeded id ((sp - 1) * Algorithm.stepFrameWidth) = a0 := by
          unfold Algorithm.FlatHashLifeArena.expandFrameIfNeeded
          dsimp only [a0]
          rw [hb1]; simp only [beq_eq_false_iff_ne.mpr qn1.ne_uncomputed, Bool.false_eq_true, ↓reduceIte]
        have hmemA : (a.cellStepRes[id.toNat]! != Algorithm.UNCOMPUTED) = false := by simpa using hmem
        conv => lhs; rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
        conv => rhs; rw [Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
        simp only [hfuelNe, ↓reduceDIte, hspNe, hspNe0, Bool.false_eq_true, ↓reduceIte, hbase,
          hslot0, hslot0_a0, hnotge, hnotge0, hmemA, ha0Unc, bne_self_eq_false, hlvGt, hlvGt0,
          hexpEq, hexp0]
        rw [hlv0]
      obtain ⟨b', f', hloopF, hgbF, hbdF, hmemF, hfF⟩ :=
        hfinish 4 a0 fuel (Algorithm.GrowsAbove.refl hg0.wf _) hexpBud.ovf ha0Unc
          hexpBud.l4Mask hexpBud.cellMask hexpBud.remapSz hcnt4
          (by omega)
          (by have := hexpBud.l4; dsimp only [a0] at this ⊢; rw [hexpBud.l4Mask]; omega)
          (by have := hexpBud.cell; dsimp only [a0] at this ⊢; rw [hexpBud.cellMask]; omega)
      exact ⟨b', f', hsameLoop.trans hloopF, (hg0.mono (by omega)).trans hgbF,
        abh_bounds_mono (abh_bounds_trans hexpBud hbdF) (by omega) (by omega),
        hmemF, by omega⟩

private theorem abh_stepCellSerial_budget {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) (hov : a.overflow = 0)
    (hlm : a.l4Mask.toNat + 1 ≤ 262144) (hcm : a.cellMask.toNat + 1 ≤ 262144)
    {h : Nat} {id : UInt32} {m : Algorithm.MacroCell}
    (hni : Algorithm.NodeIs a (h + 1) id m)
    (hremLo : 5 * (h + 1) ≤ a.remapL4.size) (hremHi : a.remapL4.size < 2 ^ 32)
    (hfuel : abhFuelNeed h ≤ (a.cellMask.toNat + 1) * 8 + 1024)
    (hl : a.l4Count.toNat + abhL4Need h ≤ a.l4Mask.toNat + 1)
    (hc : a.cellCount.toNat + abhCellNeed h ≤ a.cellMask.toNat + 1) :
    let r := a.stepCellSerial id
    Algorithm.ArenaWF r.2 ∧
    AbhArenaBounds a r.2 (abhL4Need h) (abhCellNeed h) ∧
    Algorithm.NodeIs r.2 h r.1 (Algorithm.hashLifeStep m) := by
  have hspec := Algorithm.stepCellSerial_spec hwf hni
  have hsz32 : a.remapL4.size.toUInt32.toNat = a.remapL4.size := Algorithm.u32_ofNat_toNat hremHi
  have hlimNat : (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth).toNat = a.remapL4.size / 5 := by
    rw [UInt32.toNat_div, hsz32, Algorithm.stepFrameWidth_toNat]
  have hlimGe : h + 1 ≤ (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth).toNat := by omega
  have hlimNe0 : ((a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth) == 0) = false := by
    simp only [beq_eq_false_iff_ne]
    intro h0; have := congrArg UInt32.toNat h0; change (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth).toNat = 0 at this; omega
  have hmaxNat : ((a.cellMask + 1) * 8 + 1024).toNat = (a.cellMask.toNat + 1) * 8 + 1024 := by
    have h1 : (a.cellMask + 1).toNat = a.cellMask.toNat + 1 := by
      rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by change a.cellMask.toNat + 1 < 4294967296; omega)]
    have h2 : ((a.cellMask + 1) * 8).toNat = (a.cellMask.toNat + 1) * 8 := by
      rw [UInt32.toNat_mul, h1]; change ((a.cellMask.toNat + 1) * 8) % 4294967296 = _; omega
    rw [UInt32.toNat_add, h2]; change ((a.cellMask.toNat + 1) * 8 + 1024) % 4294967296 = _; omega
  let a0 := (a.setRemapL4 0 id).setRemapL4 1 Algorithm.UNCOMPUTED
  have hwf0 : Algorithm.ArenaWF a0 := (hwf.setRemapL4 0 id).setRemapL4 1 Algorithm.UNCOMPUTED
  have hbd0 : AbhArenaBounds a a0 0 0 :=
    abh_bounds_trans (abh_bounds_setRemapL4 hov 0 id)
      (abh_bounds_setRemapL4 (a := a.setRemapL4 0 id) hov 1 Algorithm.UNCOMPUTED)
  have hni0 : Algorithm.NodeIs a0 (h + 1) id m :=
    Algorithm.NodeIs.extend hwf
      ((Algorithm.Extends.of_same (Algorithm.SameNodes.setRemapL4 a 0 id)).trans
       (Algorithm.Extends.of_same (Algorithm.SameNodes.setRemapL4 _ 1 Algorithm.UNCOMPUTED))) hni
  have hs0 : a0.remapL4[5 * ((1 : UInt32).toNat - 1)]! = id := by
    change ((a.remapL4.set! (0 : UInt32).toNat id).set! (1 : UInt32).toNat Algorithm.UNCOMPUTED)[0]! = id
    rw [Algorithm.getElem!_set!_ne _ _ _ _ (by decide), show (0 : UInt32).toNat = 0 from rfl,
      Algorithm.getElem!_set!_self _ _ _ (by omega)]
  have hs1 : a0.remapL4[5 * ((1 : UInt32).toNat - 1) + 1]! = Algorithm.UNCOMPUTED := by
    change ((a.remapL4.set! (0 : UInt32).toNat id).set! (1 : UInt32).toNat Algorithm.UNCOMPUTED)[1]! = Algorithm.UNCOMPUTED
    rw [show (1 : UInt32).toNat = 1 from rfl, Algorithm.getElem!_set!_self _ _ _ (by rw [Algorithm.size_set!]; omega)]
  obtain ⟨a', f', hloop, hgb, hbd, hmem, _⟩ :=
    abh_stepCellSerialLoop_pop_budget h a0 1 (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth)
      ((a.cellMask + 1) * 8 + 1024) id m hwf0 hov
      (by rw [hbd0.l4Mask]; omega) (by rw [hbd0.cellMask]; omega) (by decide) (by change 1 + h ≤ _; omega)
      (by rw [hbd0.remapSz, hlimNat]; omega) (by rw [hlimNat]; omega)
      (by rw [hmaxNat]; exact hfuel) hl hc hni0 hs0 hs1
  have hzero : a'.stepCellSerialLoop ((1 : UInt32) - 1) (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth) f' = a' := by
    rw [show (1 : UInt32) - 1 = 0 from rfl, Algorithm.FlatHashLifeArena.stepCellSerialLoop.eq_1]
    split
    · rfl
    · simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
  have hloopEq : a0.stepCellSerialLoop 1 (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth) ((a.cellMask + 1) * 8 + 1024) = a' :=
    hloop.trans hzero
  have hgetRes : Algorithm.getCellStepRes a' id ≠ Algorithm.UNCOMPUTED := by
    unfold Algorithm.getCellStepRes
    have hlt' : id < a'.cellCount := hgb.ext.cell_lt hni0.lt_cell
    simp only [hlt', ↓reduceIte]; exact hmem
  have hbdTot : AbhArenaBounds a a' (abhL4Need h) (abhCellNeed h) :=
    abh_bounds_mono (abh_bounds_trans hbd0 hbd) (by omega) (by omega)
  have hstepEq : a.stepCellSerial id = (Algorithm.getCellStepRes a' id, a') := by
    unfold Algorithm.FlatHashLifeArena.stepCellSerial
    simp only [hlimNe0, Bool.false_eq_true, ↓reduceIte]
    change (let a1 := a0.stepCellSerialLoop 1 (a.remapL4.size.toUInt32 / Algorithm.stepFrameWidth) ((a.cellMask + 1) * 8 + 1024)
            let res := Algorithm.getCellStepRes a1 id
            if a1.overflow != 0 || res == Algorithm.UNCOMPUTED then (Algorithm.UNCOMPUTED, a1.setOverflow) else (res, a1)) = _
    rw [hloopEq]
    dsimp only
    have hov' := hbdTot.ovf
    simp only [hov', bne_self_eq_false, Bool.false_or, beq_eq_false_iff_ne.mpr hgetRes,
      Bool.false_eq_true, ↓reduceIte]
  rw [hstepEq] at hspec ⊢
  exact ⟨hspec.1.wf, hbdTot, hspec.2 hbdTot.ovf⟩

private theorem abh_stepOneGeneration_budget {a : Algorithm.FlatHashLifeArena}
    (hwf : Algorithm.ArenaWF a) (hov : a.overflow = 0)
    (hlm : a.l4Mask.toNat + 1 ≤ 262144) (hcm : a.cellMask.toNat + 1 ≤ 262144)
    (hremLo : 5 * 7 ≤ a.remapL4.size) (hremHi : a.remapL4.size < 2 ^ 32)
    {h : Nat} (hh4 : h ≤ 3) {ox oy : Int32} {id : UInt32} {m : Algorithm.MacroCell}
    (hni : Algorithm.NodeIs a (h + 1) id m)
    (hox : -2 ^ 28 ≤ ox.toInt ∧ ox.toInt ≤ 2 ^ 28)
    (hoy : -2 ^ 28 ≤ oy.toInt ∧ oy.toInt ≤ 2 ^ 28)
    (hfuel : abhFuelNeed (h + 2) ≤ (a.cellMask.toNat + 1) * 8 + 1024)
    (hl : a.l4Count.toNat + abhL4Need (h + 2) ≤ a.l4Mask.toNat + 1)
    (hc : a.cellCount.toNat + (9 + abhCellNeed (h + 2)) ≤ a.cellMask.toNat + 1) :
    let r := a.stepOneGeneration ox oy id
    ∃ (h' : Nat) (m' : Algorithm.MacroCell),
      h' ≤ h + 1 ∧
      Algorithm.ArenaWF r.2 ∧
      AbhArenaBounds a r.2 (abhL4Need (h + 2)) (9 + abhCellNeed (h + 2)) ∧
      Algorithm.NodeIs r.2 (h' + 1) r.1.2.2 m' ∧
      (ox.toInt - 2 ^ 12 ≤ r.1.1.toInt ∧ r.1.1.toInt ≤ ox.toInt + 2 ^ 12) ∧
      (oy.toInt - 2 ^ 12 ≤ r.1.2.1.toInt ∧ r.1.2.1.toInt ≤ oy.toInt + 2 ^ 12) := by
  have hnotge := Algorithm.node_not_ge hni
  have hlvNat : a.cellLevel[id.toNat]!.toUInt32.toNat = h + 5 := by
    rw [UInt8.toNat_toUInt32]; exact hni.level
  have hpowVal : ∀ e : UInt32, e.toNat ≤ 9 → (Algorithm.pow2Int64 e).toInt = (2 : Int) ^ e.toNat := by
    intro e he
    unfold Algorithm.pow2Int64
    have hsh : ((1 : UInt64) <<< e.toUInt64).toNat = 2 ^ e.toNat := by
      rw [UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl, UInt32.toNat_toUInt64,
        Nat.mod_eq_of_lt (by omega : e.toNat < 64), Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) he) (by decide))
    have hif := abh_i64_toInt_eq_cond ((1 : UInt64) <<< e.toUInt64).toInt64
    have hraw : ((1 : UInt64) <<< e.toUInt64).toInt64.toUInt64 = ((1 : UInt64) <<< e.toUInt64) := rfl
    rw [hraw, hsh] at hif
    have hlt63 : 2 ^ e.toNat < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) he) (by decide)
    simp only [hlt63, ↓reduceIte] at hif
    exact_mod_cast hif
  have hneedMono : abhL4Need h ≤ abhL4Need (h + 2) ∧ abhCellNeed h ≤ abhCellNeed (h + 2) ∧
      abhFuelNeed h ≤ abhFuelNeed (h + 2) := by
    have h1 : abhL4Need (h + 2) = 9 + 4 * (9 + 4 * abhL4Need h) := rfl
    have h2 : abhCellNeed (h + 2) = 14 + 4 * (14 + 4 * abhCellNeed h) := rfl
    have h3 : abhFuelNeed (h + 2) = 5 + 4 * (5 + 4 * abhFuelNeed h) := rfl
    omega
  have hlo : (-2147483648 : Int64).toInt = -2147483648 := by decide
  have hhi : (2147483647 : Int64).toInt = 2147483647 := by decide
  have h28 : (2 : Int) ^ 28 = 268435456 := by decide
  have h12 : (2 : Int) ^ 12 = 4096 := by decide
  unfold Algorithm.FlatHashLifeArena.stepOneGeneration
  simp only [hnotge, ↓reduceIte]
  let lvl := a.cellLevel[id.toNat]!.toUInt32
  have hlvlNat : lvl.toNat = h + 5 := hlvNat
  by_cases hexp : (lvl ≤ 5 || a.needToExpandCell id) = true
  · -- Expand by 2 levels (`k = h + 7 ≤ 10`), then step to height `h + 2` (so `h' = h + 1`)!
    have hkNat : (lvl + 2).toNat = h + 7 := by
      rw [UInt32.toNat_add, hlvlNat]; change (h + 5 + 2) % 4294967296 = h + 7; omega
    have hkLe30 : ¬ (lvl + 2 > 30) := by
      intro hgt; have := UInt32.lt_iff_toNat_lt.mp hgt; rw [hkNat] at this; change 30 < h + 7 at this; omega
    have hsub1 : (lvl - 1).toNat = h + 4 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hlvlNat]; change 1 ≤ h + 5; omega)),
        hlvlNat, UInt32.toNat_one]; omega
    have hsub2 : (lvl + 2 - 2).toNat = h + 5 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hkNat]; change 2 ≤ h + 7; omega)),
        hkNat]; change h + 7 - 2 = h + 5; omega
    have hp1 := hpowVal (lvl - 1) (by omega)
    have hp2 := hpowVal (lvl + 2 - 2) (by omega)
    rw [hsub1] at hp1; rw [hsub2] at hp2
    have hpow4Le : (2 : Int) ^ (h + 4) ≤ 128 := by
      have : (2 : Int) ^ (h + 4) ≤ (2 : Int) ^ 7 := abh_pow2_le_of_le (by omega)
      have h7 : (2 : Int) ^ 7 = 128 := by decide
      omega
    have hpow5Le : (2 : Int) ^ (h + 5) ≤ 256 := by
      have : (2 : Int) ^ (h + 5) ≤ (2 : Int) ^ 8 := abh_pow2_le_of_le (by omega)
      have h8 : (2 : Int) ^ 8 = 256 := by decide
      omega
    have hpowPos4 : 0 ≤ (2 : Int) ^ (h + 4) := by exact_mod_cast Nat.zero_le _
    have hpowPos5 : 0 ≤ (2 : Int) ^ (h + 5) := by exact_mod_cast Nat.zero_le _
    let delta : Int64 := -(3 * Algorithm.pow2Int64 (lvl - 1)) + Algorithm.pow2Int64 (lvl + 2 - 2)
    have hdeltaB : -512 ≤ delta.toInt ∧ delta.toInt ≤ 512 := by
      have hmul : (3 * Algorithm.pow2Int64 (lvl - 1)).toInt = 3 * (2 : Int) ^ (h + 4) := by
        rw [Int64.toInt_mul, hp1, show (3 : Int64).toInt = 3 from rfl]
        exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
      have hneg : (-(3 * Algorithm.pow2Int64 (lvl - 1))).toInt = -(3 * (2 : Int) ^ (h + 4)) := by
        rw [Int64.toInt_neg, hmul]
        exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
      have hadd : delta.toInt = -(3 * (2 : Int) ^ (h + 4)) + (2 : Int) ^ (h + 5) := by
        dsimp only [delta]; rw [Int64.toInt_add, hneg, hp2]
        exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
      omega
    have hnx : (ox.toInt64 + delta).toInt = ox.toInt + delta.toInt := by
      rw [Int64.toInt_add, Int32.toInt_toInt64]
      exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
    have hny : (oy.toInt64 + delta).toInt = oy.toInt + delta.toInt := by
      rw [Int64.toInt_add, Int32.toInt_toInt64]
      exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
    have hrange : (ox.toInt64 + delta < -2147483648 || ox.toInt64 + delta > 2147483647 ||
        oy.toInt64 + delta < -2147483648 || oy.toInt64 + delta > 2147483647) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
        Int64.lt_iff_toInt_lt, hnx, hny, hlo, hhi]
      omega
    rcases ee : a.expandCentered id with ⟨prepId, a1⟩
    have hexpS := Algorithm.flatExpandCentered_spec hwf hni (by omega)
    have hexpB := abh_expandCentered_budget hov (by omega) (by omega) id
    rw [ee] at hexpS hexpB; dsimp only at hexpS hexpB
    have hni1 := hexpS.2 hexpB.ovf
    have hstepB := abh_stepCellSerial_budget hexpS.1.wf hexpB.ovf
      (by rw [hexpB.l4Mask]; exact hlm) (by rw [hexpB.cellMask]; exact hcm)
      hni1 (by rw [hexpB.remapSz]; omega) (by rw [hexpB.remapSz]; exact hremHi)
      (by rw [hexpB.cellMask]; exact hfuel)
      (by have := hexpB.l4; rw [hexpB.l4Mask]; omega)
      (by have := hexpB.cell; rw [hexpB.cellMask]; omega)
    rcases es : a1.stepCellSerial prepId with ⟨nextId, a2⟩
    rw [es] at hstepB; dsimp only at hstepB
    have htot := abh_bounds_trans hexpB hstepB.2.1
    change ∃ (h' : Nat) (m' : Algorithm.MacroCell), _
    dsimp only [lvl, delta] at hexp hkLe30 hrange ⊢
    simp only [hexp, ↓reduceIte, hkLe30, hrange, Bool.false_eq_true, hexpB.ovf,
      bne_self_eq_false, es, hstepB.2.1.ovf]
    refine ⟨h + 1, Algorithm.hashLifeStep (Algorithm.expandCentered m), Nat.le_refl _,
      hstepB.1, abh_bounds_mono htot (by omega) (by omega), hstepB.2.2, ?_, ?_⟩
    · have := Algorithm.i64_toInt32_toInt (x := ox.toInt64 + delta) (by rw [hnx]; omega) (by rw [hnx]; omega)
      rw [this, hnx]; omega
    · have := Algorithm.i64_toInt32_toInt (x := oy.toInt64 + delta) (by rw [hny]; omega) (by rw [hny]; omega)
      rw [this, hny]; omega
  · -- No expand: `lvl ≥ 6` (`h ≥ 1`), step directly to height `h` (so `h' = h - 1 ≤ h + 1`)!
    have hgt5 : 1 ≤ h := by
      have hnot5 : ¬ (lvl ≤ 5) := by
        intro hle; exact hexp (by simp [hle])
      have := mt UInt32.le_iff_toNat_le.mpr hnot5
      rw [hlvlNat] at this; change ¬ h + 5 ≤ 5 at this; omega
    have hkLe30 : ¬ (lvl > 30) := by
      intro hgt; have := UInt32.lt_iff_toNat_lt.mp hgt; rw [hlvlNat] at this; change 30 < h + 5 at this; omega
    have hsub2 : (lvl - 2).toNat = h + 3 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hlvlNat]; change 2 ≤ h + 5; omega)),
        hlvlNat]; change h + 5 - 2 = h + 3; omega
    have hp2 := hpowVal (lvl - 2) (by omega)
    rw [hsub2] at hp2
    have hpow3Le : (2 : Int) ^ (h + 3) ≤ 64 := by
      have : (2 : Int) ^ (h + 3) ≤ (2 : Int) ^ 6 := abh_pow2_le_of_le (by omega)
      have h6 : (2 : Int) ^ 6 = 64 := by decide
      omega
    have hpowPos3 : 0 ≤ (2 : Int) ^ (h + 3) := by exact_mod_cast Nat.zero_le _
    let delta : Int64 := (0 : Int64) + Algorithm.pow2Int64 (lvl - 2)
    have hdeltaB : -512 ≤ delta.toInt ∧ delta.toInt ≤ 512 := by
      have : delta.toInt = (2 : Int) ^ (h + 3) := by
        dsimp only [delta]; rw [Int64.toInt_add, show (0 : Int64).toInt = 0 from rfl, Int.zero_add, hp2]
        exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
      omega
    have hnx : (ox.toInt64 + delta).toInt = ox.toInt + delta.toInt := by
      rw [Int64.toInt_add, Int32.toInt_toInt64]
      exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
    have hny : (oy.toInt64 + delta).toInt = oy.toInt + delta.toInt := by
      rw [Int64.toInt_add, Int32.toInt_toInt64]
      exact Int.bmod_eq_of_le (by change -9223372036854775808 ≤ _; omega) (by change _ < 9223372036854775808; omega)
    have hrange : (ox.toInt64 + delta < -2147483648 || ox.toInt64 + delta > 2147483647 ||
        oy.toInt64 + delta < -2147483648 || oy.toInt64 + delta > 2147483647) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt,
        Int64.lt_iff_toInt_lt, hnx, hny, hlo, hhi]
      omega
    have hstepB := abh_stepCellSerial_budget hwf hov hlm hcm hni
      (by omega) hremHi (by omega) (by omega) (by omega)
    rcases es : a.stepCellSerial id with ⟨nextId, a2⟩
    rw [es] at hstepB; dsimp only at hstepB
    have hni2 : Algorithm.NodeIs a2 ((h - 1) + 1) nextId (Algorithm.hashLifeStep m) := by
      rw [show h - 1 + 1 = h by omega]; exact hstepB.2.2
    change ∃ (h' : Nat) (m' : Algorithm.MacroCell), _
    dsimp only [lvl, delta] at hexp hkLe30 hrange ⊢
    simp only [hexp, ↓reduceIte, hkLe30, hrange, Bool.false_eq_true, hov, bne_self_eq_false,
      es, hstepB.2.1.ovf]
    refine ⟨h - 1, Algorithm.hashLifeStep m, by omega, hstepB.1,
      abh_bounds_mono hstepB.2.1 (by omega) (by omega), hni2, ?_, ?_⟩
    · have := Algorithm.i64_toInt32_toInt (x := ox.toInt64 + delta) (by rw [hnx]; omega) (by rw [hnx]; omega)
      rw [this, hnx]; omega
    · have := Algorithm.i64_toInt32_toInt (x := oy.toInt64 + delta) (by rw [hny]; omega) (by rw [hny]; omega)
      rw [this, hny]; omega

private theorem abh_isNearCapacity_false_14 {a : Algorithm.FlatHashLifeArena}
    (hl4m : a.l4Mask = 16383) (hcellm : a.cellMask = 16383)
    (hl4 : a.l4Count.toNat < 12288) (hcell : a.cellCount.toNat < 12288) :
    a.isNearCapacity = false := by
  unfold Algorithm.FlatHashLifeArena.isNearCapacity
  rw [hl4m, hcellm]
  have h3 : (((16383 : UInt32) + 1) * 3).toNat = 49152 := rfl
  have hl4Mul : (a.l4Count * 4).toNat = a.l4Count.toNat * 4 := by
    rw [UInt32.toNat_mul]; change (a.l4Count.toNat * 4) % 4294967296 = _; omega
  have hcMul : (a.cellCount * 4).toNat = a.cellCount.toNat * 4 := by
    rw [UInt32.toNat_mul]; change (a.cellCount.toNat * 4) % 4294967296 = _; omega
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le,
    UInt32.le_iff_toNat_le, h3, hl4Mul, hcMul]
  omega

/-- **Universal Constructive Normal-Mode Flat Arena Witness (Level-4 / `importLevel4Root`)**:
For **ANY** 16×16 Level-4 pattern `(nw, ne, sw, se : UInt64)` (including blinker, block, glider,
R-pentomino, etc.) at offset `(ox, oy)` with `|ox|, |oy| ≤ 2^27`, importing it into the real
default `2^14` arena `algSwFreshFlatArena 14` via `importLevel4Root` succeeds (`overflow = 0`),
and stepping for `n ≤ 2` generations NEVER overflows (`overflow = 0`) and NEVER approaches
the 75% compaction threshold (`isNearCapacity = false` at every step `j < n`)! -/
theorem algSw_freshArena14_level4_stepN (ox oy : Int32) (nw ne sw se : UInt64)
    (hox : -2 ^ 27 ≤ ox.toInt ∧ ox.toInt ≤ 2 ^ 27)
    (hoy : -2 ^ 27 ≤ oy.toInt ∧ oy.toInt ≤ 2 ^ 27)
    (n : Nat) (hn : n ≤ 2) :
    let a0 := algSwFreshFlatArena 14
    let imp := a0.importLevel4Root ox oy nw ne sw se
    imp.1.2.2 ≠ Algorithm.UNCOMPUTED ∧
    imp.2.overflow = 0 ∧
    (imp.2.stepOneGenerationN n imp.1.1 imp.1.2.1 imp.1.2.2).2.overflow = 0 ∧
    (∀ j < n, (imp.2.stepOneGenerationN j imp.1.1 imp.1.2.1 imp.1.2.2).2.isNearCapacity = false) := by
  let a0 := algSwFreshFlatArena 14
  obtain ⟨hwf0, hov0, hl40, hcell0, hl4m0, hcellm0⟩ := algSwFreshFlatArena_spec 14
  have hl4m14 : a0.l4Mask = 16383 := hl4m0
  have hcm14 : a0.cellMask = 16383 := hcellm0
  have hrem14 : a0.remapL4.size = 16384 := algSwFreshFlatArena_remapL4_size 14
  have h27 : (2 : Int) ^ 27 = 134217728 := by decide
  have h28 : (2 : Int) ^ 28 = 268435456 := by decide
  have hlo64 : (-2147483648 : Int64).toInt = -2147483648 := by decide
  have hnx : (ox.toInt64 - 24).toInt = ox.toInt - 24 := by
    rw [Int64.toInt_sub, Int32.toInt_toInt64, show (24 : Int64).toInt = 24 from rfl]
    unfold Int.bmod; dsimp only; omega
  have hny : (oy.toInt64 - 24).toInt = oy.toInt - 24 := by
    rw [Int64.toInt_sub, Int32.toInt_toInt64, show (24 : Int64).toInt = 24 from rfl]
    unfold Int.bmod; dsimp only; omega
  have hnotLo : ((ox.toInt64 - 24 < -2147483648 || oy.toInt64 - 24 < -2147483648)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Int64.lt_iff_toInt_lt, hnx, hny, hlo64]
    omega
  have hl4mNat : (algSwFreshFlatArena 14).l4Mask.toNat + 1 = 16384 := by rw [hl4m14]; rfl
  have hcmNat : (algSwFreshFlatArena 14).cellMask.toNat + 1 = 16384 := by rw [hcm14]; rfl
  have hl40Nat : (algSwFreshFlatArena 14).l4Count.toNat = 1 := by rw [hl40]; rfl
  have hcell0Nat : (algSwFreshFlatArena 14).cellCount.toNat = 56 := by rw [hcell0]; rfl
  rcases e1 : a0.internLevel4 nw ne sw se with ⟨l4Id, a1⟩
  have hb1 := abh_internLevel4_budget hov0 (by omega) (by omega) nw ne sw se
  rw [e1] at hb1; dsimp only at hb1
  rcases e2 : a1.expandLevel4Centered l4Id with ⟨rootId, a2⟩
  have hb2 := abh_expandLevel4Centered_budget hb1.ovf (by rw [hb1.l4Mask]; omega)
    (by rw [hb1.cellMask]; omega) (by have := hb1.l4; rw [hb1.l4Mask]; omega)
    (by have := hb1.cell; rw [hb1.cellMask]; omega) l4Id
  rw [e2] at hb2; dsimp only at hb2
  have hb12 := abh_bounds_trans hb1 hb2
  have himpEq : a0.importLevel4Root ox oy nw ne sw se = (((ox.toInt64 - 24).toInt32, (oy.toInt64 - 24).toInt32, rootId), a2) := by
    unfold Algorithm.FlatHashLifeArena.importLevel4Root
    simp only [hnotLo, Bool.false_eq_true, ↓reduceIte, e1, hb1.ovf, bne_self_eq_false, e2, hb2.ovf]
  have himpSpec := Algorithm.importLevel4Root_spec hwf0 ox oy nw ne sw se
  rw [himpEq] at himpSpec; dsimp only at himpSpec
  have hwf2 : Algorithm.ArenaWF a2 := himpSpec.1.wf
  have hok2 : rootId ≠ Algorithm.UNCOMPUTED ∧
      Algorithm.NodeIs a2 2 rootId (Algorithm.expandCentered (Algorithm.makeLevel4Node nw ne sw se)) := by
    have h1 := Algorithm.internLevel4_spec hwf0 nw ne sw se
    rw [e1] at h1; dsimp only at h1
    have h2 := Algorithm.expandLevel4Centered_spec h1.1.wf (h1.2 hb1.ovf)
    rw [e2] at h2; dsimp only at h2
    have hni2 := h2.2 hb2.ovf
    exact ⟨hni2.ne_uncomputed, hni2⟩
  have hox2 : -2 ^ 28 + 2 ^ 13 ≤ ((ox.toInt64 - 24).toInt32).toInt ∧
      ((ox.toInt64 - 24).toInt32).toInt ≤ 2 ^ 28 - 2 ^ 13 := by
    have := Algorithm.i64_toInt32_toInt (x := ox.toInt64 - 24) (by rw [hnx]; omega) (by rw [hnx]; omega)
    have h13 : (2 : Int) ^ 13 = 8192 := by decide
    rw [this, hnx]; omega
  have hoy2 : -2 ^ 28 + 2 ^ 13 ≤ ((oy.toInt64 - 24).toInt32).toInt ∧
      ((oy.toInt64 - 24).toInt32).toInt ≤ 2 ^ 28 - 2 ^ 13 := by
    have := Algorithm.i64_toInt32_toInt (x := oy.toInt64 - 24) (by rw [hny]; omega) (by rw [hny]; omega)
    have h13 : (2 : Int) ^ 13 = 8192 := by decide
    rw [this, hny]; omega
  have hl4_2 : a2.l4Count.toNat ≤ 6 := by have := hb12.l4; omega
  have hcell_2 : a2.cellCount.toNat ≤ 61 := by have := hb12.cell; omega
  have hrem_2 : a2.remapL4.size = 16384 := hb12.remapSz.trans hrem14
  have hl4m_2 : a2.l4Mask = 16383 := hb12.l4Mask.trans hl4m14
  have hcm_2 : a2.cellMask = 16383 := hb12.cellMask.trans hcm14
  have hnear2 : a2.isNearCapacity = false :=
    abh_isNearCapacity_false_14 hl4m_2 hcm_2 (by omega) (by omega)
  have hstep1 := abh_stepOneGeneration_budget hwf2 hb12.ovf
    (by rw [hl4m_2]; decide) (by rw [hcm_2]; decide)
    (by rw [hrem_2]; omega) (by rw [hrem_2]; decide)
    (h := 1) (by omega) (ox := (ox.toInt64 - 24).toInt32) (oy := (oy.toInt64 - 24).toInt32) hok2.2
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by rw [hcm_2]; decide) (by rw [hl4m_2]; change a2.l4Count.toNat + 509 ≤ 16384; omega)
    (by rw [hcm_2]; change a2.cellCount.toNat + (9 + 294) ≤ 16384; omega)
  rcases es1 : a2.stepOneGeneration (ox.toInt64 - 24).toInt32 (oy.toInt64 - 24).toInt32 rootId with
    ⟨⟨ox3, oy3, id3⟩, a3⟩
  rw [es1] at hstep1; dsimp only at hstep1
  obtain ⟨h3, m3, hh3, hwf3, hbd3, hni3, hox3, hoy3⟩ := hstep1
  have hl4_3 : a3.l4Count.toNat ≤ 515 := by have := hbd3.l4; change a3.l4Count.toNat ≤ a2.l4Count.toNat + 509 at this; omega
  have hcell_3 : a3.cellCount.toNat ≤ 364 := by have := hbd3.cell; change a3.cellCount.toNat ≤ a2.cellCount.toNat + (9 + 294) at this; omega
  have hl4m_3 : a3.l4Mask = 16383 := hbd3.l4Mask.trans hl4m_2
  have hcm_3 : a3.cellMask = 16383 := hbd3.cellMask.trans hcm_2
  have hrem_3 : a3.remapL4.size = 16384 := hbd3.remapSz.trans hrem_2
  have hnear3 : a3.isNearCapacity = false :=
    abh_isNearCapacity_false_14 hl4m_3 hcm_3 (by omega) (by omega)
  have h12 : (2 : Int) ^ 12 = 4096 := by decide
  have h13 : (2 : Int) ^ 13 = 8192 := by decide
  have hl4NeedLe : abhL4Need (h3 + 2) ≤ abhL4Need 4 := by
    have : h3 = 0 ∨ h3 = 1 ∨ h3 = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hcellNeedLe : abhCellNeed (h3 + 2) ≤ abhCellNeed 4 := by
    have : h3 = 0 ∨ h3 = 1 ∨ h3 = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hfuelNeedLe : abhFuelNeed (h3 + 2) ≤ abhFuelNeed 4 := by
    have : h3 = 0 ∨ h3 = 1 ∨ h3 = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have hstep2 := abh_stepOneGeneration_budget hwf3 hbd3.ovf
    (by rw [hl4m_3]; decide) (by rw [hcm_3]; decide)
    (by rw [hrem_3]; omega) (by rw [hrem_3]; decide)
    (h := h3) (by omega) (ox := ox3) (oy := oy3) hni3 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    (by rw [hcm_3]; have : abhFuelNeed 4 = 681 := rfl; change abhFuelNeed (h3 + 2) ≤ 132096; omega)
    (by rw [hl4m_3]; have : abhL4Need 4 = 2045 := rfl; change a3.l4Count.toNat + abhL4Need (h3 + 2) ≤ 16384; omega)
    (by rw [hcm_3]; have : abhCellNeed 4 = 1190 := rfl; change a3.cellCount.toNat + (9 + abhCellNeed (h3 + 2)) ≤ 16384; omega)
  rcases es2 : a3.stepOneGeneration ox3 oy3 id3 with ⟨⟨ox4, oy4, id4⟩, a4⟩
  rw [es2] at hstep2; dsimp only at hstep2
  obtain ⟨h4, m4, _, _, hbd4, hni4, _, _⟩ := hstep2
  have hstepN0 : a2.stepOneGenerationN 0 (ox.toInt64 - 24).toInt32 (oy.toInt64 - 24).toInt32 rootId =
      (((ox.toInt64 - 24).toInt32, (oy.toInt64 - 24).toInt32, rootId), a2) := rfl
  have hstepN1 : a2.stepOneGenerationN 1 (ox.toInt64 - 24).toInt32 (oy.toInt64 - 24).toInt32 rootId =
      ((ox3, oy3, id3), a3) := by
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [es1]; dsimp only
    simp only [beq_eq_false_iff_ne.mpr hni3.ne_uncomputed, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hstepN2 : a2.stepOneGenerationN 2 (ox.toInt64 - 24).toInt32 (oy.toInt64 - 24).toInt32 rootId =
      ((ox4, oy4, id4), a4) := by
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [es1]; dsimp only
    simp only [beq_eq_false_iff_ne.mpr hni3.ne_uncomputed, Bool.false_eq_true, ↓reduceIte]
    unfold Algorithm.FlatHashLifeArena.stepOneGenerationN
    rw [es2]; dsimp only
    simp only [beq_eq_false_iff_ne.mpr hni4.ne_uncomputed, Bool.false_eq_true, ↓reduceIte]
    rfl
  dsimp only
  change (a0.importLevel4Root ox oy nw ne sw se).1.2.2 ≠ Algorithm.UNCOMPUTED ∧ _
  rw [himpEq]
  dsimp only
  refine ⟨hok2.1, hb12.ovf, ?_, ?_⟩
  · have hnCases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hnCases with rfl | rfl | rfl
    · rw [hstepN0]; exact hb12.ovf
    · rw [hstepN1]; exact hbd3.ovf
    · rw [hstepN2]; exact hbd4.ovf
  · intro j hj
    have hjCases : j = 0 ∨ j = 1 := by omega
    rcases hjCases with rfl | rfl
    · rw [hstepN0]; exact hnear2
    · rw [hstepN1]; exact hnear3

/-! ### Section 5: Speed-of-Light Live-Cell Cardinality Bound (for `NaiveAlgorithm` Composition) -/

/-- `dedupU64` preserves `Nodup`. -/
theorem algSw_dedupU64_nodup (xs : List UInt64) : (Algorithm.KotlinModel.dedupU64 xs).Nodup := by
  have haux : ∀ (ys acc : List UInt64), acc.Nodup →
      (ys.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).Nodup := by
    intro ys
    induction ys with
    | nil => intro acc hacc; exact hacc
    | cons y rest ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      by_cases hc : acc.contains y
      · simp only [hc, ↓reduceIte]
        exact ih acc hacc
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        apply ih (acc ++ [y])
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
        intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        subst hb; subst heq
        exact hc (List.contains_iff_mem.mpr ha)
  exact haux xs [] List.nodup_nil

/-- `naiveNextGenerationModel` ALWAYS outputs a `Nodup` list of packed cells! -/
theorem algSw_naiveNextGen_nodup (moore : UInt64 → List UInt64) (cells : List UInt64) :
    (Algorithm.KotlinModel.naiveNextGenerationModel moore cells).Nodup :=
  algSw_dedupU64_nodup _

private theorem abh_flatMap_length_eq {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ x, (f x).length = k) (xs : List α) :
    (xs.flatMap f).length = k * xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.flatMap_cons, List.length_append, hf x, ih, List.length_cons, Nat.mul_succ]
    omega

/-- Speed-of-light ball of radius `r` around a finite coordinate list `cells`. -/
private def abhBallList (r : Nat) (cells : List Coord) : List Coord :=
  let offs : List Int := (List.range (2 * r + 1)).map fun (i : Nat) => (i : Int) - (r : Int)
  cells.flatMap fun p => offs.flatMap fun dx => offs.map fun dy => (p.1 + dx, p.2 + dy)

private theorem abh_ballList_length (r : Nat) (cells : List Coord) :
    (abhBallList r cells).length = cells.length * (2 * r + 1) ^ 2 := by
  unfold abhBallList
  dsimp only
  let offs : List Int := (List.range (2 * r + 1)).map fun (i : Nat) => (i : Int) - (r : Int)
  have hoffsLen : offs.length = 2 * r + 1 := by simp [offs]
  have hinner : ∀ p : Coord, (offs.flatMap fun dx => offs.map fun dy => (p.1 + dx, p.2 + dy)).length =
      (2 * r + 1) * (2 * r + 1) := by
    intro p
    rw [abh_flatMap_length_eq _ (2 * r + 1) (fun _ => by simp [hoffsLen]), hoffsLen]
  rw [abh_flatMap_length_eq _ ((2 * r + 1) * (2 * r + 1)) hinner]
  rw [Nat.pow_two, Nat.mul_comm]

private theorem abh_mem_ballList {r : Nat} {cells : List Coord} {p c : Coord}
    (hp : p ∈ cells) (hdx : (c.1 - p.1).natAbs ≤ r) (hdy : (c.2 - p.2).natAbs ≤ r) :
    c ∈ abhBallList r cells := by
  unfold abhBallList
  dsimp only
  refine List.mem_flatMap.mpr ⟨p, hp, List.mem_flatMap.mpr ⟨c.1 - p.1, ?_, List.mem_map.mpr ⟨c.2 - p.2, ?_, ?_⟩⟩⟩
  · refine List.mem_map.mpr ⟨(c.1 - p.1 + (r : Int)).toNat, List.mem_range.mpr (by omega), by omega⟩
  · refine List.mem_map.mpr ⟨(c.2 - p.2 + (r : Int)).toNat, List.mem_range.mpr (by omega), by omega⟩
  · rcases c with ⟨cx, cy⟩; ext <;> omega

private theorem abh_stepN_speed_of_light (t : Nat) (cells : List Coord) :
    ∀ c ∈ Algorithm.stepN t cells, ∃ p ∈ cells,
      (c.1 - p.1).natAbs ≤ t ∧ (c.2 - p.2).natAbs ≤ t := by
  induction t with
  | zero =>
    intro c hc
    have hmem := (Algorithm.mem_deduplicate_iff_Impl c cells).mp hc
    exact ⟨c, hmem, by omega, by omega⟩
  | succ k ih =>
    intro c hc
    obtain ⟨q, hq, hdist⟩ := Algorithm.stepGrid_speed_of_light_Impl (Algorithm.stepN k cells) c hc
    obtain ⟨p, hp, hdx, hdy⟩ := ih q hq
    have hqx : (c.1 - q.1).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_left _ _) hdist
    have hqy : (c.2 - q.2).natAbs ≤ 1 := Nat.le_trans (Nat.le_max_right _ _) hdist
    exact ⟨p, hp, by omega, by omega⟩

private theorem abh_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
  intro xs
  induction xs with
  | nil => intro ys _ _; simp
  | cons x rest ih =>
    intro ys hnd hsub
    rw [List.nodup_cons] at hnd
    have hxmem : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hsubErase : ∀ z ∈ rest, z ∈ ys.erase x := by
      intro z hz
      have hne : z ≠ x := fun heq => hnd.1 (heq ▸ hz)
      exact (List.mem_erase_of_ne hne).mpr (hsub z (List.mem_cons_of_mem x hz))
    have hle := ih hnd.2 hsubErase
    have heraseLen : (ys.erase x).length + 1 = ys.length := by
      rw [List.length_erase_of_mem hxmem]
      have : 0 < ys.length := List.length_pos_of_mem hxmem
      omega
    simp only [List.length_cons]
    omega

/-- **Speed-of-Light Live-Cell Cardinality Bound**: after `t` generations from `cells`, ANY
`Nodup` list `xs` representing the same grid as `Algorithm.stepN t cells` has length at most
`cells.length * (2 * t + 1) ^ 2`! -/
theorem algSw_nodup_length_le_of_gridEq_stepN (t : Nat) (cells xs : List Coord)
    (hnd : xs.Nodup) (heq : gridOfCells xs = gridOfCells (Algorithm.stepN t cells)) :
    xs.length ≤ cells.length * (2 * t + 1) ^ 2 := by
  have hsub : ∀ c ∈ xs, c ∈ abhBallList t cells := by
    intro c hc
    have hmem : c ∈ Algorithm.stepN t cells :=
      ((abh_gridOfCells_eq_iff_mem xs (Algorithm.stepN t cells)).mp heq c).mp hc
    obtain ⟨p, hp, hdx, hdy⟩ := abh_stepN_speed_of_light t cells c hmem
    exact abh_mem_ballList hp hdx hdy
  have hle := abh_nodup_length_le_of_subset hnd hsub
  rwa [abh_ballList_length] at hle

end Algorithm.KotlinJvmVerification

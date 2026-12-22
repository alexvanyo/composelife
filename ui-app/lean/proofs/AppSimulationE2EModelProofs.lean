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

import models.AppSimulationE2EModel
import theorems.InteractiveUniverseModelTheorems

namespace ComposeLife.UiApp.AppSimulationE2EModel

open ComposeLife.Algorithm.Model
open ComposeLife.Algorithm.Contract
open ComposeLife.UiCells.Model
open ComposeLife.UiCells.Contract
open ComposeLife.UiApp.InteractiveUniverseModel
open Preferences.Model
open Database.Model

/-! ### Auxiliary Lemmas -/

private theorem gridOfCells_enterPatternByToggles (board pattern : CellGrid) (c : Coord) :
    gridOfCells (enterPatternByToggles board pattern) c =
      (gridOfCells board c || gridOfCells pattern c) := by
  unfold enterPatternByToggles
  induction pattern generalizing board with
  | nil =>
    simp [gridOfCells]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (withCell board x true)]
    rw [gridOfCells_withCell]
    unfold gridOfCells
    simp only [List.contains_cons]
    by_cases hcx : c = x
    · subst hcx
      simp
    · have hbeq : (c == x) = false := beq_false_of_ne hcx
      simp [hbeq]

private theorem stepSimulationN_grid
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (g k : Nat) (board : CellGrid) :
    gridOfCells (stepSimulationN stepAlgo alg g k board) =
      conwayIterate (k * g) (gridOfCells board) := by
  induction k generalizing board with
  | zero =>
    simp [stepSimulationN, conwayIterate]
  | succ k ih =>
    simp only [stepSimulationN, stepSimulationOnce]
    rw [ih, hsound alg board g]
    rw [← conwayIterate_add g (k * g) (gridOfCells board)]
    have hmul : g + k * g = (k + 1) * g := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hmul]

private theorem foldl_min_le (init : Int) (xs : List Coord) :
    xs.foldl (fun m p => if p.1 < m then p.1 else m) init ≤ init ∧
    ∀ p ∈ xs, xs.foldl (fun m q => if q.1 < m then q.1 else m) init ≤ p.1 := by
  induction xs generalizing init with
  | nil =>
    exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep := ih (if y.1 < init then y.1 else init)
    constructor
    · have hle : (if y.1 < init then y.1 else init) ≤ init := by
        split <;> omega
      exact Int.le_trans hstep.1 hle
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hys
      · have hle : (if p.1 < init then p.1 else init) ≤ p.1 := by
          split <;> omega
        exact Int.le_trans hstep.1 hle
      · exact hstep.2 p hys

private theorem foldl_minY_le (init : Int) (xs : List Coord) :
    xs.foldl (fun m p => if p.2 < m then p.2 else m) init ≤ init ∧
    ∀ p ∈ xs, xs.foldl (fun m q => if q.2 < m then q.2 else m) init ≤ p.2 := by
  induction xs generalizing init with
  | nil =>
    exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep := ih (if y.2 < init then y.2 else init)
    constructor
    · have hle : (if y.2 < init then y.2 else init) ≤ init := by
        split <;> omega
      exact Int.le_trans hstep.1 hle
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hys
      · have hle : (if p.2 < init then p.2 else init) ≤ p.2 := by
          split <;> omega
        exact Int.le_trans hstep.1 hle
      · exact hstep.2 p hys

private theorem foldl_maxX_ge (init : Int) (xs : List Coord) :
    init ≤ xs.foldl (fun m p => if m < p.1 then p.1 else m) init ∧
    ∀ p ∈ xs, p.1 ≤ xs.foldl (fun m q => if m < q.1 then q.1 else m) init := by
  induction xs generalizing init with
  | nil =>
    exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep := ih (if init < y.1 then y.1 else init)
    constructor
    · have hle : init ≤ (if init < y.1 then y.1 else init) := by
        split <;> omega
      exact Int.le_trans hle hstep.1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hys
      · have hle : p.1 ≤ (if init < p.1 then p.1 else init) := by
          split <;> omega
        exact Int.le_trans hle hstep.1
      · exact hstep.2 p hys

private theorem foldl_maxY_ge (init : Int) (xs : List Coord) :
    init ≤ xs.foldl (fun m p => if m < p.2 then p.2 else m) init ∧
    ∀ p ∈ xs, p.2 ≤ xs.foldl (fun m q => if m < q.2 then q.2 else m) init := by
  induction xs generalizing init with
  | nil =>
    exact ⟨Int.le_refl _, fun _ h => nomatch h⟩
  | cons y ys ih =>
    simp only [List.foldl_cons]
    have hstep := ih (if init < y.2 then y.2 else init)
    constructor
    · have hle : init ≤ (if init < y.2 then y.2 else init) := by
        split <;> omega
      exact Int.le_trans hle hstep.1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hys
      · have hle : p.2 ≤ (if init < p.2 then p.2 else init) := by
          split <;> omega
        exact Int.le_trans hle hstep.1
      · exact hstep.2 p hys

private theorem boundingBox_encloses_all (board : CellGrid) (p : Coord) (hp : p ∈ board) :
    let bb := boundingBoxCells board
    bb.1 ≤ p.1 ∧ p.1 < bb.2.2.1 ∧ bb.2.1 ≤ p.2 ∧ p.2 < bb.2.2.2 ∧
    bb.1 < bb.2.2.1 ∧ bb.2.1 < bb.2.2.2 := by
  cases board with
  | nil => exact nomatch hp
  | cons c cs =>
    dsimp only [boundingBoxCells]
    have hminX := foldl_min_le c.1 cs
    have hminY := foldl_minY_le c.2 cs
    have hmaxX := foldl_maxX_ge c.1 cs
    have hmaxY := foldl_maxY_ge c.2 cs
    rcases List.mem_cons.mp hp with rfl | hcs
    · exact ⟨hminX.1, by omega, hminY.1, by omega, by omega, by omega⟩
    · have h1 := hminX.2 p hcs
      have h2 := hmaxX.2 p hcs
      have h3 := hminY.2 p hcs
      have h4 := hmaxY.2 p hcs
      exact ⟨h1, by omega, h3, by omega, by omega, by omega⟩

private theorem selectAll_box_contains_all (board : CellGrid) (p : Coord) (hp : p ∈ board) :
    let bb := boundingBoxCells board
    let w := (bb.2.2.1 - bb.1) + 1
    let h := (bb.2.2.2 - bb.2.1) + 1
    (w != 0 && h != 0) = true ∧ inFixedBox (bb.1, bb.2.1) w h p = true := by
  have henc := boundingBox_encloses_all board p hp
  dsimp only at henc ⊢
  constructor
  · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor <;> omega
  · unfold inFixedBox
    simp only [decide_eq_true_eq]
    have hmin1 : min (boundingBoxCells board).1 ((boundingBoxCells board).1 +
        ((boundingBoxCells board).2.2.1 - (boundingBoxCells board).1 + 1)) = (boundingBoxCells board).1 := by omega
    have hmax1 : max (boundingBoxCells board).1 ((boundingBoxCells board).1 +
        ((boundingBoxCells board).2.2.1 - (boundingBoxCells board).1 + 1)) =
        (boundingBoxCells board).2.2.1 + 1 := by omega
    have hmin2 : min (boundingBoxCells board).2.1 ((boundingBoxCells board).2.1 +
        ((boundingBoxCells board).2.2.2 - (boundingBoxCells board).2.1 + 1)) = (boundingBoxCells board).2.1 := by omega
    have hmax2 : max (boundingBoxCells board).2.1 ((boundingBoxCells board).2.1 +
        ((boundingBoxCells board).2.2.2 - (boundingBoxCells board).2.1 + 1)) =
        (boundingBoxCells board).2.2.2 + 1 := by omega
    omega

private theorem selectAll_dims_nonzero (board : CellGrid) :
    let bb := boundingBoxCells board
    let w := (bb.2.2.1 - bb.1) + 1
    let h := (bb.2.2.2 - bb.2.1) + 1
    (w != 0 && h != 0) = true := by
  cases board with
  | nil => decide
  | cons c cs =>
    exact (selectAll_box_contains_all (c :: cs) c (List.mem_cons_self ..)).1

private theorem selectAll_getSelectedCells_eq (board : CellGrid) (c : Coord) :
    let bb := boundingBoxCells board
    let w := (bb.2.2.1 - bb.1) + 1
    let h := (bb.2.2.2 - bb.2.1) + 1
    gridOfCells (getSelectedCellsModel board (.fixedSelectingBox (bb.1, bb.2.1) w h)) c =
      gridOfCells board c := by
  dsimp only
  rw [getSelectedCellsModel_fixedBox_grid]
  cases hbg : gridOfCells board c with
  | false => rfl
  | true =>
    have hmem : c ∈ board := List.contains_iff_mem.mp hbg
    have hin := (selectAll_box_contains_all board c hmem).2
    simp [hin]

private theorem boundingBox_of_same_grid_eq_when_subset_filter (board : CellGrid) :
    let bb := boundingBoxCells board
    let w := (bb.2.2.1 - bb.1) + 1
    let h := (bb.2.2.2 - bb.2.1) + 1
    getSelectedCellsModel board (.fixedSelectingBox (bb.1, bb.2.1) w h) = board := by
  unfold getSelectedCellsModel
  apply List.filter_eq_self.mpr
  intro p hp
  exact (selectAll_box_contains_all board p hp).2

/-! ### Master Theorem Implementations -/

theorem togglePattern_enters_exact_grid_Impl (pattern : CellGrid) :
    gridOfCells (enterPatternByToggles [] pattern) = gridOfCells pattern := by
  funext c
  rw [gridOfCells_enterPatternByToggles]
  simp [gridOfCells]

theorem universal_pattern_entry_and_simulation_Impl
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (pattern : CellGrid) (g k : Nat) :
    let entered := enterPatternByToggles [] pattern
    gridOfCells (stepSimulationN stepAlgo alg g k entered) =
      conwayIterate (k * g) (gridOfCells pattern) := by
  dsimp only
  rw [stepSimulationN_grid stepAlgo hsound alg g k (enterPatternByToggles [] pattern)]
  rw [togglePattern_enters_exact_grid_Impl pattern]

theorem rle_paste_entry_and_simulation_Impl
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (pattern deserPattern : CellGrid)
    (hequiv : cellSetEquivModOffset deserPattern pattern)
    (pasteOffset : Int × Int) (g k : Nat) :
    let st0 : UniverseEditingState :=
      { board := [], selection := .noSelection, isRunning := false, clipboard := some deserPattern }
    let st1 := editingOnPaste st0 pasteOffset
    let res := editingOnApplyPaste st1
    res.1 = true ∧
    res.2.selection = .noSelection ∧
    ∃ dx dy : Int,
      gridOfCells (stepSimulationN stepAlgo alg g k res.2.board) =
        translateGridFn dx dy (conwayIterate (k * g) (gridOfCells pattern)) := by
  rcases hequiv with ⟨ox, oy, hgrid⟩
  let bb := boundingBoxCells deserPattern
  let pdx := pasteOffset.1 - bb.1
  let pdy := pasteOffset.2 - bb.2.1
  refine ⟨rfl, rfl, pdx + ox, pdy + oy, ?_⟩
  rw [stepSimulationN_grid stepAlgo hsound alg g k]
  have hboard : gridOfCells (editingOnApplyPaste (editingOnPaste
      { board := [], selection := .noSelection, isRunning := false, clipboard := some deserPattern }
      pasteOffset)).2.board =
      translateGridFn (pdx + ox) (pdy + oy) (gridOfCells pattern) := by
    funext c
    rcases c with ⟨x, y⟩
    simp only [editingOnPaste, editingSetSelectionToCellState, editingOnApplyPaste,
      gridOfCells_union, gridOfCells_translate]
    have hempty : gridOfCells [] (x, y) = false := rfl
    rw [hempty, Bool.false_or]
    unfold translateGridFn
    dsimp only
    change gridOfCells deserPattern (x - pdx, y - pdy) =
      gridOfCells pattern (x - (pdx + ox), y - (pdy + oy))
    rw [hgrid (x - pdx, y - pdy)]
    unfold translateGridFn
    dsimp only
    have hx : x - pdx - ox = x - (pdx + ox) := by omega
    have hy : y - pdy - oy = y - (pdy + oy) := by omega
    rw [hx, hy]
  rw [hboard, conwayIterate_translate]

theorem algorithm_hotswap_observational_equivalence_Impl
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (a1 a2 : AlgorithmTypeModel) (pattern : CellGrid) (g k1 k2 : Nat) :
    let afterPhase1 := stepSimulationN stepAlgo a1 g k1 pattern
    let afterHotSwap := stepSimulationN stepAlgo a2 g k2 afterPhase1
    let withoutHotSwap := stepSimulationN stepAlgo a1 g (k1 + k2) pattern
    gridOfCells afterHotSwap = gridOfCells withoutHotSwap ∧
    gridOfCells afterHotSwap = conwayIterate ((k1 + k2) * g) (gridOfCells pattern) := by
  dsimp only
  rw [stepSimulationN_grid stepAlgo hsound a2 g k2]
  rw [stepSimulationN_grid stepAlgo hsound a1 g k1]
  rw [stepSimulationN_grid stepAlgo hsound a1 g (k1 + k2)]
  rw [← conwayIterate_add (k1 * g) (k2 * g) (gridOfCells pattern)]
  have hmul : k1 * g + k2 * g = (k1 + k2) * g := by
    rw [Nat.add_mul]
  rw [hmul]
  exact ⟨rfl, rfl⟩

theorem copy_cut_paste_roundtrip_Impl (board : CellGrid) (isRunning : Bool) :
    let st0 : UniverseEditingState :=
      { board := board, selection := .noSelection, isRunning := isRunning, clipboard := none }
    let stSel := editingOnSelectAll st0
    let copyRes := editingOnCopy stSel
    let cutRes := editingOnCut stSel
    let bb := boundingBoxCells board
    let pastedSt := editingOnPaste cutRes.2 (bb.1, bb.2.1)
    let applyRes := editingOnApplyPaste pastedSt
    copyRes.1 = true ∧
    copyRes.2.board = board ∧
    copyRes.2.clipboard = some board ∧
    cutRes.1 = true ∧
    cutRes.2.clipboard = some board ∧
    (∀ c, gridOfCells cutRes.2.board c = false) ∧
    applyRes.1 = true ∧
    applyRes.2.selection = .noSelection ∧
    gridOfCells applyRes.2.board = gridOfCells board := by
  dsimp only
  have hnz := selectAll_dims_nonzero board
  have hselEq := boundingBox_of_same_grid_eq_when_subset_filter board
  let sel0 := (editingOnSelectAll
    { board := board, selection := .noSelection, isRunning := isRunning, clipboard := none }).selection
  have hcopy : editingOnCopy (editingOnSelectAll
      { board := board, selection := .noSelection, isRunning := isRunning, clipboard := none }) =
      (true, { board := board, selection := sel0, isRunning := isRunning, clipboard := some board }) := by
    simp only [editingOnCopy, editingOnCopyCut, editingOnSelectAll, hnz, Bool.false_eq_true, ↓reduceIte, hselEq, sel0]
  have hcut : editingOnCut (editingOnSelectAll
      { board := board, selection := .noSelection, isRunning := isRunning, clipboard := none }) =
      (true, { board := subtractCells board board, selection := sel0, isRunning := isRunning, clipboard := some board }) := by
    simp only [editingOnCut, editingOnCopyCut, editingOnSelectAll, hnz, ↓reduceIte, hselEq, sel0]
  have hsubEmpty : ∀ c, gridOfCells (subtractCells board board) c = false := by
    intro c
    rw [gridOfCells_subtract]
    cases gridOfCells board c <;> rfl
  rw [hcopy, hcut]
  refine ⟨rfl, rfl, rfl, rfl, rfl, hsubEmpty, rfl, rfl, ?_⟩
  funext c
  rcases c with ⟨x, y⟩
  simp only [editingOnPaste, editingSetSelectionToCellState, editingOnApplyPaste,
    gridOfCells_union, gridOfCells_translate]
  rw [hsubEmpty (x, y), Bool.false_or]
  unfold translateGridFn
  dsimp only
  have hx : x - ((boundingBoxCells board).1 - (boundingBoxCells board).1) = x := by omega
  have hy : y - ((boundingBoxCells board).2.1 - (boundingBoxCells board).2.1) = y := by omega
  rw [hx, hy]

theorem paste_evolution_translation_invariance_Impl
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (pattern : CellGrid) (off1 off2 : Int × Int) (g k : Nat) :
    let pasteAt := fun off =>
      (editingOnApplyPaste (editingOnPaste
        { board := [], selection := .noSelection, isRunning := false, clipboard := some pattern } off)).2.board
    gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off2)) =
      translateGridFn (off2.1 - off1.1) (off2.2 - off1.2)
        (gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off1))) := by
  dsimp only
  rw [stepSimulationN_grid stepAlgo hsound alg g k]
  rw [stepSimulationN_grid stepAlgo hsound alg g k]
  rw [← conwayIterate_translate]
  congr 1
  funext c
  rcases c with ⟨x, y⟩
  simp only [editingOnPaste, editingSetSelectionToCellState, editingOnApplyPaste,
    gridOfCells_union, gridOfCells_translate, translateGridFn]
  have he1 : gridOfCells [] (x, y) = false := rfl
  have he2 : gridOfCells [] (x - (off2.1 - off1.1), y - (off2.2 - off1.2)) = false := rfl
  rw [he1, he2, Bool.false_or, Bool.false_or]
  have hx : x - (off2.1 - (boundingBoxCells pattern).1) =
      x - (off2.1 - off1.1) - (off1.1 - (boundingBoxCells pattern).1) := by omega
  have hy : y - (off2.2 - (boundingBoxCells pattern).2.1) =
      y - (off2.2 - off1.2) - (off1.2 - (boundingBoxCells pattern).2.1) := by omega
  rw [hx, hy]

theorem coldStart_empty_db_uses_gosperGliderGun_Impl
    (decodeRle : String → Option CellGrid) (db : DatabaseState)
    (hempty : getAutosavedCellStates db = []) :
    let st := coldStartTemporalState decodeRle db
    st.seedCellState = gosperGliderGunCells ∧
    st.seedCellState.length = 36 ∧
    st.seedCellState.Nodup ∧
    boundingBoxCells st.seedCellState = (0, 0, 36, 9) ∧
    st.isRunning = false ∧
    st.metadataId = none := by
  dsimp only
  unfold coldStartTemporalState
  rw [hempty]
  exact ⟨rfl, gosperGliderGunCells_length, gosperGliderGunCells_nodup,
         gosperGliderGunCells_boundingBox, rfl, rfl⟩

theorem coldStart_autosave_roundtrip_Impl
    (encodeRle : CellGrid → String) (decodeRle : String → Option CellGrid)
    (hRoundTrip : ∀ cells, ∃ cells', decodeRle (encodeRle cells) = some cells' ∧
      cellSetEquivModOffset cells' cells)
    (db : DatabaseState) (pattern : CellGrid)
    (name description formatExtension : Option String)
    (generation : UInt64) (patternCollectionId : Option PatternCollectionIdModel) :
    let saved := upsertCellState db none name description formatExtension
      (some (encodeRle pattern)) none generation true patternCollectionId
    let cold := coldStartTemporalState decodeRle saved.2
    cold.isRunning = false ∧
    cold.metadataId = some saved.1 ∧
    cellSetEquivModOffset cold.seedCellState pattern := by
  dsimp only
  unfold coldStartTemporalState
  have hup := upsert_then_getAutosaved db name description formatExtension
    (some (encodeRle pattern)) none generation patternCollectionId
  rw [hup, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, Option.bind_some]
  rcases hRoundTrip pattern with ⟨cells', hdec, heq⟩
  rw [hdec]
  exact ⟨rfl, rfl, heq⟩

theorem resolvePanePhase_total_safety_Impl
    (retainedInitial : Option CellGrid) (retainedTemporal : Option ColdStartTemporalState) :
    (retainedInitial = none ∨ retainedTemporal = none →
      resolvePanePhase retainedInitial retainedTemporal = .loading) ∧
    (∀ init t, retainedInitial = some init → retainedTemporal = some t →
      resolvePanePhase retainedInitial retainedTemporal = .loaded t) := by
  constructor
  · intro h
    rcases h with rfl | rfl
    · rfl
    · cases retainedInitial <;> rfl
  · intro init t h1 h2
    rw [h1, h2]
    rfl

end ComposeLife.UiApp.AppSimulationE2EModel

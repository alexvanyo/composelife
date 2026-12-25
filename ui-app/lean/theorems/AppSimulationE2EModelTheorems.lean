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
import proofs.AppSimulationE2EModelProofs

namespace ComposeLife.UiApp.AppSimulationE2EModel

open ComposeLife.Algorithm.Model
open ComposeLife.UiCells.Model
open ComposeLife.UiApp.InteractiveUniverseModel
open Preferences.Model
open Database.Model

/-- Master theorem 1 (Universal Toggle Pattern Entry):
    For ANY finite pattern `pattern : CellGrid`, starting from an empty board and toggling each
    cell of `pattern` via `withCell` produces the exact characteristic grid `gridOfCells pattern`. -/
theorem togglePattern_enters_exact_grid (pattern : CellGrid) :
    gridOfCells (enterPatternByToggles [] pattern) = gridOfCells pattern :=
  togglePattern_enters_exact_grid_Impl pattern

/-- Master theorem 2 (Universal Pattern Entry & Conway Evolution):
    Entering ANY finite pattern `pattern : CellGrid` and stepping `k` times with
    `generationsPerStep = g` under ANY `AlgorithmTypeModel` (`hashLife`, `leanHashLife`,
    `flatLeanHashLife`, `naive`) obeying `AlgorithmStepperSound` produces the exact B3/S23
    mathematical evolution `conwayIterate (k * g) (gridOfCells pattern)`. -/
theorem universal_pattern_entry_and_simulation
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (pattern : CellGrid) (g k : Nat) :
    let entered := enterPatternByToggles [] pattern
    gridOfCells (stepSimulationN stepAlgo alg g k entered) =
      conwayIterate (k * g) (gridOfCells pattern) :=
  universal_pattern_entry_and_simulation_Impl stepAlgo hsound alg pattern g k

/-- Master theorem 3 (RLE Clipboard Paste Entry & Conway Evolution):
    Pasting ANY finite pattern deserialized modulo origin normalization (`cellSetEquivModOffset`,
    as discharged by `:algorithm`'s `RleRoundTripContract`) via `editingOnPaste` →
    `editingOnApplyPaste` and evolving `k` steps of `g` generations produces exact translated
    Conway evolution `translateGridFn dx dy (conwayIterate (k * g) (gridOfCells pattern))` and
    resets selection to `.noSelection`. -/
theorem rle_paste_entry_and_simulation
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
        translateGridFn dx dy (conwayIterate (k * g) (gridOfCells pattern)) :=
  rle_paste_entry_and_simulation_Impl stepAlgo hsound alg pattern deserPattern hequiv pasteOffset g k

/-- Master theorem 4 (Live Algorithm Hot-Swap Observational Equivalence):
    Switching `algorithmChoice` from ANY `a1 : AlgorithmTypeModel` to ANY `a2 : AlgorithmTypeModel`
    after `k1` steps and stepping `k2` more times produces the EXACT same cell grid
    `conwayIterate ((k1 + k2) * g) (gridOfCells pattern)` as never switching algorithms. -/
theorem algorithm_hotswap_observational_equivalence
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (a1 a2 : AlgorithmTypeModel) (pattern : CellGrid) (g k1 k2 : Nat) :
    let afterPhase1 := stepSimulationN stepAlgo a1 g k1 pattern
    let afterHotSwap := stepSimulationN stepAlgo a2 g k2 afterPhase1
    let withoutHotSwap := stepSimulationN stepAlgo a1 g (k1 + k2) pattern
    gridOfCells afterHotSwap = gridOfCells withoutHotSwap ∧
    gridOfCells afterHotSwap = conwayIterate ((k1 + k2) * g) (gridOfCells pattern) :=
  algorithm_hotswap_observational_equivalence_Impl stepAlgo hsound a1 a2 pattern g k1 k2

/-- Master theorem 5 (Copy / Cut / Paste Round-Trip):
    `onSelectAll` → `onCopy` leaves `board` untouched while capturing all live cells;
    `onSelectAll` → `onCut` clears the board and captures all live cells; pasting back at the
    original bounding-box origin restores `gridOfCells board` identically and resets selection. -/
theorem copy_cut_paste_roundtrip (board : CellGrid) (isRunning : Bool) :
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
    gridOfCells applyRes.2.board = gridOfCells board :=
  copy_cut_paste_roundtrip_Impl board isRunning

/-- Master theorem 6 (Paste Evolution Translation-Invariance):
    Evolving a pattern pasted at `off2` for `k` steps of `g` generations yields the exact spatial
    translation by `(off2 - off1)` of evolving the same pattern pasted at `off1`. -/
theorem paste_evolution_translation_invariance
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (pattern : CellGrid) (off1 off2 : Int × Int) (g k : Nat) :
    let pasteAt := fun off =>
      (editingOnApplyPaste (editingOnPaste
        { board := [], selection := .noSelection, isRunning := false, clipboard := some pattern } off)).2.board
    gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off2)) =
      translateGridFn (off2.1 - off1.1) (off2.2 - off1.2)
        (gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off1))) :=
  paste_evolution_translation_invariance_Impl stepAlgo hsound alg pattern off1 off2 g k

/-- Master theorem 7 (Cold-Start `gosperGliderGun` Fallback):
    When `:database`'s `getAutosavedCellStates db` is empty, `rememberCellUniversePaneState`
    initializes `TemporalGameOfLifeState` with `gosperGliderGunCells` (36 distinct live cells,
    bounding box `(0, 0, 36, 9)`, `isRunning = false`, `metadataId = none`). -/
theorem coldStart_empty_db_uses_gosperGliderGun
    (decodeRle : String → Option CellGrid) (db : DatabaseState)
    (hempty : getAutosavedCellStates db = []) :
    let st := coldStartTemporalState decodeRle db
    st.seedCellState = gosperGliderGunCells ∧
    st.seedCellState.length = 36 ∧
    st.seedCellState.Nodup ∧
    boundingBoxCells st.seedCellState = (0, 0, 36, 9) ∧
    st.isRunning = false ∧
    st.metadataId = none :=
  coldStart_empty_db_uses_gosperGliderGun_Impl decodeRle db hempty

/-- Master theorem 8 (Cold-Start `:database` Autosave Round-Trip):
    Persisting any finite `pattern : CellGrid` via `:database`'s `upsertCellState` (`wasAutosaved = true`)
    with an RLE round-trip codec ensures cold-start reloads that exact pattern modulo origin
    normalization with `isRunning = false` and `metadataId = some savedId`. -/
theorem coldStart_autosave_roundtrip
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
    cellSetEquivModOffset cold.seedCellState pattern :=
  coldStart_autosave_roundtrip_Impl encodeRle decodeRle hRoundTrip db pattern
    name description formatExtension generation patternCollectionId

/-- Master theorem 9 (Total `CellUniversePaneState` Lifecycle Phase Safety):
    `resolvePanePhase` cleanly distinguishes `.loading` (whenever either retained slot is `none`)
    from `.loaded t` (once both retained slots are populated). -/
theorem resolvePanePhase_total_safety
    (retainedInitial : Option CellGrid) (retainedTemporal : Option ColdStartTemporalState) :
    (retainedInitial = none ∨ retainedTemporal = none →
      resolvePanePhase retainedInitial retainedTemporal = .loading) ∧
    (∀ init t, retainedInitial = some init → retainedTemporal = some t →
      resolvePanePhase retainedInitial retainedTemporal = .loaded t) :=
  resolvePanePhase_total_safety_Impl retainedInitial retainedTemporal

end ComposeLife.UiApp.AppSimulationE2EModel

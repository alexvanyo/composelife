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

import models.ComposeLifeAppMasterModel
import proofs.ComposeLifeAppMasterModelProofs

namespace ComposeLife.UiApp.MasterModel

open ResourceState.Model
open Preferences.Model
open Navigation.Model
open ComposeLife.Algorithm.Model
open Database.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiCells.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.AppSettingsE2EModel
open ComposeLife.UiApp.AppSimulationE2EModel

/-- Whole-App Master Theorem 1 (Total Startup Phase Safety & Crossfade Key Bijection):
    `ComposeLifeAppUi` and `CellUniversePane` handle every `(ResourceState, Option CellGrid)`
    startup combination totally and deterministically, with `contentKey` bijection `{0, 1, 2}`,
    `clipUsingWindowShape = prefs.enableWindowShapeClipping`, and valid singleton root `[CellUniverse]`. -/
theorem startup_phase_total_safety
    (prefsRes : ResourceState LoadedPreferencesModel)
    (retainedInitial : Option CellGrid)
    (retainedTemporal : Option ColdStartTemporalState) :
    let summary := resolveWholeAppStartup prefsRes retainedInitial retainedTemporal
    (∀ t, prefsRes = .failure t →
      summary.appPhase = .errorLoadingPreferences ∧
      appPhaseContentKey summary.appPhase = 0 ∧
      summary.uiBranch = .emptyError) ∧
    (prefsRes = .loading →
      summary.appPhase = .loadingPreferences ∧
      appPhaseContentKey summary.appPhase = 2 ∧
      summary.uiBranch = .loadingIndicator) ∧
    (∀ prefs, prefsRes = .success prefs →
      summary.appPhase = .loadedPreferences prefs ⟨initialAppBackstack, initialCardsState⟩ ∧
      appPhaseContentKey summary.appPhase = 1 ∧
      summary.uiBranch = .drawnLoadedUi prefs prefs.enableWindowShapeClipping ∧
      FullBackValid ⟨initialAppBackstack, initialCardsState⟩ ∧
      initialAppBackstack.depth = 1 ∧
      initialAppBackstack.canNavigateBack = false) ∧
    ((retainedInitial = none ∨ retainedTemporal = none) → summary.panePhase = .loading) ∧
    (∀ cs t, retainedInitial = some cs → retainedTemporal = some t →
      summary.panePhase = .loaded t) :=
  startup_phase_total_safety_Impl prefsRes retainedInitial retainedTemporal

/-- Whole-App Master Theorem 2 (All-14 Settings Reachability, Persistence & Isolation):
    Every one of the 14 `SettingModel`s is reachable via Path A (`SeeMore -> Category`),
    Path B (`OpenInSettings`), and (for favorited quick-access settings) Path C (Inline ActionCard),
    persists updates with full field isolation and board non-interference, and cleanly returns to root. -/
theorem wholeApp_all_settings_reachable_isolated_and_persistent
    (s : SettingModel) (w : WindowMetrics)
    (prefs : LoadedPreferencesModel) (editing : UniverseEditingState)
    (u : SettingUpdate) :
    let st0 := initialWholeAppSettingsState prefs editing
    (∃ stA navRootA,
      runSeeMoreSettingsPath st0 s u = some stA ∧
      WholeAppSettingsValid stA ∧
      settingHostedOnPane stA w s ∧
      settingUpdateReadsBack prefs stA.prefs u ∧
      stA.editing = editing ∧
      pressBackN w (settingsDetailBackPressesToRoot w) stA.back.nav = some navRootA ∧
      navRootA.depth = 1 ∧
      navRootA.canNavigateBack = false) ∧
    (∃ stB navRootB,
      runOpenInSettingsPath st0 s u = some stB ∧
      WholeAppSettingsValid stB ∧
      settingHostedOnPane stB w s ∧
      settingUpdateReadsBack prefs stB.prefs u ∧
      stB.editing = editing ∧
      pressBackN w (settingsDetailBackPressesToRoot w) stB.back.nav = some navRootB ∧
      navRootB.depth = 1 ∧
      navRootB.canNavigateBack = false) ∧
    (∀ q : QuickAccessSettingModel,
      q ∈ prefs.quickAccessSettings →
      ∃ sQ stC,
        sQ.quickAccessSetting = some q ∧
        runInlineQuickAccessPath st0 u = some stC ∧
        WholeAppSettingsValid stC ∧
        settingHostedOnPane { stC with prefs := prefs } w sQ ∧
        settingUpdateReadsBack prefs stC.prefs u ∧
        stC.editing = editing ∧
        pressBackUntilExit (stepFiveLayerBack w) 3 stC.back = .exitApp) :=
  wholeApp_all_settings_reachable_isolated_and_persistent_Impl s w prefs editing u

/-- Whole-App Master Theorem 3 (Universal Pattern Entry, Conway Evolution & Algorithm Hot-Swap):
    For ANY finite Game of Life pattern `pattern : CellGrid`, ANY algorithms `a1, a2`, and ANY
    `g, k1, k2 : Nat`, entering `pattern` by toggles or RLE paste and simulating produces exact
    B3/S23 Conway evolution `conwayIterate ((k1 + k2) * g)`, invariant under live algorithm hot-swap. -/
theorem wholeApp_universal_pattern_entry_and_conway_simulation
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (a1 a2 : AlgorithmTypeModel) (pattern deserPattern : CellGrid)
    (hequiv : cellSetEquivModOffset deserPattern pattern)
    (pasteOffset : Int × Int) (g k1 k2 : Nat) :
    let entered := enterPatternByToggles [] pattern
    gridOfCells entered = gridOfCells pattern ∧
    gridOfCells (stepSimulationN stepAlgo a1 g (k1 + k2) entered) =
      conwayIterate ((k1 + k2) * g) (gridOfCells pattern) ∧
    gridOfCells (stepSimulationN stepAlgo a2 g k2 (stepSimulationN stepAlgo a1 g k1 entered)) =
      conwayIterate ((k1 + k2) * g) (gridOfCells pattern) ∧
    (let st0 : UniverseEditingState :=
       { board := [], selection := .noSelection, isRunning := false, clipboard := some deserPattern }
     let res := editingOnApplyPaste (editingOnPaste st0 pasteOffset)
     res.1 = true ∧
     res.2.selection = .noSelection ∧
     ∃ dx dy : Int,
       gridOfCells (stepSimulationN stepAlgo a1 g (k1 + k2) res.2.board) =
         translateGridFn dx dy (conwayIterate ((k1 + k2) * g) (gridOfCells pattern))) :=
  wholeApp_universal_pattern_entry_and_conway_simulation_Impl
    stepAlgo hsound a1 a2 pattern deserPattern hequiv pasteOffset g k1 k2

/-- Whole-App Master Theorem 4 (Clipboard Copy/Cut/Paste Round-Trip & Translation Invariance). -/
theorem wholeApp_clipboard_copy_cut_paste_and_translation_invariance
    (stepAlgo : AlgorithmTypeModel → CellGrid → Nat → CellGrid)
    (hsound : AlgorithmStepperSound stepAlgo)
    (alg : AlgorithmTypeModel) (board : CellGrid) (isRunning : Bool)
    (off1 off2 : Int × Int) (g k : Nat) :
    (let st0 : UniverseEditingState :=
       { board := board, selection := .noSelection, isRunning := isRunning, clipboard := none }
     let stSel := editingOnSelectAll st0
     let copyRes := editingOnCopy stSel
     let cutRes := editingOnCut stSel
     let bb := boundingBoxCells board
     let applyRes := editingOnApplyPaste (editingOnPaste cutRes.2 (bb.1, bb.2.1))
     copyRes.1 = true ∧
     copyRes.2.board = board ∧
     cutRes.1 = true ∧
     (∀ c, gridOfCells cutRes.2.board c = false) ∧
     applyRes.1 = true ∧
     applyRes.2.selection = .noSelection ∧
     gridOfCells applyRes.2.board = gridOfCells board) ∧
    (let pasteAt := fun off =>
       (editingOnApplyPaste (editingOnPaste
         { board := [], selection := .noSelection, isRunning := false, clipboard := some board } off)).2.board
     gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off2)) =
       translateGridFn (off2.1 - off1.1) (off2.2 - off1.2)
         (gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off1)))) :=
  wholeApp_clipboard_copy_cut_paste_and_translation_invariance_Impl
    stepAlgo hsound alg board isRunning off1 off2 g k

/-- Whole-App Master Theorem 5 (Cold-Start Autosave Round-Trip & 36-Cell Gosper Glider Gun Fallback). -/
theorem wholeApp_coldStart_autosave_and_gosperGliderGun_fallback
    (encodeRle : CellGrid → String) (decodeRle : String → Option CellGrid)
    (hRoundTrip : ∀ cells, ∃ cells', decodeRle (encodeRle cells) = some cells' ∧
      cellSetEquivModOffset cells' cells)
    (db : DatabaseState) (pattern : CellGrid)
    (name description formatExtension : Option String)
    (generation : UInt64) (patternCollectionId : Option PatternCollectionIdModel) :
    (let emptyCold := coldStartTemporalState decodeRle {}
     emptyCold.seedCellState = gosperGliderGunCells ∧
     emptyCold.seedCellState.length = 36 ∧
     emptyCold.isRunning = false ∧
     emptyCold.metadataId = none) ∧
    (let saved := upsertCellState db none name description formatExtension
       (some (encodeRle pattern)) none generation true patternCollectionId
     let cold := coldStartTemporalState decodeRle saved.2
     cold.isRunning = false ∧
     cold.metadataId = some saved.1 ∧
     cellSetEquivModOffset cold.seedCellState pattern) :=
  wholeApp_coldStart_autosave_and_gosperGliderGun_fallback_Impl
    encodeRle decodeRle hRoundTrip db pattern name description formatExtension generation patternCollectionId

/-- Whole-App Master Theorem 6 (Non-Empty Backstack Safety & Universal 5-Layer Bounded Exit):
    From ANY reachable navigation state and valid interactive card state, the backstack is never
    empty and repeated back presses ALWAYS exit via Layer 5 in `≤ nav.depth + 2` presses. -/
theorem wholeApp_backstack_never_empty_and_fiveLayer_bounded_exit
    (s : FullBackState) (w : WindowMetrics)
    (hreach : AppBackstackReachable s.nav) (hcards : CardsValid s.cards) :
    AppBackstackValid s.nav ∧
    s.nav.depth ≥ 1 ∧
    (∃ head, mapLookup s.nav.entryMap s.nav.currentEntryId = some head) ∧
    (∃ k ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp) ∧
    (∃ k ≤ s.nav.depth + 2,
      pressBackUntilExit (stepFiveLayerBackWithBackgroundPane w) k s = .exitApp) :=
  wholeApp_backstack_never_empty_and_fiveLayer_bounded_exit_Impl s w hreach hcards

/-- Whole-App Master Theorem 7 (Window-Resize Continuity, Pane Visibility & Bounded Exit). -/
theorem wholeApp_window_resize_preserves_pane_visibility_and_exit
    (s : FullBackState) (head : BackstackEntry AppNavDest) (w1 w2 : WindowMetrics)
    (hv : FullBackValid s)
    (hhead : mapLookup s.nav.entryMap s.nav.currentEntryId = some head) :
    (∃ ui1 ui2,
      projectCurrentUiDest w1 head = some ui1 ∧
      projectCurrentUiDest w2 head = some ui2 ∧
      ui1.hasVisiblePane = true ∧
      ui2.hasVisiblePane = true ∧
      ui1.activeSettingsCategory? = ui2.activeSettingsCategory?) ∧
    (∃ k1 ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w1) k1 s = .exitApp) ∧
    (∃ k2 ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w2) k2 s = .exitApp) :=
  wholeApp_window_resize_preserves_pane_visibility_and_exit_Impl s head w1 w2 hv hhead

/-- Whole-App Master Theorem 8 (Process-Death Navigation Serialization & Settings/Autosave Preservation). -/
theorem wholeApp_process_death_serialization_and_settings_preservation
    (d : AppNavDest) (prefs : LoadedPreferencesModel) (u : SettingUpdate)
    (encodeRle : CellGrid → String) (decodeRle : String → Option CellGrid)
    (hRoundTrip : ∀ cells, ∃ cells', decodeRle (encodeRle cells) = some cells' ∧
      cellSetEquivModOffset cells' cells)
    (db : DatabaseState) (cells : CellGrid) :
    appNavDestSurrogateRoundTrip d = d ∧
    settingUpdateReadsBack prefs (applySettingUpdate prefs u) u ∧
    (let saved := upsertCellState db none none none none (some (encodeRle cells)) none 0 true none
     let cold := coldStartTemporalState decodeRle saved.2
     cold.isRunning = false ∧
     cold.metadataId = some saved.1 ∧
     cellSetEquivModOffset cold.seedCellState cells) :=
  wholeApp_process_death_serialization_and_settings_preservation_Impl
    d prefs u encodeRle decodeRle hRoundTrip db cells

end ComposeLife.UiApp.MasterModel

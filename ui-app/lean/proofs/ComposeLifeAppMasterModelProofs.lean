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
import theorems.AppNavigationModelTheorems
import theorems.InteractiveUniverseModelTheorems
import theorems.AppSettingsE2EModelTheorems
import theorems.AppSimulationE2EModelTheorems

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

/-- Proof of Master Theorem 1 (Total Startup Phase Safety & Crossfade Key Bijection). -/
theorem startup_phase_total_safety_Impl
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
      summary.panePhase = .loaded t) := by
  dsimp only [resolveWholeAppStartup, resolveComposeLifeAppPhase, resolveAppUiBranch,
    appPhaseContentKey]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; subst ht; exact ⟨rfl, rfl, rfl⟩
  · intro hl; subst hl; exact ⟨rfl, rfl, rfl⟩
  · intro prefs hs; subst hs
    have hnav := initialAppBackstack_valid
    have hcards := initialCardsState_valid
    exact ⟨rfl, rfl, rfl, ⟨hnav.1, hcards⟩, hnav.2.1, hnav.2.2⟩
  · rintro (hn | hn)
    · subst hn; rfl
    · subst hn; cases retainedInitial <;> rfl
  · intro cs t h1 h2; subst h1; subst h2; rfl

/-- Proof of Master Theorem 2 (Unified All-14 Settings Reachability, Persistence & Isolation). -/
theorem wholeApp_all_settings_reachable_isolated_and_persistent_Impl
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
        pressBackUntilExit (stepFiveLayerBack w) 3 stC.back = .exitApp) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact all_14_settings_reachable_via_seeMore_and_persist s w prefs editing u
  · rcases all_14_settings_reachable_via_openInSettings_and_persist s w prefs editing u with
      ⟨stB, navRootB, hrun, hval, hhost, _, hrb, hed, hback, hdepth, hcan⟩
    exact ⟨stB, navRootB, hrun, hval, hhost, hrb, hed, hback, hdepth, hcan⟩
  · intro q hfav
    rcases favorited_quickAccess_reachable_inline_and_persist q w prefs editing u hfav with
      ⟨sQ, stC, hsq, _, hrun, hval, _, hhost, hrb, hed, _, hexit⟩
    exact ⟨sQ, stC, hsq, hrun, hval, hhost, hrb, hed, hexit⟩

/-- Proof of Master Theorem 3 (Universal Pattern Entry, Conway Evolution & Algorithm Hot-Swap). -/
theorem wholeApp_universal_pattern_entry_and_conway_simulation_Impl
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
         translateGridFn dx dy (conwayIterate ((k1 + k2) * g) (gridOfCells pattern))) := by
  dsimp only
  have htok := togglePattern_enters_exact_grid pattern
  have huniv := universal_pattern_entry_and_simulation stepAlgo hsound a1 pattern g (k1 + k2)
  have hswap := algorithm_hotswap_observational_equivalence stepAlgo hsound a1 a2
    (enterPatternByToggles [] pattern) g k1 k2
  have hrle := rle_paste_entry_and_simulation stepAlgo hsound a1 pattern deserPattern
    hequiv pasteOffset g (k1 + k2)
  refine ⟨htok, huniv, ?_, hrle⟩
  rw [hswap.2, htok]

/-- Proof of Master Theorem 4 (Clipboard Copy/Cut/Paste Round-Trip & Translation Invariance). -/
theorem wholeApp_clipboard_copy_cut_paste_and_translation_invariance_Impl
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
         (gridOfCells (stepSimulationN stepAlgo alg g k (pasteAt off1)))) := by
  have hcc := copy_cut_paste_roundtrip board isRunning
  have htr := paste_evolution_translation_invariance stepAlgo hsound alg board off1 off2 g k
  exact ⟨⟨hcc.1, hcc.2.1, hcc.2.2.2.1, hcc.2.2.2.2.2.1, hcc.2.2.2.2.2.2.1,
          hcc.2.2.2.2.2.2.2.1, hcc.2.2.2.2.2.2.2.2⟩, htr⟩

/-- Proof of Master Theorem 5 (Cold-Start Autosave Round-Trip & Gosper Glider Gun Fallback). -/
theorem wholeApp_coldStart_autosave_and_gosperGliderGun_fallback_Impl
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
     cellSetEquivModOffset cold.seedCellState pattern) := by
  have hempty := coldStart_empty_db_uses_gosperGliderGun decodeRle {} rfl
  have hauto := coldStart_autosave_roundtrip encodeRle decodeRle hRoundTrip db pattern
    name description formatExtension generation patternCollectionId
  exact ⟨⟨hempty.1, hempty.2.1, hempty.2.2.2.2.1, hempty.2.2.2.2.2⟩, hauto⟩

/-- Proof of Master Theorem 6 (Non-Empty Backstack Safety & Universal 5-Layer Bounded Exit). -/
theorem wholeApp_backstack_never_empty_and_fiveLayer_bounded_exit_Impl
    (s : FullBackState) (w : WindowMetrics)
    (hreach : AppBackstackReachable s.nav) (hcards : CardsValid s.cards) :
    AppBackstackValid s.nav ∧
    s.nav.depth ≥ 1 ∧
    (∃ head, mapLookup s.nav.entryMap s.nav.currentEntryId = some head) ∧
    (∃ k ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w) k s = .exitApp) ∧
    (∃ k ≤ s.nav.depth + 2,
      pressBackUntilExit (stepFiveLayerBackWithBackgroundPane w) k s = .exitApp) := by
  have hnav := reachable_appBackstack_valid s.nav hreach
  have hne := reachable_never_empty s.nav hreach
  have hv : FullBackValid s := ⟨hnav, hcards⟩
  exact ⟨hnav, hne.1, hne.2,
         universal_fiveLayerBack_exits_bounded s w hv,
         universal_fiveLayerBackWithBackgroundPane_exits_bounded s w hv⟩

/-- Proof of Master Theorem 7 (Window-Resize Continuity, Pane Visibility & Bounded Exit). -/
theorem wholeApp_window_resize_preserves_pane_visibility_and_exit_Impl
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
    (∃ k2 ≤ s.nav.depth + 2, pressBackUntilExit (stepFiveLayerBack w2) k2 s = .exitApp) := by
  exact ⟨window_resize_continuity s.nav head w1 w2 hv.navValid hhead,
         universal_fiveLayerBack_exits_bounded s w1 hv,
         universal_fiveLayerBack_exits_bounded s w2 hv⟩

/-- Proof of Master Theorem 8 (Process-Death Navigation Serialization & Settings Preservation). -/
theorem wholeApp_process_death_serialization_and_settings_preservation_Impl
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
     cellSetEquivModOffset cold.seedCellState cells) := by
  have hdest : appNavDestSurrogateRoundTrip d = d := by
    cases d <;> rfl
  have hupd :=
    (settingUpdate_isolates_board_and_navigation
      (initialWholeAppSettingsState prefs
        { board := cells, selection := .noSelection, isRunning := false, clipboard := none }) u)
  rcases hupd with ⟨st', hstep, _, _, hrb⟩
  have hprefsEq : st'.prefs = applySettingUpdate prefs u := by
    simp only [stepWholeAppSettings, initialWholeAppSettingsState, Option.some.injEq] at hstep
    rw [← hstep]
  rw [hprefsEq] at hrb
  have hauto := coldStart_autosave_roundtrip encodeRle decodeRle hRoundTrip db cells
    none none none 0 none
  exact ⟨hdest, hrb, hauto⟩

end ComposeLife.UiApp.MasterModel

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

import ComposeJvmSemantics
import models.InfoItemUiModel
import models.ActionCardNavigationBarUiModel
import theorems.AppNavigationModelTheorems
import theorems.InteractiveUniverseModelTheorems
import theorems.AppSettingsE2EModelTheorems
import theorems.AppSimulationE2EModelTheorems
import theorems.ComposeLifeAppMasterTheorems

namespace UiApp.Mutations
open UiApp.InfoItemUiModel
open UiApp.ActionCardNavigationBarUiModel
open ComposeJvm

/-- Model mutation: emitting a `Checkbox` when not editing violates `infoItemTrailing_checkbox_iff_editing`. -/
theorem mutation_checkbox_when_not_editing_detectable :
    UiNode.existsNode (fun | .checkbox _ _ _ => true | _ => false)
      (infoItemTrailingUi false true) = false := rfl

/-- Model mutation: omitting `semantics(mergeDescendants = true)` violates `infoItemBox_always_merges_semantics`. -/
theorem mutation_missing_merge_semantics_detectable :
    UiNode.existsNode
      (fun | .layout "Box" mods _ => mods.contains (.semantics true) | _ => false)
      [.layout "Box" [] []] = false := rfl

/-- Model mutation: hiding `InfoItem` (`isEditing = false, isChecked = false`) must emit zero child nodes inside
    `AnimatedVisibility`; emitting children when hidden is detectable. -/
theorem mutation_infoItem_hidden_children_detectable (label : String) :
    infoItemUi false false label ≠ [.animatedVisibility false [] (infoItemBoxUi false false label)] := by
  intro h
  simp [infoItemUi, infoItemBoxUi] at h

/-- Model mutation: selecting two navigation tabs at once violates mutual exclusion (`countNodes = 1`). -/
theorem mutation_navBar_two_selected_detectable :
    UiNode.countNodes (fun | .navigationBarItem true _ _ _ _ => true | _ => false)
      [.navigationBar 0xFF10101000000000 []
        [.navigationBarItem true "s" [] [.text "Speed" []] [],
         .navigationBarItem true "e" [] [.text "Edit" []] [],
         .navigationBarItem false "st" [] [.text "Settings" []] []]] ≠ 1 := by
  decide

/-- Bytecode mutation: swapping `isChecked` toggle polarity (`iconst 0`/`iconst 1`) in `InfoItem$lambda$0$0$0`
    is detected by the JVM interpreter. -/
theorem mutation_infoItem_toggle_bytecode_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Bool) :=
      mkComposeHooks
        (userInvokeVirtual := fun st cls method _ args =>
          match cls, method, args with
          | "InfoContent", "isChecked", [.ext (.user ())] =>
            some (some (.i32 (if st.heap.user then 1 else 0)), st.jvmHeap, st.heap)
          | "InfoContent", "setChecked", [.ext (.user ()), b] =>
            (extractBool? b).map fun bv =>
              (none, st.jvmHeap, { st.heap with user := bv })
          | _, _, _ => none)
    let goodProg : List Jvm.JvmInstr :=
      [.aload 0, .aload 0, .invokevirtual "InfoContent" "isChecked" "()Z",
       .ifne 6, .iconst 1, .goto 7, .iconst 0,
       .invokevirtual "InfoContent" "setChecked" "(Z)V", .vreturn]
    let buggyProg : List Jvm.JvmInstr :=
      [.aload 0, .aload 0, .invokevirtual "InfoContent" "isChecked" "()Z",
       .ifne 6, .iconst 0, .goto 7, .iconst 1,
       .invokevirtual "InfoContent" "setChecked" "(Z)V", .vreturn]
    let init := initComposeState [(0, .ext (.user ()))] { user := false }
    (Jvm.runJvmRes hooks 20 goodProg init).map (fun r => r.2.heap.user) ≠
      (Jvm.runJvmRes hooks 20 buggyProg init).map (fun r => r.2.heap.user) := by
  decide

/-- Bytecode mutation: swapping `onSpeedClicked$default` with `onEditClicked$default` in a tab click lambda
    is detected by the JVM interpreter. -/
theorem mutation_navBar_click_dispatch_bytecode_detectable :
    let hooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit (Option ActionCardTab)) :=
      mkComposeHooks
        (userInvokeStatic := fun st cls method _ _ =>
          match cls, method with
          | "ActionCardState", "onSpeedClicked$default" =>
            some (none, st.jvmHeap, { st.heap with user := some .speed })
          | "ActionCardState", "onEditClicked$default" =>
            some (none, st.jvmHeap, { st.heap with user := some .edit })
          | _, _ => none)
    let speedProg : List Jvm.JvmInstr :=
      [.invokestatic "ActionCardState" "onSpeedClicked$default" "()V", .vreturn]
    let buggyEditProg : List Jvm.JvmInstr :=
      [.invokestatic "ActionCardState" "onEditClicked$default" "()V", .vreturn]
    let init := initComposeState [] { user := (none : Option ActionCardTab) }
    (Jvm.runJvmRes hooks 10 speedProg init).map (fun r => r.2.heap.user) ≠
      (Jvm.runJvmRes hooks 10 buggyEditProg init).map (fun r => r.2.heap.user) := by
  decide

/-- Hook mutation: failing closed (`none`) when a child composable lambda fails vs silently dropping children (`[]`)
    is distinguishable. -/
theorem mutation_child_lambda_fail_closed_detectable :
    let failClosedHooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks (invokeComposableLambda := fun _ _ _ _ _ => none)
    let silentDropHooks : Jvm.JvmHooks (ComposeExt Unit) (ComposeHeap Unit Unit) :=
      mkComposeHooks (invokeComposableLambda := fun _ _ _ jh hp => some (jh, hp))
    let prog : List Jvm.JvmInstr :=
      [.aload 0, .aload 1, .iconst 0,
       .invokeinterface "kotlin/jvm/functions/Function2" "invoke"
         "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;", .areturn]
    let init := initComposeState [(0, .ext (.lambda "badChild" 0 2)), (1, .ext .composer)]
      { lambdas := [(0, ("badChild", []))], nextLambdaId := 1, user := () }
    (Jvm.runJvmRes failClosedHooks 10 prog init).isSome ≠
      (Jvm.runJvmRes silentDropHooks 10 prog init).isSome := by
  decide

/-! ### Top-Level App Navigation Non-Vacuity Witnesses & Mutants -/

section AppNavigationMutations
open Navigation.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiSettings.Model

/-- Non-vacuity witness: `initialAppBackstack` satisfies `AppBackstackValid` and `AppBackstackReachable`,
    and stepping via `onSeeMoreSettings` reaches a valid state where both `canNavigateBack = true`
    and `actionEnabled _ (.onSettingsCategoryClicked .visual)` hold simultaneously. -/
theorem nonvacuity_appNav_hypotheses_satisfiable :
    ∃ s head,
      AppBackstackReachable s ∧
      AppBackstackValid s ∧
      s.canNavigateBack = true ∧
      mapLookup s.entryMap s.currentEntryId = some head ∧
      actionEnabled s (.onSettingsCategoryClicked .visual) := by
  let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
  let listE : BackstackEntry AppNavDest := .node (.fullscreenSettingsList .algorithm 2) rootE 1
  let s1 : AppBackstackState := {
    entryMap := [(1, listE), (0, rootE)]
    currentEntryId := 1
    nextFreshId := 3
  }
  have hstep : stepAppNav initialAppBackstack .onSeeMoreSettings = some s1 := rfl
  have hreach : AppBackstackReachable s1 :=
    AppBackstackReachable.step (act := .onSeeMoreSettings) AppBackstackReachable.init trivial hstep
  have hvalid : AppBackstackValid s1 := reachable_appBackstack_valid s1 hreach
  have hen : actionEnabled s1 (.onSettingsCategoryClicked .visual) :=
    ⟨listE, rfl, listE, mem_toChain_self listE, .algorithm, 2, rfl⟩
  exact ⟨s1, listE, hreach, hvalid, rfl, rfl, hen⟩

/-- Mutant 1 (buggy unconditional double-pop on back press): a buggy `onBackPressed` that pops twice
    whenever `canNavigateBack = true` crashes (`none`) on a valid depth-2 backstack (hitting
    `popLastEntry` on the root), violating `onBackPressed_strictly_decreases_depth`. -/
def buggyDoublePopOnBack (s : AppBackstackState) : Option AppBackstackState :=
  if s.canNavigateBack then
    match popBackstackModel s.entryMap s.currentEntryId with
    | .error _ => none
    | .ok m1 cur1 =>
      match popBackstackModel m1 cur1 with
      | .error _ => none
      | .ok m2 cur2 => some { entryMap := m2, currentEntryId := cur2, nextFreshId := s.nextFreshId }
  else
    some s

theorem mutation_buggy_double_pop_on_root_detectable :
    ∃ s, AppBackstackValid s ∧ s.canNavigateBack = true ∧ buggyDoublePopOnBack s = none := by
  let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
  let infoE : BackstackEntry AppNavDest := .node (.deserializationInfo 0) rootE 1
  let s1 : AppBackstackState := {
    entryMap := [(1, infoE), (0, rootE)]
    currentEntryId := 1
    nextFreshId := 2
  }
  have hstep : stepAppNav initialAppBackstack (.onViewDeserializationInfo 0) = some s1 := rfl
  have hreach : AppBackstackReachable s1 :=
    AppBackstackReachable.step (act := .onViewDeserializationInfo 0) AppBackstackReachable.init trivial hstep
  exact ⟨s1, reachable_appBackstack_valid s1 hreach, rfl, rfl⟩

/-- Mutant 2 (buggy `isListVisible` using `&&` instead of `||`): on a compact screen with no detail
    present, both list and detail panes become hidden (`hasVisiblePane = false`), violating
    `settings_visibility_breakpoints` and `toUiNav_never_crashes_and_pane_visible`. -/
def buggySettingsIsListVisible (w : WindowMetrics) (isDetailPresent : Bool) : Bool :=
  !isDetailPresent && w.widthAtLeastMedium

theorem mutation_buggy_isListVisible_hides_both_panes_detectable :
    let compactW : WindowMetrics :=
      { widthAtLeastMedium := false, heightAtLeastMedium := false, widthAtLeast1200 := false }
    let buggyUi : AppUiNavDest :=
      .fullscreenSettingsList .algorithm
        (buggySettingsIsListVisible compactW false)
        (settingsIsDetailVisible compactW false)
        (settingsIsDialog compactW)
    (buggySettingsIsListVisible compactW false || settingsIsDetailVisible compactW false) = false ∧
    buggyUi.hasVisiblePane = false := by
  decide +kernel

/-- Mutant 3 (buggy orphaned `FullscreenSettingsDetail` pushed directly onto `CellUniverse` without a
    `FullscreenSettingsList` predecessor): `projectCurrentUiDest` crashes (`none`), violating
    `toUiNav_never_crashes_and_pane_visible`. -/
theorem mutation_orphaned_settings_detail_crashes_projection :
    let compactW : WindowMetrics :=
      { widthAtLeastMedium := false, heightAtLeastMedium := false, widthAtLeast1200 := false }
    let buggyHead : BackstackEntry AppNavDest :=
      .node (.fullscreenSettingsDetail .algorithm none) (.root .cellUniverse 0) 1
    projectCurrentUiDest compactW buggyHead = none := rfl

end AppNavigationMutations

/-! ### Interactive Universe & 5-Layer Back-Handler Non-Vacuity Witnesses & Mutants -/

section InteractiveUniverseMutations
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiCells.Model
open ComposeLife.Algorithm.Model

/-- Non-vacuity witness: a valid `FullBackState` with `nav.depth = 2`, expanded ActionCard on `Edit`
    has `backRank = 3`, satisfies `FullBackValid`, and exits via `stepFiveLayerBack` in 4 presses. -/
theorem nonvacuity_fiveLayerBack_valid_and_exits :
    ∃ s,
      FullBackValid s ∧
      backRank s = 3 ∧
      pressBackUntilExit (stepFiveLayerBack ⟨false, false, false⟩) 4 s = .exitApp := by
  let rootE : Navigation.Model.BackstackEntry AppNavDest := .root .cellUniverse 0
  let infoE : Navigation.Model.BackstackEntry AppNavDest := .node (.deserializationInfo 0) rootE 1
  let nav1 : AppBackstackState := {
    entryMap := [(1, infoE), (0, rootE)]
    currentEntryId := 1
    nextFreshId := 2
  }
  have hnav : AppBackstackValid nav1 :=
    reachable_appBackstack_valid nav1
      (AppBackstackReachable.step (act := .onViewDeserializationInfo 0) AppBackstackReachable.init trivial rfl)
  let c1 : InteractiveCardsState :=
    stepCardAction (stepCardAction initialCardsState (.expandAction true)) (.selectTab .edit)
  have hc1 : CardsValid c1 :=
    stepCardAction_preserves_valid _ (.selectTab .edit)
      (stepCardAction_preserves_valid _ (.expandAction true) initialCardsState_valid)
  exact ⟨⟨nav1, c1⟩, ⟨hnav, hc1⟩, rfl, rfl⟩

/-- Mutant 1 (buggy `actionCardCanNavigateBack` missing `inlineTab != .speed` guard):
    allows calling `inlineOnBackPressed` on `.speed`, crashing (`none`) and violating
    `inline_back_never_errors_when_enabled`. -/
def buggyActionCardCanNavigateBack (c : InteractiveCardsState) : Bool :=
  c.isActionCardTopCard && c.isActionCardExpanded

theorem mutation_buggy_inline_back_on_speed_crashes :
    let c := setIsActionCardExpanded initialCardsState true
    CardsValid c ∧ buggyActionCardCanNavigateBack c = true ∧ inlineOnBackPressed c = none :=
  ⟨stepCardAction_preserves_valid _ (.expandAction true) initialCardsState_valid, rfl, rfl⟩

/-- Mutant 2 (buggy `setIsInfoCardExpanded` failing to collapse the ActionCard):
    violates card mutual exclusion (`¬CardsValid`). -/
def buggySetIsInfoCardExpanded (c : InteractiveCardsState) (value : Bool) : InteractiveCardsState :=
  { c with isInfoCardExpanded := value }

theorem mutation_buggy_card_expansion_breaks_mutex :
    ¬CardsValid (buggySetIsInfoCardExpanded (setIsActionCardExpanded initialCardsState true) true) := by
  intro hv
  exact hv.mutex ⟨rfl, rfl⟩

/-- Mutant 3 (buggy `onKeyEvent` handling `Key.C` without checking `isCtrlPressed`):
    violates `unhandled_key_noninterference`. -/
def buggyHandleKeyEventNoCtrlCheck (st : UniverseEditingState) (ev : KeyEventModel) :
    Bool × UniverseEditingState :=
  if ev.isKeyDown && ev.key == .keyC then editingOnCopy st else (false, st)

theorem mutation_buggy_keyC_without_ctrl_interferes :
    let st : UniverseEditingState :=
      { board := [(0, 0)], selection := .fixedSelectingBox (0, 0) 1 1, isRunning := false, clipboard := none }
    let ev : KeyEventModel := ⟨true, .keyC, false⟩
    isUnhandledKeyEvent ev = true ∧
    buggyHandleKeyEventNoCtrlCheck st ev ≠ handleKeyEvent st ev (0, 0) := by
  decide +kernel

end InteractiveUniverseMutations

/-! ### Whole-App Settings Reachability & Isolation Non-Vacuity Witnesses & Mutants -/

section AppSettingsE2EMutations
open Preferences.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.AppSettingsE2EModel

/-- Non-vacuity witness: starting from root `[CellUniverse]` with a non-empty cell board,
    opening `.darkThemeConfig` via Path A (`runSeeMoreSettingsPath`) updates `darkThemeConfig` to
    `.dark`, leaves `algorithmChoice` and `board` untouched, and satisfies `WholeAppSettingsValid`. -/
theorem nonvacuity_appSettingsE2E_seeMore_persists :
    let initEditing : UniverseEditingState :=
      { board := [(0, 0), (1, 0)], selection := .noSelection, isRunning := false, clipboard := none }
    let initPrefs : LoadedPreferencesModel := {}
    let st0 := initialWholeAppSettingsState initPrefs initEditing
    ∃ st',
      runSeeMoreSettingsPath st0 .darkThemeConfig (.darkThemeConfig .dark) = some st' ∧
      WholeAppSettingsValid st' ∧
      st'.prefs.darkThemeConfig = .dark ∧
      st'.prefs.algorithmChoice = initPrefs.algorithmChoice ∧
      st'.editing.board = [(0, 0), (1, 0)] := by
  let initEditing : UniverseEditingState :=
    { board := [(0, 0), (1, 0)], selection := .noSelection, isRunning := false, clipboard := none }
  let initPrefs : LoadedPreferencesModel := {}
  rcases all_14_settings_reachable_via_seeMore_and_persist
      .darkThemeConfig ⟨false, false, false⟩ initPrefs initEditing (.darkThemeConfig .dark) with
    ⟨st', _, hrun, hval, _, hrb, hed, _, _, _⟩
  refine ⟨st', hrun, hval, hrb.1, ?_, by rw [hed]⟩
  rw [hrb.2]

/-- Mutant 1 (buggy `applySettingUpdate` that drops the update and returns `p` unchanged):
    violates `settingUpdateReadsBack` on `.darkThemeConfig .dark`. -/
def buggyNoOpSettingUpdate (p : LoadedPreferencesModel) (_ : SettingUpdate) :
    LoadedPreferencesModel :=
  p

theorem mutation_buggy_noop_setting_update_detectable :
    let p : LoadedPreferencesModel := {}
    ¬settingUpdateReadsBack p (buggyNoOpSettingUpdate p (.darkThemeConfig .dark))
      (.darkThemeConfig .dark) := by
  dsimp only [buggyNoOpSettingUpdate, settingUpdateReadsBack]
  rintro ⟨hdark, _⟩
  exact absurd hdark (by decide)

/-- Mutant 2 (buggy `stepWholeAppSettings` that clears `editing.board` when updating a setting):
    violates `settingUpdate_isolates_board_and_navigation`. -/
def buggySettingUpdateClearsBoard (st : WholeAppSettingsState) (u : SettingUpdate) :
    WholeAppSettingsState :=
  { st with
    prefs := applySettingUpdate st.prefs u
    editing := { st.editing with board := [] } }

theorem mutation_buggy_setting_clears_board_detectable :
    let st := initialWholeAppSettingsState {}
      { board := [(0, 0)], selection := .noSelection, isRunning := false, clipboard := none }
    (buggySettingUpdateClearsBoard st (.disableAGSL true)).editing ≠ st.editing := by
  decide +kernel

end AppSettingsE2EMutations

/-! ### Whole-App Simulation, Pattern Entry & Cold-Start Autosave Non-Vacuity & Mutants -/

section AppSimulationE2EMutations
open ComposeLife.Algorithm.Model
open Preferences.Model
open Database.Model
open ComposeLife.UiApp.AppSimulationE2EModel

/-- Non-vacuity witness: a blinker pattern `[(0, 1), (1, 1), (2, 1)]` entered via toggles onto an
    empty board evolves in 1 Conway generation to the vertical blinker `[(1, 0), (1, 1), (1, 2)]`,
    and cold-start on an empty database yields the 36-cell `gosperGliderGunCells`. -/
theorem nonvacuity_blinker_toggle_and_coldstart_gun :
    let blinkerH : CellGrid := [(0, 1), (1, 1), (2, 1)]
    let entered := enterPatternByToggles [] blinkerH
    gridOfCells entered (1, 1) = true ∧
    conwayIterate 1 (gridOfCells entered) (1, 0) = true ∧
    conwayIterate 1 (gridOfCells entered) (0, 1) = false ∧
    (coldStartTemporalState (fun _ => none) {}).seedCellState.length = 36 := by
  decide +kernel

/-- Mutant 1 (buggy stepper that ignores `generationsPerStep` and leaves the board unchanged):
    violates `AlgorithmStepperSound` on a blinker after 1 generation. -/
def buggyIdentityStepper (_alg : AlgorithmTypeModel) (board : CellGrid) (_g : Nat) : CellGrid :=
  board

theorem mutation_buggy_identity_stepper_detectable :
    ¬AlgorithmStepperSound buggyIdentityStepper := by
  intro h
  have h1 := congrFun (h .hashLife [(0, 1), (1, 1), (2, 1)] 1) (1, 0)
  exact absurd h1 (by decide)

/-- Mutant 2 (buggy cold-start that returns empty `[]` instead of `gosperGliderGunCells` when the
    database has no autosave): violates `coldStart_empty_db_uses_gosperGliderGun`. -/
def buggyColdStartEmptyFallback (db : DatabaseState) : ColdStartTemporalState :=
  match (getAutosavedCellStates db).reverse with
  | _ :: _ => { seedCellState := gosperGliderGunCells, isRunning := false, metadataId := none }
  | [] => { seedCellState := [], isRunning := false, metadataId := none }

theorem mutation_buggy_coldstart_empty_fallback_detectable :
    (buggyColdStartEmptyFallback {}).seedCellState ≠
      (coldStartTemporalState (fun _ => none) {}).seedCellState := by
  decide +kernel

end AppSimulationE2EMutations

/-! ### Unified Whole-App Master Non-Vacuity & Mutants -/

section MasterModelMutations
open ResourceState.Model
open Preferences.Model
open ComposeLife.UiApp.MasterModel

/-- Non-vacuity witness: `resolveWholeAppStartup (.success {}) (some [(0, 0)])` enters
    `loadedPreferences` with `contentKey = 1`, `drawnLoadedUi`, and `loadedCellState [(0, 0)]`. -/
theorem nonvacuity_wholeApp_startup_loaded :
    let t : ComposeLife.UiApp.AppSimulationE2EModel.ColdStartTemporalState :=
      { seedCellState := [(0, 0)], isRunning := false, metadataId := none }
    let s := resolveWholeAppStartup (.success {}) (some [(0, 0)]) (some t)
    appPhaseContentKey s.appPhase = 1 ∧
    s.uiBranch = .drawnLoadedUi {} ({} : LoadedPreferencesModel).enableWindowShapeClipping ∧
    s.panePhase = .loaded t := by
  decide +kernel

/-- Mutant: buggy Crossfade `contentKey` collapsing `ErrorLoadingPreferences` and
    `LoadingPreferences` onto key `0` breaks the `{0, 1, 2}` bijection. -/
def buggyAppPhaseContentKey : ComposeLifeAppPhase → Nat
  | .errorLoadingPreferences => 0
  | .loadedPreferences _ _ => 1
  | .loadingPreferences => 0

theorem mutation_buggy_contentKey_collides :
    buggyAppPhaseContentKey .loadingPreferences ≠ appPhaseContentKey .loadingPreferences := by
  decide +kernel

end MasterModelMutations

end UiApp.Mutations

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

import models.AppSettingsE2EModel
import theorems.AppNavigationModelTheorems
import theorems.InteractiveUniverseModelTheorems

namespace ComposeLife.UiApp.AppSettingsE2EModel

open Navigation.Model
open Preferences.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiSettings.Contract
open ComposeLife.Preferences.Contract
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel
open ComposeLife.UiApp.AppSettingsE2EModel

private theorem mem_eraseDups_iff {α : Type} [BEq α] [LawfulBEq α] (a : α) (xs : List α) :
    a ∈ xs.eraseDups ↔ a ∈ xs := by
  have h : ∀ (l acc : List α),
      a ∈ List.eraseDupsBy.loop (· == ·) l acc ↔ a ∈ l ∨ a ∈ acc := by
    intro l
    induction l with
    | nil =>
      intro acc
      simp [List.eraseDupsBy.loop]
    | cons x tl ih =>
      intro acc
      simp only [List.eraseDupsBy.loop]
      cases hmem : acc.any (fun y => x == y) with
      | true =>
        rw [ih]
        have hxacc : x ∈ acc := by
          obtain ⟨y, hy, hxy⟩ := List.any_eq_true.mp hmem
          exact (beq_iff_eq.mp hxy) ▸ hy
        constructor
        · rintro (htl | hacc)
          · exact Or.inl (List.mem_cons_of_mem x htl)
          · exact Or.inr hacc
        · rintro (hcons | hacc)
          · rcases List.mem_cons.mp hcons with rfl | htl
            · exact Or.inr hxacc
            · exact Or.inl htl
          · exact Or.inr hacc
      | false =>
        rw [ih]
        constructor
        · rintro (htl | hacc)
          · exact Or.inl (List.mem_cons_of_mem x htl)
          · rcases List.mem_cons.mp hacc with rfl | hacc'
            · exact Or.inl (List.mem_cons_self ..)
            · exact Or.inr hacc'
        · rintro (hcons | hacc)
          · rcases List.mem_cons.mp hcons with rfl | htl
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl htl
          · exact Or.inr (List.mem_cons_of_mem x hacc)
  simpa [List.eraseDups, List.eraseDupsBy] using h xs []

theorem mem_updateQuickAccessModelList_true (xs : List QuickAccessSettingModel)
    (q : QuickAccessSettingModel) :
    q ∈ updateQuickAccessModelList xs true q := by
  simp only [updateQuickAccessModelList, ↓reduceIte]
  by_cases hc : xs.eraseDups.contains q
  · simp only [hc, ↓reduceIte]
    exact List.contains_iff_mem.mp hc
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_cons_self ..)

theorem mem_updateQuickAccessModelList_false (xs : List QuickAccessSettingModel)
    (q : QuickAccessSettingModel) :
    q ∉ updateQuickAccessModelList xs false q := by
  simp only [updateQuickAccessModelList, Bool.false_eq_true, ↓reduceIte]
  intro hmem
  have hf := (List.mem_filter.mp hmem).2
  simp at hf

theorem mem_updateQuickAccessModelList_other (xs : List QuickAccessSettingModel)
    (inc : Bool) (q q' : QuickAccessSettingModel) (hne : q' ≠ q) :
    q' ∈ updateQuickAccessModelList xs inc q ↔ q' ∈ xs := by
  cases inc with
  | true =>
    simp only [updateQuickAccessModelList, ↓reduceIte]
    by_cases hc : xs.eraseDups.contains q
    · simp only [hc, ↓reduceIte]
      exact mem_eraseDups_iff q' xs
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [List.mem_append, List.mem_singleton, mem_eraseDups_iff]
      constructor
      · rintro (h | rfl)
        · exact h
        · exact absurd rfl hne
      · intro h
        exact Or.inl h
  | false =>
    simp only [updateQuickAccessModelList, Bool.false_eq_true, ↓reduceIte]
    rw [List.mem_filter, mem_eraseDups_iff]
    have hne_b : (q' != q) = true := by
      simp [bne, hne]
    simp [hne_b]

theorem wholeAppSettings_initial_valid_Impl (prefs : LoadedPreferencesModel)
    (editing : UniverseEditingState) :
    WholeAppSettingsValid (initialWholeAppSettingsState prefs editing) :=
  ⟨initialAppBackstack_valid.1, initialCardsState_valid⟩

theorem wholeAppSettings_step_preserves_valid_Impl (st st' : WholeAppSettingsState)
    (act : WholeAppSettingsAction)
    (hv : WholeAppSettingsValid st)
    (hen : wholeAppSettingsActionEnabled st act)
    (hstep : stepWholeAppSettings st act = some st') :
    WholeAppSettingsValid st' := by
  cases act with
  | navAct a =>
    simp only [stepWholeAppSettings, Option.map_eq_some_iff] at hstep
    rcases hstep with ⟨nav', hnav, rfl⟩
    rcases stepAppNav_preserves_valid st.back.nav a hv.navValid hen with ⟨nav'', hstep'', hv''⟩
    rw [hstep''] at hnav
    cases hnav
    exact ⟨hv'', hv.cardsValid⟩
  | cardAct a =>
    simp only [stepWholeAppSettings, Option.some.injEq] at hstep
    subst hstep
    exact ⟨hv.navValid, stepCardAction_preserves_valid st.back.cards a hv.cardsValid⟩
  | updateSetting u =>
    simp only [stepWholeAppSettings, Option.some.injEq] at hstep
    subst hstep
    exact hv

theorem settingUpdate_isolates_board_and_navigation_Impl
    (st : WholeAppSettingsState) (u : SettingUpdate) :
    ∃ st',
      stepWholeAppSettings st (.updateSetting u) = some st' ∧
      st'.back = st.back ∧
      st'.editing = st.editing ∧
      settingUpdateReadsBack st.prefs st'.prefs u :=
  ⟨{ st with prefs := applySettingUpdate st.prefs u }, rfl, rfl, rfl,
   applySettingUpdate_reads_back st.prefs u⟩

theorem settings_navigation_never_mutates_prefs_or_board_Impl
    (st st' : WholeAppSettingsState) (act : WholeAppSettingsAction)
    (hnonUpdate : ∀ u, act ≠ .updateSetting u)
    (hstep : stepWholeAppSettings st act = some st') :
    st'.prefs = st.prefs ∧ st'.editing = st.editing := by
  cases act with
  | navAct a =>
    simp only [stepWholeAppSettings, Option.map_eq_some_iff] at hstep
    rcases hstep with ⟨nav', _, rfl⟩
    exact ⟨rfl, rfl⟩
  | cardAct a =>
    simp only [stepWholeAppSettings, Option.some.injEq] at hstep
    subst hstep
    exact ⟨rfl, rfl⟩
  | updateSetting u =>
    exact absurd rfl (hnonUpdate u)

private theorem seeMore_nav_back_returns_root (w : WindowMetrics) (cat : SettingsCategoryModel) :
    let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
    let listE : BackstackEntry AppNavDest := .node (.fullscreenSettingsList cat 2) rootE 1
    let detailE : BackstackEntry AppNavDest := .node (.fullscreenSettingsDetail cat none) listE 2
    let nav2 : AppBackstackState :=
      { entryMap := [(2, detailE), (1, listE), (0, rootE)]
        currentEntryId := 2
        nextFreshId := 3 }
    pressBackN w (settingsDetailBackPressesToRoot w) nav2 =
      some { entryMap := [(0, rootE)], currentEntryId := 0, nextFreshId := 3 } := by
  cases w with
  | mk wm hm w12 =>
    cases wm <;> cases hm <;> cases w12 <;> cases cat <;> rfl

theorem all_14_settings_reachable_via_seeMore_and_persist_Impl
    (s : SettingModel) (w : WindowMetrics)
    (prefs : LoadedPreferencesModel) (editing : UniverseEditingState)
    (u : SettingUpdate) :
    ∃ st' navRoot,
      runSeeMoreSettingsPath (initialWholeAppSettingsState prefs editing) s u = some st' ∧
      WholeAppSettingsValid st' ∧
      settingHostedOnPane st' w s ∧
      settingUpdateReadsBack prefs st'.prefs u ∧
      st'.editing = editing ∧
      pressBackN w (settingsDetailBackPressesToRoot w) st'.back.nav = some navRoot ∧
      navRoot.depth = 1 ∧
      navRoot.canNavigateBack = false := by
  let st0 := initialWholeAppSettingsState prefs editing
  let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
  let listE0 : BackstackEntry AppNavDest := .node (.fullscreenSettingsList .algorithm 2) rootE 1
  let listE : BackstackEntry AppNavDest := .node (.fullscreenSettingsList s.category 2) rootE 1
  let detailE : BackstackEntry AppNavDest := .node (.fullscreenSettingsDetail s.category none) listE 2
  let nav1 : AppBackstackState :=
    { entryMap := [(1, listE0), (0, rootE)], currentEntryId := 1, nextFreshId := 3 }
  let nav2 : AppBackstackState :=
    { entryMap := [(2, detailE), (1, listE), (0, rootE)], currentEntryId := 2, nextFreshId := 3 }
  let navRoot : AppBackstackState :=
    { entryMap := [(0, rootE)], currentEntryId := 0, nextFreshId := 3 }
  have h1 : stepAppNav initialAppBackstack .onSeeMoreSettings = some nav1 := rfl
  have h2 : stepAppNav nav1 (.onSettingsCategoryClicked s.category) = some nav2 := by
    cases s <;> rfl
  let st1 : WholeAppSettingsState := { st0 with back := { st0.back with nav := nav1 } }
  let st2 : WholeAppSettingsState := { st1 with back := { st1.back with nav := nav2 } }
  let st' : WholeAppSettingsState := { st2 with prefs := applySettingUpdate prefs u }
  have hrun : runSeeMoreSettingsPath st0 s u = some st' := by
    simp only [runSeeMoreSettingsPath, stepWholeAppSettings, st0, initialWholeAppSettingsState,
      initialFullBackState, h1, h2, Option.map_some]
    rfl
  have hv0 : WholeAppSettingsValid st0 := wholeAppSettings_initial_valid_Impl prefs editing
  have hv1 : WholeAppSettingsValid st1 :=
    wholeAppSettings_step_preserves_valid_Impl st0 st1 (.navAct .onSeeMoreSettings) hv0 trivial (by
      simp [stepWholeAppSettings, st0, initialWholeAppSettingsState, initialFullBackState, h1, st1])
  have hen2 : wholeAppSettingsActionEnabled st1 (.navAct (.onSettingsCategoryClicked s.category)) :=
    ⟨listE0, rfl, listE0, mem_toChain_self listE0, .algorithm, 2, rfl⟩
  have hv2 : WholeAppSettingsValid st2 :=
    wholeAppSettings_step_preserves_valid_Impl st1 st2 (.navAct (.onSettingsCategoryClicked s.category)) hv1 hen2 (by
      simp [stepWholeAppSettings, st1, h2, st2])
  have hv' : WholeAppSettingsValid st' :=
    wholeAppSettings_step_preserves_valid_Impl st2 st' (.updateSetting u) hv2 trivial rfl
  have hhosted : settingHostedOnPane st' w s := by
    left
    refine ⟨detailE, none, settingsIsListVisible w true, settingsIsDetailVisible w true,
      settingsIsDialog w, rfl, rfl, ?_⟩
    simp [settingsIsDetailVisible]
  have hback : pressBackN w (settingsDetailBackPressesToRoot w) st'.back.nav = some navRoot :=
    seeMore_nav_back_returns_root w s.category
  exact ⟨st', navRoot, hrun, hv', hhosted, applySettingUpdate_reads_back prefs u, rfl, hback, rfl, rfl⟩

private theorem openInSettings_nav_back_returns_root (w : WindowMetrics) (s : SettingModel) :
    let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
    let listE : BackstackEntry AppNavDest := .node (.fullscreenSettingsList s.category 2) rootE 1
    let detailE : BackstackEntry AppNavDest := .node (.fullscreenSettingsDetail s.category (some s)) listE 3
    let nav1 : AppBackstackState :=
      { entryMap := [(3, detailE), (1, listE), (0, rootE)]
        currentEntryId := 3
        nextFreshId := 4 }
    pressBackN w (settingsDetailBackPressesToRoot w) nav1 =
      some { entryMap := [(0, rootE)], currentEntryId := 0, nextFreshId := 4 } := by
  cases w with
  | mk wm hm w12 =>
    cases wm <;> cases hm <;> cases w12 <;> cases s <;> rfl

theorem all_14_settings_reachable_via_openInSettings_and_persist_Impl
    (s : SettingModel) (w : WindowMetrics)
    (prefs : LoadedPreferencesModel) (editing : UniverseEditingState)
    (u : SettingUpdate) :
    ∃ st' navRoot,
      runOpenInSettingsPath (initialWholeAppSettingsState prefs editing) s u = some st' ∧
      WholeAppSettingsValid st' ∧
      settingHostedOnPane st' w s ∧
      (∃ head l d dlg,
        mapLookup st'.back.nav.entryMap st'.back.nav.currentEntryId = some head ∧
        projectCurrentUiDest w head = some (.fullscreenSettingsDetail s.category (some s) l d dlg) ∧
        d = true) ∧
      settingUpdateReadsBack prefs st'.prefs u ∧
      st'.editing = editing ∧
      pressBackN w (settingsDetailBackPressesToRoot w) st'.back.nav = some navRoot ∧
      navRoot.depth = 1 ∧
      navRoot.canNavigateBack = false := by
  let st0 := initialWholeAppSettingsState prefs editing
  let rootE : BackstackEntry AppNavDest := .root .cellUniverse 0
  let listE : BackstackEntry AppNavDest := .node (.fullscreenSettingsList s.category 2) rootE 1
  let detailE : BackstackEntry AppNavDest := .node (.fullscreenSettingsDetail s.category (some s)) listE 3
  let nav1 : AppBackstackState :=
    { entryMap := [(3, detailE), (1, listE), (0, rootE)], currentEntryId := 3, nextFreshId := 4 }
  let navRoot : AppBackstackState :=
    { entryMap := [(0, rootE)], currentEntryId := 0, nextFreshId := 4 }
  have h1 : stepAppNav initialAppBackstack (.onOpenInSettings s) = some nav1 := by
    cases s <;> rfl
  let st1 : WholeAppSettingsState := { st0 with back := { st0.back with nav := nav1 } }
  let st' : WholeAppSettingsState := { st1 with prefs := applySettingUpdate prefs u }
  have hrun : runOpenInSettingsPath st0 s u = some st' := by
    simp only [runOpenInSettingsPath, stepWholeAppSettings, st0, initialWholeAppSettingsState,
      initialFullBackState, h1, Option.map_some]
    rfl
  have hv0 : WholeAppSettingsValid st0 := wholeAppSettings_initial_valid_Impl prefs editing
  have hv1 : WholeAppSettingsValid st1 :=
    wholeAppSettings_step_preserves_valid_Impl st0 st1 (.navAct (.onOpenInSettings s)) hv0 trivial (by
      simp [stepWholeAppSettings, st0, initialWholeAppSettingsState, initialFullBackState, h1, st1])
  have hv' : WholeAppSettingsValid st' :=
    wholeAppSettings_step_preserves_valid_Impl st1 st' (.updateSetting u) hv1 trivial rfl
  have hdetail : ∃ head l d dlg,
      mapLookup st'.back.nav.entryMap st'.back.nav.currentEntryId = some head ∧
      projectCurrentUiDest w head = some (.fullscreenSettingsDetail s.category (some s) l d dlg) ∧
      d = true := by
    refine ⟨detailE, settingsIsListVisible w true, settingsIsDetailVisible w true,
      settingsIsDialog w, rfl, rfl, ?_⟩
    simp [settingsIsDetailVisible]
  have hhosted : settingHostedOnPane st' w s := by
    left
    rcases hdetail with ⟨head, l, d, dlg, hlk, hproj, hd⟩
    exact ⟨head, some s, l, d, dlg, hlk, hproj, hd⟩
  have hback : pressBackN w (settingsDetailBackPressesToRoot w) st'.back.nav = some navRoot :=
    openInSettings_nav_back_returns_root w s
  exact ⟨st', navRoot, hrun, hv', hhosted, hdetail, applySettingUpdate_reads_back prefs u, rfl, hback, rfl, rfl⟩

theorem favorited_quickAccess_reachable_inline_and_persist_Impl
    (q : QuickAccessSettingModel) (w : WindowMetrics)
    (prefs : LoadedPreferencesModel) (editing : UniverseEditingState)
    (u : SettingUpdate)
    (hfav : q ∈ prefs.quickAccessSettings) :
    ∃ s st',
      s.quickAccessSetting = some q ∧
      (∀ s', s'.quickAccessSetting = some q → s' = s) ∧
      runInlineQuickAccessPath (initialWholeAppSettingsState prefs editing) u = some st' ∧
      WholeAppSettingsValid st' ∧
      st'.back.nav = initialAppBackstack ∧
      settingHostedOnPane { st' with prefs := prefs } w s ∧
      settingUpdateReadsBack prefs st'.prefs u ∧
      st'.editing = editing ∧
      pressBackUntilExit (stepFiveLayerBack w) 2 st'.back = .handled initialFullBackState ∧
      pressBackUntilExit (stepFiveLayerBack w) 3 st'.back = .exitApp := by
  rcases quickAccess_bijection q with ⟨s, hs, huniq⟩
  let st0 := initialWholeAppSettingsState prefs editing
  let c1 := stepCardAction initialCardsState (.expandAction true)
  let c2 := stepCardAction c1 (.selectTab .settings)
  let st1 : WholeAppSettingsState := { st0 with back := { st0.back with cards := c1 } }
  let st2 : WholeAppSettingsState := { st1 with back := { st1.back with cards := c2 } }
  let st' : WholeAppSettingsState := { st2 with prefs := applySettingUpdate prefs u }
  have hv0 : WholeAppSettingsValid st0 := wholeAppSettings_initial_valid_Impl prefs editing
  have hv1 : WholeAppSettingsValid st1 :=
    wholeAppSettings_step_preserves_valid_Impl st0 st1 (.cardAct (.expandAction true)) hv0 trivial rfl
  have hv2 : WholeAppSettingsValid st2 :=
    wholeAppSettings_step_preserves_valid_Impl st1 st2 (.cardAct (.selectTab .settings)) hv1 trivial rfl
  have hv' : WholeAppSettingsValid st' :=
    wholeAppSettings_step_preserves_valid_Impl st2 st' (.updateSetting u) hv2 trivial rfl
  have hhosted : settingHostedOnPane { st' with prefs := prefs } w s := by
    right
    exact ⟨rfl, rfl, rfl, q, hs, hfav⟩
  exact ⟨s, st', hs, huniq, rfl, hv', rfl, hhosted, applySettingUpdate_reads_back prefs u, rfl, rfl, rfl⟩

theorem quickAccess_favorite_unfavorite_roundtrip_Impl
    (st : WholeAppSettingsState) (q : QuickAccessSettingModel) :
    ∃ stFav stUnfav,
      stepWholeAppSettings st (.updateSetting (.quickAccessSetting true q)) = some stFav ∧
      stepWholeAppSettings stFav (.updateSetting (.quickAccessSetting false q)) = some stUnfav ∧
      q ∈ stFav.prefs.quickAccessSettings ∧
      q ∉ stUnfav.prefs.quickAccessSettings ∧
      (∀ q', q' ≠ q → (q' ∈ stFav.prefs.quickAccessSettings ↔ q' ∈ st.prefs.quickAccessSettings)) ∧
      (∀ q', q' ≠ q → (q' ∈ stUnfav.prefs.quickAccessSettings ↔ q' ∈ st.prefs.quickAccessSettings)) ∧
      stFav.back = st.back ∧ stFav.editing = st.editing ∧
      stUnfav.back = st.back ∧ stUnfav.editing = st.editing := by
  let stFav := { st with prefs := applySettingUpdate st.prefs (.quickAccessSetting true q) }
  let stUnfav := { stFav with prefs := applySettingUpdate stFav.prefs (.quickAccessSetting false q) }
  refine ⟨stFav, stUnfav, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact mem_updateQuickAccessModelList_true st.prefs.quickAccessSettings q
  · exact mem_updateQuickAccessModelList_false stFav.prefs.quickAccessSettings q
  · intro q' hne
    exact mem_updateQuickAccessModelList_other st.prefs.quickAccessSettings true q q' hne
  · intro q' hne
    have h1 := mem_updateQuickAccessModelList_other stFav.prefs.quickAccessSettings false q q' hne
    have h2 := mem_updateQuickAccessModelList_other st.prefs.quickAccessSettings true q q' hne
    exact h1.trans h2

theorem settings_pane_and_controls_contract_bridge_Impl
    {Ext Heap CtrlExt CtrlHeap BoolExt BoolHeap : Type}
    (extractNodes : Heap → List ComposeJvm.UiNode)
    (hasUpdateScope : Heap → Bool)
    (invokePane : Bool → Bool → Option (Jvm.JvmVal Ext × Jvm.JvmHeap Ext × Heap))
    (extractCtrlApplied : CtrlHeap → Option String × Option String)
    (extractBoolApplied : BoolHeap → Option String × Option String)
    (invokeSetAlgorithm : AlgorithmTypeModel → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetDarkTheme : DarkThemeConfigModel → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetEnableClipboard : Bool → Option (Jvm.JvmVal CtrlExt × Jvm.JvmHeap CtrlExt × CtrlHeap))
    (invokeSetDisableAGSL : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetDisableOpenGL : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetDoNotKeepProcess : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetEnableWindowShapeClipping : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (invokeSetClipboardOnboarding : Bool → Option (Jvm.JvmVal BoolExt × Jvm.JvmHeap BoolExt × BoolHeap))
    (hUiSettings : UiSettingsCalleeContract
      (FullscreenSettingsPaneCalleeContract extractNodes hasUpdateScope invokePane)
      (SettingsControlCalleeContract extractCtrlApplied extractBoolApplied
        invokeSetAlgorithm invokeSetDarkTheme invokeSetEnableClipboard
        invokeSetDisableAGSL invokeSetDisableOpenGL invokeSetDoNotKeepProcess
        invokeSetEnableWindowShapeClipping invokeSetClipboardOnboarding))
    (w : WindowMetrics) (isDetailPresent : Bool) :
    let showList := settingsIsListVisible w isDetailPresent
    let showDetail := settingsIsDetailVisible w isDetailPresent
    (showList = true ∨ showDetail = true) ∧
    (∃ jh' hp',
      invokePane showList showDetail = some (.unit, jh', hp') ∧
      extractNodes hp' = fullscreenSettingsPaneUiTree showList showDetail ∧
      hasUpdateScope hp' = true) ∧
    (∀ a, ∃ ret jh' hp',
      invokeSetAlgorithm a = some (ret, jh', hp') ∧
      extractCtrlApplied hp' =
        (some "setAlgorithmChoice", some (UiSettings.SettingsControlsUiModel.AlgorithmChoice.optionName a))) ∧
    (∀ d, ∃ ret jh' hp',
      invokeSetDarkTheme d = some (ret, jh', hp') ∧
      extractCtrlApplied hp' =
        (some "setDarkThemeConfig", some (UiSettings.SettingsControlsUiModel.DarkThemeChoice.optionName d))) := by
  have hvis : settingsIsListVisible w isDetailPresent = true ∨
      settingsIsDetailVisible w isDetailPresent = true := by
    cases isDetailPresent <;> simp [settingsIsListVisible, settingsIsDetailVisible]
  exact ⟨hvis,
    hUiSettings.1 (settingsIsListVisible w isDetailPresent) (settingsIsDetailVisible w isDetailPresent),
    hUiSettings.2.algorithmImplementation,
    hUiSettings.2.darkThemeConfig⟩

end ComposeLife.UiApp.AppSettingsE2EModel

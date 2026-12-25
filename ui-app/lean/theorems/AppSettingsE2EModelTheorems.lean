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
import proofs.AppSettingsE2EModelProofs

namespace ComposeLife.UiApp.AppSettingsE2EModel

open Navigation.Model
open Preferences.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiSettings.Contract
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel

/-- Master theorem 1: The initial whole-app settings state at root `[CellUniverse]` satisfies
    `WholeAppSettingsValid`. -/
theorem wholeAppSettings_initial_valid (prefs : LoadedPreferencesModel)
    (editing : UniverseEditingState) :
    WholeAppSettingsValid (initialWholeAppSettingsState prefs editing) :=
  wholeAppSettings_initial_valid_Impl prefs editing

/-- Master theorem 2: Every navigation, card, and setting-update action preserves
    `WholeAppSettingsValid`. -/
theorem wholeAppSettings_step_preserves_valid (st st' : WholeAppSettingsState)
    (act : WholeAppSettingsAction)
    (hv : WholeAppSettingsValid st)
    (hen : wholeAppSettingsActionEnabled st act)
    (hstep : stepWholeAppSettings st act = some st') :
    WholeAppSettingsValid st' :=
  wholeAppSettings_step_preserves_valid_Impl st st' act hv hen hstep

/-- Master theorem 3: Every `SettingUpdate` succeeds, reads back the exact target field while
    isolating all other preference fields, and leaves navigation, cards, and `CellState` untouched. -/
theorem settingUpdate_isolates_board_and_navigation
    (st : WholeAppSettingsState) (u : SettingUpdate) :
    ∃ st',
      stepWholeAppSettings st (.updateSetting u) = some st' ∧
      st'.back = st.back ∧
      st'.editing = st.editing ∧
      settingUpdateReadsBack st.prefs st'.prefs u :=
  settingUpdate_isolates_board_and_navigation_Impl st u

/-- Master theorem 4: Navigation and card actions never mutate loaded preferences or the active
    `CellState` board. -/
theorem settings_navigation_never_mutates_prefs_or_board
    (st st' : WholeAppSettingsState) (act : WholeAppSettingsAction)
    (hnonUpdate : ∀ u, act ≠ .updateSetting u)
    (hstep : stepWholeAppSettings st act = some st') :
    st'.prefs = st.prefs ∧ st'.editing = st.editing :=
  settings_navigation_never_mutates_prefs_or_board_Impl st st' act hnonUpdate hstep

/-- Master theorem 5 (Path A — See More Settings → Category):
    For EVERY one of the 14 `SettingModel`s, EVERY `WindowMetrics`, and EVERY `SettingUpdate`,
    navigating via `onSeeMoreSettings` → `onSettingsCategoryClicked s.category` reaches a valid
    visible `FullscreenSettingsDetail` pane hosting `s`, persists the update with full field
    isolation and `CellState` non-interference, and pressing Back at most 2 times returns cleanly
    to root `[CellUniverse]`. -/
theorem all_14_settings_reachable_via_seeMore_and_persist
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
      navRoot.canNavigateBack = false :=
  all_14_settings_reachable_via_seeMore_and_persist_Impl s w prefs editing u

/-- Master theorem 6 (Path B — Open in Settings):
    For EVERY one of the 14 `SettingModel`s, EVERY `WindowMetrics`, and EVERY `SettingUpdate`,
    `onOpenInSettings s` directly reaches a valid visible `FullscreenSettingsDetail` pane scrolled
    to `some s`, persists the update with full field isolation and `CellState` non-interference,
    and pressing Back at most 2 times returns cleanly to root `[CellUniverse]`. -/
theorem all_14_settings_reachable_via_openInSettings_and_persist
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
      navRoot.canNavigateBack = false :=
  all_14_settings_reachable_via_openInSettings_and_persist_Impl s w prefs editing u

/-- Master theorem 7 (Path C — Inline Quick-Access Settings):
    For EVERY favorited `q : QuickAccessSettingModel` (`q ∈ prefs.quickAccessSettings`),
    expanding the ActionCard and selecting `InlineTab.settings` hosts the unique `s : SettingModel`
    matching `q` on root `CellUniverse`, persists any update without mutating `board`, returns to
    collapsed root in 2 back presses, and exits on the 3rd back press. -/
theorem favorited_quickAccess_reachable_inline_and_persist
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
      pressBackUntilExit (stepFiveLayerBack w) 3 st'.back = .exitApp :=
  favorited_quickAccess_reachable_inline_and_persist_Impl q w prefs editing u hfav

/-- Master theorem 8 (Quick-Access Favorite / Unfavorite Round-Trip):
    Favoriting any `q : QuickAccessSettingModel` adds `q` to `quickAccessSettings` without
    disturbing any other favorite, preference field, navigation state, or `CellState`; unfavoriting
    subsequently removes `q` while preserving all other favorites and state. -/
theorem quickAccess_favorite_unfavorite_roundtrip
    (st : WholeAppSettingsState) (q : QuickAccessSettingModel) :
    ∃ stFav stUnfav,
      stepWholeAppSettings st (.updateSetting (.quickAccessSetting true q)) = some stFav ∧
      stepWholeAppSettings stFav (.updateSetting (.quickAccessSetting false q)) = some stUnfav ∧
      q ∈ stFav.prefs.quickAccessSettings ∧
      q ∉ stUnfav.prefs.quickAccessSettings ∧
      (∀ q', q' ≠ q → (q' ∈ stFav.prefs.quickAccessSettings ↔ q' ∈ st.prefs.quickAccessSettings)) ∧
      (∀ q', q' ≠ q → (q' ∈ stUnfav.prefs.quickAccessSettings ↔ q' ∈ st.prefs.quickAccessSettings)) ∧
      stFav.back = st.back ∧ stFav.editing = st.editing ∧
      stUnfav.back = st.back ∧ stUnfav.editing = st.editing :=
  quickAccess_favorite_unfavorite_roundtrip_Impl st q

/-- Master theorem 9 (Cross-Module Contract Bridge to `:ui-settings`):
    Under the discharged `UiSettingsCalleeContract`, `:ui-app`'s `(settingsIsListVisible,
    settingsIsDetailVisible)` projection always keeps at least one pane visible, renders the exact
    `fullscreenSettingsPaneUiTree`, and dispatches algorithm/dark-theme updates faithfully. -/
theorem settings_pane_and_controls_contract_bridge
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
        (some "setDarkThemeConfig", some (UiSettings.SettingsControlsUiModel.DarkThemeChoice.optionName d))) :=
  settings_pane_and_controls_contract_bridge_Impl
    extractNodes hasUpdateScope invokePane extractCtrlApplied extractBoolApplied
    invokeSetAlgorithm invokeSetDarkTheme invokeSetEnableClipboard
    invokeSetDisableAGSL invokeSetDisableOpenGL invokeSetDoNotKeepProcess
    invokeSetEnableWindowShapeClipping invokeSetClipboardOnboarding
    hUiSettings w isDetailPresent

end ComposeLife.UiApp.AppSettingsE2EModel

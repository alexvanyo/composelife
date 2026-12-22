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

import ComposeLife.UiApp.NavigationModel
import ComposeLife.UiApp.InteractiveUniverseModel
import ComposeLife.UiSettings.Model
import ComposeLife.UiSettings.Contract
import ComposeLife.Preferences.Model
import ComposeLife.Preferences.Contract
import ComposeLife.Navigation.Model

namespace ComposeLife.UiApp.AppSettingsE2EModel

open Navigation.Model
open Preferences.Model
open ComposeLife.UiSettings.Model
open ComposeLife.UiApp.NavigationModel
open ComposeLife.UiApp.InteractiveUniverseModel

/-- Whole-app state combining the 5-layer navigation/card state, loaded preferences
    (directly from `:preferences`), and interactive universe editing state. -/
structure WholeAppSettingsState where
  back : FullBackState
  prefs : LoadedPreferencesModel
  editing : UniverseEditingState
  deriving DecidableEq, Repr, Inhabited

/-- Initial whole-app settings state at root `[CellUniverse]` with both cards collapsed on `Speed`. -/
def initialWholeAppSettingsState (prefs : LoadedPreferencesModel) (editing : UniverseEditingState) :
    WholeAppSettingsState :=
  { back := initialFullBackState, prefs := prefs, editing := editing }

/-- Structural validity invariant on `WholeAppSettingsState`. -/
def WholeAppSettingsValid (st : WholeAppSettingsState) : Prop :=
  FullBackValid st.back

/-- User actions across navigation, inline action/info cards, and setting mutations. -/
inductive WholeAppSettingsAction where
  | navAct (act : AppNavAction)
  | cardAct (act : CardAction)
  | updateSetting (update : SettingUpdate)
  deriving DecidableEq, Repr, Inhabited

/-- Enablement predicate for `WholeAppSettingsAction`. -/
def wholeAppSettingsActionEnabled (st : WholeAppSettingsState) : WholeAppSettingsAction → Prop
  | .navAct a => actionEnabled st.back.nav a
  | .cardAct _ => True
  | .updateSetting _ => True

/-- Pure single-step transition of `WholeAppSettingsState`, delegating directly to
    `stepAppNav`, `stepCardAction`, and `:ui-settings`'s `applySettingUpdate`. -/
def stepWholeAppSettings (st : WholeAppSettingsState) :
    WholeAppSettingsAction → Option WholeAppSettingsState
  | .navAct a =>
    (stepAppNav st.back.nav a).map fun nav' =>
      { st with back := { st.back with nav := nav' } }
  | .cardAct a =>
    some { st with back := { st.back with cards := stepCardAction st.back.cards a } }
  | .updateSetting u =>
    some { st with prefs := applySettingUpdate st.prefs u }

/-- Predicate stating that `s : SettingModel` is currently hosted and visibly interactive
    in `st` under window geometry `w`, via either:
    1. Fullscreen Settings Detail pane (`FullscreenSettingsDetail` for `s.category` with
       `isDetailVisible = true`), or
    2. Inline Quick-Access Settings pane (on root `CellUniverse`, ActionCard expanded on
       `InlineTab.settings`, and `s`'s `QuickAccessSettingModel` is favorited in `st.prefs`). -/
def settingHostedOnPane (st : WholeAppSettingsState) (w : WindowMetrics) (s : SettingModel) : Prop :=
  (∃ head target l d dlg,
    mapLookup st.back.nav.entryMap st.back.nav.currentEntryId = some head ∧
    projectCurrentUiDest w head = some (.fullscreenSettingsDetail s.category target l d dlg) ∧
    d = true) ∨
  (st.back.nav.depth = 1 ∧
    st.back.cards.isActionCardExpanded = true ∧
    st.back.cards.inlineTab = .settings ∧
    ∃ q, s.quickAccessSetting = some q ∧ q ∈ st.prefs.quickAccessSettings)

/-- Exact number of `onBackPressed w` presses needed to return to root `CellUniverse` from a
    depth-3 `FullscreenSettingsDetail` stack (`1` on medium/expanded screens where both list and
    detail are visible so back double-pops, `2` on compact screens). -/
def settingsDetailBackPressesToRoot (w : WindowMetrics) : Nat :=
  if w.widthAtLeastMedium then 1 else 2

/-- Path A (See More Settings → Category): from root `CellUniverse`, opens fullscreen settings list,
    selects `s.category`, and applies `u`. -/
def runSeeMoreSettingsPath (st : WholeAppSettingsState) (s : SettingModel) (u : SettingUpdate) :
    Option WholeAppSettingsState :=
  match stepWholeAppSettings st (.navAct .onSeeMoreSettings) with
  | none => none
  | some st1 =>
    match stepWholeAppSettings st1 (.navAct (.onSettingsCategoryClicked s.category)) with
    | none => none
    | some st2 => stepWholeAppSettings st2 (.updateSetting u)

/-- Path B (Open in Settings): from root `CellUniverse`, jumps directly to `s` in fullscreen settings
    detail (`scrollTarget = some s`) and applies `u`. -/
def runOpenInSettingsPath (st : WholeAppSettingsState) (s : SettingModel) (u : SettingUpdate) :
    Option WholeAppSettingsState :=
  match stepWholeAppSettings st (.navAct (.onOpenInSettings s)) with
  | none => none
  | some st1 => stepWholeAppSettings st1 (.updateSetting u)

/-- Path C (Inline Quick-Access Settings): expands ActionCard, switches to `.settings` tab,
    and applies `u` without pushing any top-level navigation entry. -/
def runInlineQuickAccessPath (st : WholeAppSettingsState) (u : SettingUpdate) :
    Option WholeAppSettingsState :=
  match stepWholeAppSettings st (.cardAct (.expandAction true)) with
  | none => none
  | some st1 =>
    match stepWholeAppSettings st1 (.cardAct (.selectTab .settings)) with
    | none => none
    | some st2 => stepWholeAppSettings st2 (.updateSetting u)

end ComposeLife.UiApp.AppSettingsE2EModel

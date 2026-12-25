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

import ComposeLife.Navigation.Model
import ComposeLife.Navigation.Theorems
import ComposeLife.UiSettings.Model
import ComposeLife.UiMobile.Model

namespace ComposeLife.UiApp.NavigationModel

open Navigation.Model
open ComposeLife.UiSettings.Model

/-- Pure Lean 4 model of `com.alexvanyo.composelife.ui.app.ComposeLifeNavigation`,
    reusing `Navigation.Model.EntryId` and `ComposeLife.UiSettings.Model.{SettingsCategoryModel, SettingModel}`
    directly from dependent modules without stubbing. -/
inductive AppNavDest where
  | cellUniverse
  | fullscreenSettingsList (category : SettingsCategoryModel) (transientDetailId : EntryId)
  | fullscreenSettingsDetail (category : SettingsCategoryModel) (scrollTarget : Option SettingModel)
  | deserializationInfo (resultId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Window geometry breakpoints driving `ComposeLifeUiNavigation` (`WindowSizeClass` + `DpSize`). -/
structure WindowMetrics where
  widthAtLeastMedium : Bool
  heightAtLeastMedium : Bool
  widthAtLeast1200 : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Pure Lean 4 model of `com.alexvanyo.composelife.ui.app.ComposeLifeUiNavigation`. -/
inductive AppUiNavDest where
  | cellUniverse
  | fullscreenSettingsList
      (category : SettingsCategoryModel)
      (isListVisible : Bool)
      (isDetailVisible : Bool)
      (isDialog : Bool)
  | fullscreenSettingsDetail
      (category : SettingsCategoryModel)
      (scrollTarget : Option SettingModel)
      (isListVisible : Bool)
      (isDetailVisible : Bool)
      (isDialog : Bool)
  | deserializationInfo (resultId : Nat) (isDialog : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- `isDialog` formula for `FullscreenSettingsList` and `FullscreenSettingsDetail`
    (`windowSize.width >= 1200.dp && isHeightAtLeastBreakpoint(HEIGHT_DP_MEDIUM_LOWER_BOUND)`). -/
def settingsIsDialog (w : WindowMetrics) : Bool :=
  w.widthAtLeast1200 && w.heightAtLeastMedium

/-- `isDialog` formula for `DeserializationInfo`
    (`isWidthAtLeastBreakpoint(WIDTH_DP_MEDIUM) || isHeightAtLeastBreakpoint(HEIGHT_DP_MEDIUM)`). -/
def deserInfoIsDialog (w : WindowMetrics) : Bool :=
  w.widthAtLeastMedium || w.heightAtLeastMedium

/-- `isListVisible` on `ComposeLifeUiNavigation.FullscreenSettingsList`. -/
def settingsIsListVisible (w : WindowMetrics) (isDetailPresent : Bool) : Bool :=
  !isDetailPresent || w.widthAtLeastMedium

/-- `isDetailVisible` on `ComposeLifeUiNavigation.FullscreenSettingsList`. -/
def settingsIsDetailVisible (w : WindowMetrics) (isDetailPresent : Bool) : Bool :=
  isDetailPresent || w.widthAtLeastMedium

/-- Whether `AppUiNavDest` is a `ListDetailInfo` with both list and detail visible simultaneously. -/
def AppUiNavDest.bothListAndDetailVisible : AppUiNavDest → Bool
  | .fullscreenSettingsList _ l d _ => l && d
  | .fullscreenSettingsDetail _ _ l d _ => l && d
  | _ => false

/-- Visible pane predicate for `AppUiNavDest`: every destination has at least one visible pane. -/
def AppUiNavDest.hasVisiblePane : AppUiNavDest → Bool
  | .cellUniverse => true
  | .fullscreenSettingsList _ l d _ => l || d
  | .fullscreenSettingsDetail _ _ l d _ => l || d
  | .deserializationInfo _ _ => true

/-- Projection of a single `BackstackEntry AppNavDest` chain to its current UI destination,
    modeling `toComposeLifeUiNavigation(windowSizeClass, windowSize)` (including the `require`
    precondition on `FullscreenSettingsDetail.previous` and wide-screen transient detail synthesis).
    Returns `none` iff a `FullscreenSettingsDetail` lacks a `FullscreenSettingsList` predecessor. -/
def projectCurrentUiDest (w : WindowMetrics) : BackstackEntry AppNavDest → Option AppUiNavDest
  | .root .cellUniverse _ => some .cellUniverse
  | .node .cellUniverse _ _ => some .cellUniverse
  | .root (.deserializationInfo rid) _ => some (.deserializationInfo rid (deserInfoIsDialog w))
  | .node (.deserializationInfo rid) _ _ => some (.deserializationInfo rid (deserInfoIsDialog w))
  | .root (.fullscreenSettingsDetail _ _) _ => none
  | .node (.fullscreenSettingsDetail cat target) prev _ =>
    match prev.value with
    | .fullscreenSettingsList _ _ =>
      some (.fullscreenSettingsDetail cat target
        (settingsIsListVisible w true) (settingsIsDetailVisible w true) (settingsIsDialog w))
    | _ => none
  | .root (.fullscreenSettingsList cat _) _ =>
    if w.widthAtLeastMedium then
      some (.fullscreenSettingsDetail cat none
        (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w))
    else
      some (.fullscreenSettingsList cat
        (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w))
  | .node (.fullscreenSettingsList cat _) _ _ =>
    if w.widthAtLeastMedium then
      some (.fullscreenSettingsDetail cat none
        (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w))
    else
      some (.fullscreenSettingsList cat
        (settingsIsListVisible w false) (settingsIsDetailVisible w false) (settingsIsDialog w))

/-- Active `SettingsCategoryModel` when positioned on either a Settings List or Settings Detail entry. -/
def AppNavDest.activeSettingsCategory? : AppNavDest → Option SettingsCategoryModel
  | .fullscreenSettingsList cat _ => some cat
  | .fullscreenSettingsDetail cat _ => some cat
  | _ => none

/-- Active `SettingsCategoryModel` of a projected `AppUiNavDest`. -/
def AppUiNavDest.activeSettingsCategory? : AppUiNavDest → Option SettingsCategoryModel
  | .fullscreenSettingsList cat _ _ _ => some cat
  | .fullscreenSettingsDetail cat _ _ _ _ => some cat
  | _ => none

/-- Structural grammar invariant on a `BackstackEntry AppNavDest` chain:
    1. The bottom root entry (`previous = none`) is ALWAYS `.cellUniverse`.
    2. Every `.fullscreenSettingsDetail` entry's immediate `previous` is ALWAYS a
       `.fullscreenSettingsList` entry (so its depth is ≥ 3 and `toComposeLifeUiNavigation`'s
       `requireNotNull(previous)` / `require(previous.value is FullscreenSettingsList)` never fail).
    3. Every `.fullscreenSettingsList _ tdId` entry's `transientDetailId` does not collide with
       its own `id` or any ancestor's `id`. -/
def AppBackstackGrammar : BackstackEntry AppNavDest → Prop
  | .root v _ => v = .cellUniverse
  | .node v prev eid =>
    AppBackstackGrammar prev ∧
    (∀ cat target, v = .fullscreenSettingsDetail cat target →
      ∃ lcat tdId, prev.value = .fullscreenSettingsList lcat tdId) ∧
    (∀ cat tdId, v = .fullscreenSettingsList cat tdId →
      tdId ≠ eid ∧ ∀ e ∈ prev.toChain, e.id ≠ tdId)

/-- Full app backstack state `(entryMap, currentEntryId, nextFreshId)` built directly over
    `Navigation.Model.BackstackMap AppNavDest`. -/
structure AppBackstackState where
  entryMap : BackstackMap AppNavDest
  currentEntryId : EntryId
  nextFreshId : EntryId
  deriving DecidableEq, Repr, Inhabited

/-- Initial top-level backstack of `ComposeLifeApp` (`[BackstackEntry(CellUniverse, previous = null, id = 0)]`). -/
def initialAppBackstack : AppBackstackState :=
  { entryMap := [(0, .root .cellUniverse 0)]
    currentEntryId := 0
    nextFreshId := 1 }

/-- All IDs currently in `m` and all stored `transientDetailId`s are strictly below `nextFreshId`,
    plus `WellFormedBackstack` from `:navigation` and `AppBackstackGrammar` on the head chain. -/
def AllIdsBelow (bound : EntryId) (head : BackstackEntry AppNavDest) : Prop :=
  ∀ e ∈ head.toChain,
    e.id < bound ∧
    (∀ cat tdId, e.value = .fullscreenSettingsList cat tdId → tdId < bound)

structure AppBackstackValid (s : AppBackstackState) : Prop where
  wf : WellFormedBackstack s.entryMap s.currentEntryId
  grammar : ∀ head, mapLookup s.entryMap s.currentEntryId = some head → AppBackstackGrammar head
  freshBound : ∀ head, mapLookup s.entryMap s.currentEntryId = some head → AllIdsBelow s.nextFreshId head

/-- Current backstack depth (`≥ 1` on any valid state). -/
def AppBackstackState.depth (s : AppBackstackState) : Nat :=
  match mapLookup s.entryMap s.currentEntryId with
  | some head => head.depth
  | none => 0

/-- `ComposeLifeAppState.LoadedPreferences.canNavigateBack` delegating to `Navigation.Model.canNavigateBackModel`. -/
def AppBackstackState.canNavigateBack (s : AppBackstackState) : Bool :=
  canNavigateBackModel s.entryMap s.currentEntryId

/-- User navigation actions exposed on `ComposeLifeAppState.LoadedPreferences`. -/
inductive AppNavAction where
  | onSeeMoreSettings
  | onOpenInSettings (setting : SettingModel)
  | onSettingsCategoryClicked (category : SettingsCategoryModel)
  | onViewDeserializationInfo (resultId : Nat)
  | onBackPressed (window : WindowMetrics)
  deriving DecidableEq, Repr, Inhabited

/-- Helper: replace the top entry's `FullscreenSettingsList` category in place (modeling
    `currentEntryValue.settingsCategory = settingsCategory` inside `onSettingsCategoryClicked`). -/
def updateListCategoryInEntry (cat : SettingsCategoryModel) :
    BackstackEntry AppNavDest → BackstackEntry AppNavDest
  | .root (.fullscreenSettingsList _ tdId) eid => .root (.fullscreenSettingsList cat tdId) eid
  | .node (.fullscreenSettingsList _ tdId) prev eid => .node (.fullscreenSettingsList cat tdId) prev eid
  | e => e

/-- Pure transition function for `ComposeLifeAppKt$rememberComposeLifeAppState$1$1`,
    defined directly in terms of `:navigation`'s `navigateValueModel`, `popBackstackModel`,
    and `popUpToModel`. Returns `none` only if a runtime exception/precondition failure would occur. -/
def stepAppNav (s : AppBackstackState) (act : AppNavAction) : Option AppBackstackState :=
  match act with
  | .onSeeMoreSettings =>
    let listId := s.nextFreshId
    let tdId := s.nextFreshId + 1
    match navigateValueModel s.entryMap s.currentEntryId
        (.fullscreenSettingsList .algorithm tdId) listId with
    | .ok m' cur' => some { entryMap := m', currentEntryId := cur', nextFreshId := s.nextFreshId + 2 }
    | .error _ => none
  | .onOpenInSettings setting =>
    let listId := s.nextFreshId
    let tdId := s.nextFreshId + 1
    let detailId := s.nextFreshId + 2
    match navigateValueModel s.entryMap s.currentEntryId
        (.fullscreenSettingsList setting.category tdId) listId with
    | .ok m1 cur1 =>
      match navigateValueModel m1 cur1
          (.fullscreenSettingsDetail setting.category (some setting)) detailId with
      | .ok m2 cur2 => some { entryMap := m2, currentEntryId := cur2, nextFreshId := s.nextFreshId + 3 }
      | .error _ => none
    | .error _ => none
  | .onSettingsCategoryClicked cat =>
    let isList : BackstackEntry AppNavDest → Bool := fun e =>
      match e.value with
      | .fullscreenSettingsList _ _ => true
      | _ => false
    match popUpToModel s.entryMap s.currentEntryId isList false with
    | .ok m1 listId =>
      match mapLookup m1 listId with
      | some listEntry =>
        match listEntry.value with
        | .fullscreenSettingsList _ tdId =>
          let updatedList := updateListCategoryInEntry cat listEntry
          let m2 := mapPut m1 listId updatedList
          match navigateValueModel m2 listId (.fullscreenSettingsDetail cat none) tdId with
          | .ok m3 cur3 => some { entryMap := m3, currentEntryId := cur3, nextFreshId := s.nextFreshId }
          | .error _ => none
        | _ => none
      | none => none
    | .error _ => none
  | .onViewDeserializationInfo resId =>
    let infoId := s.nextFreshId
    match navigateValueModel s.entryMap s.currentEntryId (.deserializationInfo resId) infoId with
    | .ok m' cur' => some { entryMap := m', currentEntryId := cur', nextFreshId := s.nextFreshId + 1 }
    | .error _ => none
  | .onBackPressed w =>
    if s.canNavigateBack then
      match mapLookup s.entryMap s.currentEntryId with
      | none => none
      | some head =>
        match projectCurrentUiDest w head with
        | none => none
        | some uiDest =>
          match popBackstackModel s.entryMap s.currentEntryId with
          | .error _ => none
          | .ok m1 cur1 =>
            let isDetail : Bool := match head.value with
              | .fullscreenSettingsDetail _ _ => true
              | _ => false
            if uiDest.bothListAndDetailVisible && isDetail then
              match popBackstackModel m1 cur1 with
              | .ok m2 cur2 => some { entryMap := m2, currentEntryId := cur2, nextFreshId := s.nextFreshId }
              | .error _ => none
            else
              some { entryMap := m1, currentEntryId := cur1, nextFreshId := s.nextFreshId }
    else
      some s

/-- Reachability of `AppBackstackState` from `initialAppBackstack` under any finite sequence of valid user actions.
    Note: `onSettingsCategoryClicked` is only exposed by `FullscreenSettingsListPane` (when a
    `FullscreenSettingsList` entry is present in the current backstack chain). -/
def actionEnabled (s : AppBackstackState) : AppNavAction → Prop
  | .onSettingsCategoryClicked _ =>
    ∃ head, mapLookup s.entryMap s.currentEntryId = some head ∧
      ∃ e ∈ head.toChain, ∃ cat tdId, e.value = .fullscreenSettingsList cat tdId
  | _ => True

inductive AppBackstackReachable : AppBackstackState → Prop where
  | init : AppBackstackReachable initialAppBackstack
  | step {s s' : AppBackstackState} {act : AppNavAction} :
      AppBackstackReachable s →
      actionEnabled s act →
      stepAppNav s act = some s' →
      AppBackstackReachable s'

/-- Iterated back-button press (`k` consecutive `onBackPressed w` presses). -/
def pressBackN (w : WindowMetrics) : Nat → AppBackstackState → Option AppBackstackState
  | 0, s => some s
  | k + 1, s =>
    match stepAppNav s (.onBackPressed w) with
    | some s' => pressBackN w k s'
    | none => none

end ComposeLife.UiApp.NavigationModel

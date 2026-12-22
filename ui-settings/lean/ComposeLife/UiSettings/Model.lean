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
import ComposeLife.Preferences.Model

namespace UiSettings.SettingsControlsUiModel
open ComposeJvm

/-- Canonical alias retiring the local `AlgorithmChoice` stub in favor of `:preferences`. -/
abbrev AlgorithmChoice := Preferences.Model.AlgorithmTypeModel

/-- Dropdown option name corresponding to each `AlgorithmChoice`. -/
def AlgorithmChoice.optionName : AlgorithmChoice → String
  | .flatLeanHashLife => "FlatLeanHashLifeAlgorithm"
  | .hashLife => "HashLifeAlgorithm"
  | .leanHashLife => "LeanHashLifeAlgorithm"
  | .naive => "NaiveAlgorithm"

/-- Canonical alias retiring the local `DarkThemeChoice` stub in favor of `:preferences`. -/
abbrev DarkThemeChoice := Preferences.Model.DarkThemeConfigModel

/-- Dropdown option name corresponding to each `DarkThemeChoice`. -/
def DarkThemeChoice.optionName : DarkThemeChoice → String
  | .followSystem => "FollowSystem"
  | .dark => "Dark"
  | .light => "Light"

/-- Default `onValueChange` lambda signature for `AlgorithmImplementationUi`. -/
def algorithmOnValueChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUiKt.AlgorithmImplementationUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/AlgorithmImplementationDropdownOption;)Lkotlin/Unit;"

/-- Default `onValueChange` lambda signature for `DarkThemeConfigUi`. -/
def darkThemeOnValueChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/DarkThemeConfigUiKt.DarkThemeConfigUi$lambda$2$0$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Lcom/alexvanyo/composelife/ui/settings/DarkThemeConfigDropdownOption;)Lkotlin/Unit;"

/-- Default `onCheckedChange` lambda signature for `EnableClipboardWatchingUi`. -/
def clipboardOnCheckedChangeSig : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUiKt.EnableClipboardWatchingUi$lambda$2$0:(Lkotlinx/coroutines/CoroutineScope;Lkotlin/jvm/functions/Function2;Z)Lkotlin/Unit;"

/-- Pure UI-tree specification of `AlgorithmImplementationUi`. -/
def algorithmImplementationUiTree (choice : AlgorithmChoice) : List UiNode :=
  [ .custom "TextFieldDropdown"
      [("label", "AlgorithmImplementation"), ("currentValue", AlgorithmChoice.optionName choice),
       ("allValues", "AlgorithmOptions"), ("onValueChange", algorithmOnValueChangeSig)]
      [] [] ]

/-- Pure UI-tree specification of `DarkThemeConfigUi`. -/
def darkThemeConfigUiTree (choice : DarkThemeChoice) : List UiNode :=
  [ .layout "Box" []
      [ .custom "TextFieldDropdown"
          [("label", "DarkThemeConfig"), ("currentValue", DarkThemeChoice.optionName choice),
           ("allValues", "DarkThemeOptions"), ("onValueChange", darkThemeOnValueChangeSig)]
          [] [] ] ]

/-- Pure UI-tree specification of `EnableClipboardWatchingUi`. -/
def enableClipboardWatchingUiTree (enabled : Bool) : List UiNode :=
  [ .custom "LabeledSwitch"
      [("label", "EnableClipboardWatching"), ("checked", if enabled then "true" else "false"),
       ("onCheckedChange", clipboardOnCheckedChangeSig)]
      [] [] ]

end UiSettings.SettingsControlsUiModel

namespace ComposeLife.UiSettings.Model

open Preferences.Model

/-- Canonical pure model of `com.alexvanyo.composelife.ui.settings.SettingsCategory`. -/
inductive SettingsCategoryModel where
  | algorithm
  | visual
  | patternCollections
  | featureFlags
  deriving DecidableEq, Repr, Inhabited

/-- Canonical pure model of all 14 `Setting` objects in `Setting.kt`. -/
inductive SettingModel where
  | algorithmImplementation
  | cellStatePreview
  | darkThemeConfig
  | cellShapeConfig
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | patternCollectionSources
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

/-- Exact `Setting.category` mapping from `Setting.kt`. -/
def SettingModel.category : SettingModel → SettingsCategoryModel
  | .algorithmImplementation => .algorithm
  | .cellStatePreview => .visual
  | .darkThemeConfig => .visual
  | .cellShapeConfig => .visual
  | .synchronizePatternCollectionsOnMeteredNetwork => .patternCollections
  | .patternCollectionsSynchronizationPeriod => .patternCollections
  | .patternCollectionSources => .patternCollections
  | .disableAGSL => .featureFlags
  | .disableOpenGL => .featureFlags
  | .doNotKeepProcess => .featureFlags
  | .enableClipboardWatching => .featureFlags
  | .clipboardWatchingOnboardingCompleted => .featureFlags
  | .enableWindowShapeClipping => .featureFlags
  | .cellStatePruningPeriod => .featureFlags

/-- Exact `Setting.quickAccessSetting` mapping from `Setting.kt`. -/
def SettingModel.quickAccessSetting : SettingModel → Option QuickAccessSettingModel
  | .algorithmImplementation => some .algorithmImplementation
  | .cellStatePreview => none
  | .darkThemeConfig => some .darkThemeConfig
  | .cellShapeConfig => some .cellShapeConfig
  | .synchronizePatternCollectionsOnMeteredNetwork => some .synchronizePatternCollectionsOnMeteredNetwork
  | .patternCollectionsSynchronizationPeriod => some .patternCollectionsSynchronizationPeriod
  | .patternCollectionSources => none
  | .disableAGSL => some .disableAGSL
  | .disableOpenGL => some .disableOpenGL
  | .doNotKeepProcess => some .doNotKeepProcess
  | .enableClipboardWatching => some .enableClipboardWatching
  | .clipboardWatchingOnboardingCompleted => some .clipboardWatchingOnboardingCompleted
  | .enableWindowShapeClipping => some .enableWindowShapeClipping
  | .cellStatePruningPeriod => some .cellStatePruningPeriod

/-- Typed preference update for every configurable setting backed by `LoadedPreferencesModel`. -/
inductive SettingUpdate where
  | algorithmImplementation (value : AlgorithmTypeModel)
  | darkThemeConfig (value : DarkThemeConfigModel)
  | cellShapeType (value : CurrentShapeTypeModel)
  | roundRectangleConfig (value : RoundRectangleModel)
  | synchronizePatternCollectionsOnMeteredNetwork (value : Bool)
  | disableAGSL (value : Bool)
  | disableOpenGL (value : Bool)
  | doNotKeepProcess (value : Bool)
  | enableClipboardWatching (value : Bool)
  | clipboardWatchingOnboardingCompleted (value : Bool)
  | enableWindowShapeClipping (value : Bool)
  | touchToolConfig (value : ToolConfigModel)
  | stylusToolConfig (value : ToolConfigModel)
  | mouseToolConfig (value : ToolConfigModel)
  | quickAccessSetting (inc : Bool) (setting : QuickAccessSettingModel)
  deriving DecidableEq, Repr, Inhabited

/-- Apply a typed `SettingUpdate` to `LoadedPreferencesModel`. -/
def applySettingUpdate (p : LoadedPreferencesModel) : SettingUpdate → LoadedPreferencesModel
  | .algorithmImplementation a => setAlgorithmChoice p a
  | .darkThemeConfig d => setDarkThemeConfig p d
  | .cellShapeType c => setCurrentShapeType p c
  | .roundRectangleConfig r => setRoundRectangleConfig p r
  | .synchronizePatternCollectionsOnMeteredNetwork b =>
    setSynchronizePatternCollectionsOnMeteredNetwork p b
  | .disableAGSL b => setDisableAGSL p b
  | .disableOpenGL b => setDisableOpenGL p b
  | .doNotKeepProcess b => setDoNotKeepProcess p b
  | .enableClipboardWatching b => setEnableClipboardWatching p b
  | .clipboardWatchingOnboardingCompleted b => setCompletedClipboardWatchingOnboarding p b
  | .enableWindowShapeClipping b => setEnableWindowShapeClipping p b
  | .touchToolConfig t => setTouchToolConfig p t
  | .stylusToolConfig t => setStylusToolConfig p t
  | .mouseToolConfig t => setMouseToolConfig p t
  | .quickAccessSetting inc q => setQuickAccessSetting p inc q

/-- Every `SettingModel` belongs to a valid `SettingsCategoryModel`, and every category is inhabited. -/
theorem setting_category_total :
    (∀ s : SettingModel, ∃ c : SettingsCategoryModel, s.category = c) ∧
    (∀ c : SettingsCategoryModel, ∃ s : SettingModel, s.category = c) := by
  constructor
  · intro s
    exact ⟨s.category, rfl⟩
  · intro c
    cases c with
    | algorithm => exact ⟨.algorithmImplementation, rfl⟩
    | visual => exact ⟨.darkThemeConfig, rfl⟩
    | patternCollections => exact ⟨.synchronizePatternCollectionsOnMeteredNetwork, rfl⟩
    | featureFlags => exact ⟨.disableAGSL, rfl⟩

/-- Exact bijection between `QuickAccessSettingModel` and the quick-access-enabled `SettingModel`s:
    every `q : QuickAccessSettingModel` corresponds to a unique `s : SettingModel` with
    `s.quickAccessSetting = some q`. -/
theorem quickAccess_bijection (q : QuickAccessSettingModel) :
    ∃ s : SettingModel,
      s.quickAccessSetting = some q ∧
      ∀ s' : SettingModel, s'.quickAccessSetting = some q → s' = s := by
  cases q with
  | algorithmImplementation =>
    exact ⟨.algorithmImplementation, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | cellShapeConfig =>
    exact ⟨.cellShapeConfig, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | darkThemeConfig =>
    exact ⟨.darkThemeConfig, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | disableAGSL =>
    exact ⟨.disableAGSL, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | disableOpenGL =>
    exact ⟨.disableOpenGL, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | doNotKeepProcess =>
    exact ⟨.doNotKeepProcess, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | enableClipboardWatching =>
    exact ⟨.enableClipboardWatching, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | clipboardWatchingOnboardingCompleted =>
    exact ⟨.clipboardWatchingOnboardingCompleted, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | synchronizePatternCollectionsOnMeteredNetwork =>
    exact ⟨.synchronizePatternCollectionsOnMeteredNetwork, rfl,
      fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | patternCollectionsSynchronizationPeriod =>
    exact ⟨.patternCollectionsSynchronizationPeriod, rfl,
      fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | enableWindowShapeClipping =>
    exact ⟨.enableWindowShapeClipping, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩
  | cellStatePruningPeriod =>
    exact ⟨.cellStatePruningPeriod, rfl, fun s' hs => by cases s' <;> first | rfl | cases hs⟩

/-- Field-level read-back and isolation specification for `applySettingUpdate`. -/
def settingUpdateReadsBack (p p' : LoadedPreferencesModel) : SettingUpdate → Prop
  | .algorithmImplementation a =>
    p'.algorithmChoice = a ∧ p' = { p with algorithmChoice := a }
  | .darkThemeConfig d =>
    p'.darkThemeConfig = d ∧ p' = { p with darkThemeConfig := d }
  | .cellShapeType c =>
    p'.currentShapeType = c ∧ p' = { p with currentShapeType := c }
  | .roundRectangleConfig r =>
    p'.roundRectangleConfig = r ∧ p' = { p with roundRectangleConfig := r }
  | .synchronizePatternCollectionsOnMeteredNetwork b =>
    p'.synchronizePatternCollectionsOnMeteredNetwork = b ∧
    p' = { p with synchronizePatternCollectionsOnMeteredNetwork := b }
  | .disableAGSL b =>
    p'.disableAGSL = b ∧ p' = { p with disableAGSL := b }
  | .disableOpenGL b =>
    p'.disableOpenGL = b ∧ p' = { p with disableOpenGL := b }
  | .doNotKeepProcess b =>
    p'.doNotKeepProcess = b ∧ p' = { p with doNotKeepProcess := b }
  | .enableClipboardWatching b =>
    p'.enableClipboardWatching = b ∧ p' = { p with enableClipboardWatching := b }
  | .clipboardWatchingOnboardingCompleted b =>
    p'.completedClipboardWatchingOnboarding = b ∧
    p' = { p with completedClipboardWatchingOnboarding := b }
  | .enableWindowShapeClipping b =>
    p'.enableWindowShapeClipping = b ∧ p' = { p with enableWindowShapeClipping := b }
  | .touchToolConfig t =>
    p'.touchToolConfig = t ∧ p' = { p with touchToolConfig := t }
  | .stylusToolConfig t =>
    p'.stylusToolConfig = t ∧ p' = { p with stylusToolConfig := t }
  | .mouseToolConfig t =>
    p'.mouseToolConfig = t ∧ p' = { p with mouseToolConfig := t }
  | .quickAccessSetting inc q =>
    p'.quickAccessSettings = updateQuickAccessModelList p.quickAccessSettings inc q ∧
    p' = { p with quickAccessSettings := updateQuickAccessModelList p.quickAccessSettings inc q }

/-- Applying any `SettingUpdate` to `p` reads back the exact new value for that setting while
    isolating every other preference field in `LoadedPreferencesModel`. -/
theorem applySettingUpdate_reads_back (p : LoadedPreferencesModel) (u : SettingUpdate) :
    settingUpdateReadsBack p (applySettingUpdate p u) u := by
  cases u <;> exact ⟨rfl, rfl⟩

end ComposeLife.UiSettings.Model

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

namespace Preferences.Model

structure RoundRectangleModel where
  sizeFraction : Float32
  cornerFraction : Float32
  deriving DecidableEq, Repr, Inhabited

def defaultRoundRectangle : RoundRectangleModel :=
  { sizeFraction := Float32.ofBits 1065353216, cornerFraction := Float32.ofBits 0 }

def resolveRoundRectangle : Option RoundRectangleModel → RoundRectangleModel
  | none => defaultRoundRectangle
  | some r => r

inductive ToolConfigModel where
  | pan | draw | erase | select | none
  deriving DecidableEq, Repr, Inhabited

inductive ToolConfigProtoModel where
  | unknown | pan | draw | erase | select | none
  deriving DecidableEq, Repr, Inhabited

def ToolConfigModel.toProto : ToolConfigModel → ToolConfigProtoModel
  | .pan => .pan
  | .draw => .draw
  | .erase => .erase
  | .select => .select
  | .none => .none

def resolveTouchToolConfig : ToolConfigProtoModel → ToolConfigModel
  | .unknown | .pan => .pan
  | .draw => .draw
  | .erase => .erase
  | .select => .select
  | .none => .none

def resolveStylusOrMouseToolConfig : ToolConfigProtoModel → ToolConfigModel
  | .pan => .pan
  | .unknown | .draw => .draw
  | .erase => .erase
  | .select => .select
  | .none => .none

inductive AlgorithmTypeModel where
  | hashLife | leanHashLife | flatLeanHashLife | naive
  deriving DecidableEq, Repr, Inhabited

inductive AlgorithmProtoModel where
  | unknown | default | hashLife | leanHashLife | flatLeanHashLife | naive
  deriving DecidableEq, Repr, Inhabited

def AlgorithmTypeModel.toProto : AlgorithmTypeModel → AlgorithmProtoModel
  | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife
  | .naive => .naive

def resolveAlgorithm : AlgorithmProtoModel → AlgorithmTypeModel
  | .unknown | .default | .hashLife => .hashLife
  | .leanHashLife => .leanHashLife
  | .flatLeanHashLife => .flatLeanHashLife
  | .naive => .naive

inductive CurrentShapeTypeModel where
  | roundRectangle
  deriving DecidableEq, Repr, Inhabited

inductive CurrentShapeTypeProtoModel where
  | unknown | roundRectangle
  deriving DecidableEq, Repr, Inhabited

def CurrentShapeTypeModel.toProto : CurrentShapeTypeModel → CurrentShapeTypeProtoModel
  | .roundRectangle => .roundRectangle

def resolveCurrentShapeType : CurrentShapeTypeProtoModel → CurrentShapeTypeModel
  | .unknown | .roundRectangle => .roundRectangle

inductive DarkThemeConfigModel where
  | followSystem | dark | light
  deriving DecidableEq, Repr, Inhabited

inductive DarkThemeConfigProtoModel where
  | unknown | system | dark | light
  deriving DecidableEq, Repr, Inhabited

def DarkThemeConfigModel.toProto : DarkThemeConfigModel → DarkThemeConfigProtoModel
  | .followSystem => .system
  | .dark => .dark
  | .light => .light

def resolveDarkThemeConfig : DarkThemeConfigProtoModel → DarkThemeConfigModel
  | .unknown | .system => .followSystem
  | .dark => .dark
  | .light => .light

inductive QuickAccessSettingModel where
  | algorithmImplementation
  | cellShapeConfig
  | darkThemeConfig
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

inductive QuickAccessSettingProtoModel where
  | unknown
  | algorithmImplementation
  | darkThemeConfig
  | cellShapeConfig
  | disableAGSL
  | disableOpenGL
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | synchronizePatternCollectionsOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

def QuickAccessSettingModel.toProto : QuickAccessSettingModel → QuickAccessSettingProtoModel
  | .algorithmImplementation => .algorithmImplementation
  | .cellShapeConfig => .cellShapeConfig
  | .darkThemeConfig => .darkThemeConfig
  | .disableAGSL => .disableAGSL
  | .disableOpenGL => .disableOpenGL
  | .doNotKeepProcess => .doNotKeepProcess
  | .enableClipboardWatching => .enableClipboardWatching
  | .clipboardWatchingOnboardingCompleted => .clipboardWatchingOnboardingCompleted
  | .synchronizePatternCollectionsOnMeteredNetwork => .synchronizePatternCollectionsOnMeteredNetwork
  | .patternCollectionsSynchronizationPeriod => .patternCollectionsSynchronizationPeriod
  | .enableWindowShapeClipping => .enableWindowShapeClipping
  | .cellStatePruningPeriod => .cellStatePruningPeriod

def resolveQuickAccessSetting : QuickAccessSettingProtoModel → Option QuickAccessSettingModel
  | .unknown => none
  | .algorithmImplementation => some .algorithmImplementation
  | .darkThemeConfig => some .darkThemeConfig
  | .cellShapeConfig => some .cellShapeConfig
  | .disableAGSL => some .disableAGSL
  | .disableOpenGL => some .disableOpenGL
  | .doNotKeepProcess => some .doNotKeepProcess
  | .enableClipboardWatching => some .enableClipboardWatching
  | .clipboardWatchingOnboardingCompleted => some .clipboardWatchingOnboardingCompleted
  | .synchronizePatternCollectionsOnMeteredNetwork => some .synchronizePatternCollectionsOnMeteredNetwork
  | .patternCollectionsSynchronizationPeriod => some .patternCollectionsSynchronizationPeriod
  | .enableWindowShapeClipping => some .enableWindowShapeClipping
  | .cellStatePruningPeriod => some .cellStatePruningPeriod

/-- Pure model of compare-and-set preference update (`expected == null || expected == oldValue`). -/
def casUpdate {α : Type} [DecidableEq α] (oldVal : α) (expected : Option α) (newVal : α) : α :=
  match expected with
  | none => newVal
  | some exp => if exp = oldVal then newVal else oldVal

/-- Pure model of `updateQuickAccessSetting(include, setting)` on a deduplicated proto list. -/
def updateQuickAccessList (xs : List QuickAccessSettingProtoModel) (inc : Bool)
    (q : QuickAccessSettingModel) : List QuickAccessSettingProtoModel :=
  let p := q.toProto
  let dedup := xs.eraseDups
  if inc then
    if dedup.contains p then dedup else dedup ++ [p]
  else
    dedup.filter (· != p)

/-- Pure model of `updateQuickAccessSetting(include, setting)` on a deduplicated model list. -/
def updateQuickAccessModelList (xs : List QuickAccessSettingModel) (inc : Bool)
    (q : QuickAccessSettingModel) : List QuickAccessSettingModel :=
  let dedup := xs.eraseDups
  if inc then
    if dedup.contains q then dedup else dedup ++ [q]
  else
    dedup.filter (· != q)

/-! ### Reusable `LoadedPreferencesModel` and Pure Update Helpers -/

/-- Pure domain model of `LoadedComposeLifePreferences` exported for dependent UI modules. -/
structure LoadedPreferencesModel where
  algorithmChoice : AlgorithmTypeModel := .hashLife
  darkThemeConfig : DarkThemeConfigModel := .followSystem
  disableAGSL : Bool := false
  disableOpenGL : Bool := false
  doNotKeepProcess : Bool := false
  enableClipboardWatching : Bool := false
  completedClipboardWatchingOnboarding : Bool := false
  enableWindowShapeClipping : Bool := false
  synchronizePatternCollectionsOnMeteredNetwork : Bool := false
  touchToolConfig : ToolConfigModel := .pan
  stylusToolConfig : ToolConfigModel := .draw
  mouseToolConfig : ToolConfigModel := .draw
  currentShapeType : CurrentShapeTypeModel := .roundRectangle
  roundRectangleConfig : RoundRectangleModel := defaultRoundRectangle
  quickAccessSettings : List QuickAccessSettingModel := []
  deriving DecidableEq, Repr, Inhabited

def setAlgorithmChoice (p : LoadedPreferencesModel) (a : AlgorithmTypeModel) :
    LoadedPreferencesModel :=
  { p with algorithmChoice := a }

def setDarkThemeConfig (p : LoadedPreferencesModel) (d : DarkThemeConfigModel) :
    LoadedPreferencesModel :=
  { p with darkThemeConfig := d }

def setDisableAGSL (p : LoadedPreferencesModel) (b : Bool) : LoadedPreferencesModel :=
  { p with disableAGSL := b }

def setDisableOpenGL (p : LoadedPreferencesModel) (b : Bool) : LoadedPreferencesModel :=
  { p with disableOpenGL := b }

def setDoNotKeepProcess (p : LoadedPreferencesModel) (b : Bool) : LoadedPreferencesModel :=
  { p with doNotKeepProcess := b }

def setEnableClipboardWatching (p : LoadedPreferencesModel) (b : Bool) : LoadedPreferencesModel :=
  { p with enableClipboardWatching := b }

def setCompletedClipboardWatchingOnboarding (p : LoadedPreferencesModel) (b : Bool) :
    LoadedPreferencesModel :=
  { p with completedClipboardWatchingOnboarding := b }

def setEnableWindowShapeClipping (p : LoadedPreferencesModel) (b : Bool) : LoadedPreferencesModel :=
  { p with enableWindowShapeClipping := b }

def setSynchronizePatternCollectionsOnMeteredNetwork (p : LoadedPreferencesModel) (b : Bool) :
    LoadedPreferencesModel :=
  { p with synchronizePatternCollectionsOnMeteredNetwork := b }

def setTouchToolConfig (p : LoadedPreferencesModel) (t : ToolConfigModel) :
    LoadedPreferencesModel :=
  { p with touchToolConfig := t }

def setStylusToolConfig (p : LoadedPreferencesModel) (t : ToolConfigModel) :
    LoadedPreferencesModel :=
  { p with stylusToolConfig := t }

def setMouseToolConfig (p : LoadedPreferencesModel) (t : ToolConfigModel) :
    LoadedPreferencesModel :=
  { p with mouseToolConfig := t }

def setCurrentShapeType (p : LoadedPreferencesModel) (c : CurrentShapeTypeModel) :
    LoadedPreferencesModel :=
  { p with currentShapeType := c }

def setRoundRectangleConfig (p : LoadedPreferencesModel) (r : RoundRectangleModel) :
    LoadedPreferencesModel :=
  { p with roundRectangleConfig := r }

def setQuickAccessSetting (p : LoadedPreferencesModel) (inc : Bool) (q : QuickAccessSettingModel) :
    LoadedPreferencesModel :=
  { p with quickAccessSettings := updateQuickAccessModelList p.quickAccessSettings inc q }

/-! ### Field-Isolation Theorems for `LoadedPreferencesModel` -/

theorem setAlgorithmChoice_isolates (p : LoadedPreferencesModel) (a : AlgorithmTypeModel) :
    let p' := setAlgorithmChoice p a
    p'.algorithmChoice = a ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setDarkThemeConfig_isolates (p : LoadedPreferencesModel) (d : DarkThemeConfigModel) :
    let p' := setDarkThemeConfig p d
    p'.darkThemeConfig = d ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setDisableAGSL_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setDisableAGSL p b
    p'.disableAGSL = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setDisableOpenGL_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setDisableOpenGL p b
    p'.disableOpenGL = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setDoNotKeepProcess_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setDoNotKeepProcess p b
    p'.doNotKeepProcess = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setEnableClipboardWatching_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setEnableClipboardWatching p b
    p'.enableClipboardWatching = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setCompletedClipboardWatchingOnboarding_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setCompletedClipboardWatchingOnboarding p b
    p'.completedClipboardWatchingOnboarding = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setEnableWindowShapeClipping_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setEnableWindowShapeClipping p b
    p'.enableWindowShapeClipping = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setSynchronizePatternCollectionsOnMeteredNetwork_isolates (p : LoadedPreferencesModel) (b : Bool) :
    let p' := setSynchronizePatternCollectionsOnMeteredNetwork p b
    p'.synchronizePatternCollectionsOnMeteredNetwork = b ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig ∧
    p'.quickAccessSettings = p.quickAccessSettings :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem setQuickAccessSetting_isolates (p : LoadedPreferencesModel) (inc : Bool)
    (q : QuickAccessSettingModel) :
    let p' := setQuickAccessSetting p inc q
    p'.quickAccessSettings = updateQuickAccessModelList p.quickAccessSettings inc q ∧
    p'.algorithmChoice = p.algorithmChoice ∧
    p'.darkThemeConfig = p.darkThemeConfig ∧
    p'.disableAGSL = p.disableAGSL ∧
    p'.disableOpenGL = p.disableOpenGL ∧
    p'.doNotKeepProcess = p.doNotKeepProcess ∧
    p'.enableClipboardWatching = p.enableClipboardWatching ∧
    p'.completedClipboardWatchingOnboarding = p.completedClipboardWatchingOnboarding ∧
    p'.enableWindowShapeClipping = p.enableWindowShapeClipping ∧
    p'.synchronizePatternCollectionsOnMeteredNetwork = p.synchronizePatternCollectionsOnMeteredNetwork ∧
    p'.touchToolConfig = p.touchToolConfig ∧
    p'.stylusToolConfig = p.stylusToolConfig ∧
    p'.mouseToolConfig = p.mouseToolConfig ∧
    p'.currentShapeType = p.currentShapeType ∧
    p'.roundRectangleConfig = p.roundRectangleConfig :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Preferences.Model

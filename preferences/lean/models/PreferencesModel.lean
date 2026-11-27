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

/-- Pure model of `updateQuickAccessSetting(include, setting)` on a deduplicated list. -/
def updateQuickAccessList (xs : List QuickAccessSettingProtoModel) (inc : Bool)
    (q : QuickAccessSettingModel) : List QuickAccessSettingProtoModel :=
  let p := q.toProto
  let dedup := xs.eraseDups
  if inc then
    if dedup.contains p then dedup else dedup ++ [p]
  else
    dedup.filter (· != p)

end Preferences.Model

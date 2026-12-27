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

namespace PreferencesProto.Model

/-- Pure model of `AlgorithmProto` (proto3 enum with wire values `0..5`). -/
inductive AlgorithmProtoModel where
  | algorithmUnknown
  | default
  | naive
  | hashLife
  | leanHashLife
  | flatLeanHashLife
  deriving DecidableEq, Repr, Inhabited

def AlgorithmProtoModel.toValue : AlgorithmProtoModel → UInt32
  | .algorithmUnknown => 0
  | .default => 1
  | .naive => 2
  | .hashLife => 3
  | .leanHashLife => 4
  | .flatLeanHashLife => 5

def AlgorithmProtoModel.fromValue? (v : UInt32) : Option AlgorithmProtoModel :=
  match v.toNat with
  | 0 => some .algorithmUnknown
  | 1 => some .default
  | 2 => some .naive
  | 3 => some .hashLife
  | 4 => some .leanHashLife
  | 5 => some .flatLeanHashLife
  | _ => none

/-- Pure model of `CurrentShapeTypeProto` (proto3 enum with wire values `0..1`). -/
inductive CurrentShapeTypeProtoModel where
  | currentShapeTypeUnknown
  | roundRectangle
  deriving DecidableEq, Repr, Inhabited

def CurrentShapeTypeProtoModel.toValue : CurrentShapeTypeProtoModel → UInt32
  | .currentShapeTypeUnknown => 0
  | .roundRectangle => 1

def CurrentShapeTypeProtoModel.fromValue? (v : UInt32) : Option CurrentShapeTypeProtoModel :=
  match v.toNat with
  | 0 => some .currentShapeTypeUnknown
  | 1 => some .roundRectangle
  | _ => none

/-- Pure model of `DarkThemeConfigProto` (proto3 enum with wire values `0..3`). -/
inductive DarkThemeConfigProtoModel where
  | darkThemeUnknown
  | system
  | light
  | dark
  deriving DecidableEq, Repr, Inhabited

def DarkThemeConfigProtoModel.toValue : DarkThemeConfigProtoModel → UInt32
  | .darkThemeUnknown => 0
  | .system => 1
  | .light => 2
  | .dark => 3

def DarkThemeConfigProtoModel.fromValue? (v : UInt32) : Option DarkThemeConfigProtoModel :=
  match v.toNat with
  | 0 => some .darkThemeUnknown
  | 1 => some .system
  | 2 => some .light
  | 3 => some .dark
  | _ => none

/-- Pure model of `QuickAccessSettingProto` (proto3 enum with wire values `0..12`). -/
inductive QuickAccessSettingProtoModel where
  | settingsUnknown
  | algorithmImplementation
  | darkThemeConfig
  | cellShapeConfig
  | disableAgsl
  | disableOpengl
  | doNotKeepProcess
  | enableClipboardWatching
  | clipboardWatchingOnboardingCompleted
  | synchronizePatternCollectionOnMeteredNetwork
  | patternCollectionsSynchronizationPeriod
  | enableWindowShapeClipping
  | cellStatePruningPeriod
  deriving DecidableEq, Repr, Inhabited

def QuickAccessSettingProtoModel.toValue : QuickAccessSettingProtoModel → UInt32
  | .settingsUnknown => 0
  | .algorithmImplementation => 1
  | .darkThemeConfig => 2
  | .cellShapeConfig => 3
  | .disableAgsl => 4
  | .disableOpengl => 5
  | .doNotKeepProcess => 6
  | .enableClipboardWatching => 7
  | .clipboardWatchingOnboardingCompleted => 8
  | .synchronizePatternCollectionOnMeteredNetwork => 9
  | .patternCollectionsSynchronizationPeriod => 10
  | .enableWindowShapeClipping => 11
  | .cellStatePruningPeriod => 12

def QuickAccessSettingProtoModel.fromValue? (v : UInt32) : Option QuickAccessSettingProtoModel :=
  match v.toNat with
  | 0 => some .settingsUnknown
  | 1 => some .algorithmImplementation
  | 2 => some .darkThemeConfig
  | 3 => some .cellShapeConfig
  | 4 => some .disableAgsl
  | 5 => some .disableOpengl
  | 6 => some .doNotKeepProcess
  | 7 => some .enableClipboardWatching
  | 8 => some .clipboardWatchingOnboardingCompleted
  | 9 => some .synchronizePatternCollectionOnMeteredNetwork
  | 10 => some .patternCollectionsSynchronizationPeriod
  | 11 => some .enableWindowShapeClipping
  | 12 => some .cellStatePruningPeriod
  | _ => none

/-- Pure model of `ToolConfigProto` (proto3 enum with wire values `0..5`). -/
inductive ToolConfigProtoModel where
  | toolConfigUnknown
  | pan
  | draw
  | erase
  | select
  | none
  deriving DecidableEq, Repr, Inhabited

def ToolConfigProtoModel.toValue : ToolConfigProtoModel → UInt32
  | .toolConfigUnknown => 0
  | .pan => 1
  | .draw => 2
  | .erase => 3
  | .select => 4
  | .none => 5

def ToolConfigProtoModel.fromValue? (v : UInt32) : Option ToolConfigProtoModel :=
  match v.toNat with
  | 0 => some .toolConfigUnknown
  | 1 => some .pan
  | 2 => some .draw
  | 3 => some .erase
  | 4 => some .select
  | 5 => some .none
  | _ => Option.none

/-- Pure model of `DateTimePeriodProto` (`string value = 1`). -/
structure DateTimePeriodProtoModel where
  value : String := ""
  unknownFields : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `UUIDProto` (`string value = 1`). -/
structure UuidProtoModel where
  value : String := ""
  unknownFields : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `RoundRectangleProto` (`float size_fraction = 1; float corner_fraction = 2;`). -/
structure RoundRectangleProtoModel where
  sizeFraction : Float32 := Float32.ofBits 0
  cornerFraction : Float32 := Float32.ofBits 0
  unknownFields : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- IEEE-754 float32 equality used by proto3 default comparison (`x == 0.0f` treats `-0.0f` as equal
    to `+0.0f` and `NaN` as unequal to `0.0f`). -/
def isZeroFloat32 (f : Float32) : Bool :=
  f == Float32.ofBits 0

/-- Abstract wire field events emitted when encoding value messages in proto3. -/
inductive ValueWireEvent where
  | stringField (tag : UInt32) (value : String)
  | floatField (tag : UInt32) (value : Float32)
  | rawUnknown (bytes : List UInt8)
  deriving DecidableEq, Repr, Inhabited

def encodeDateTimePeriodProto (m : DateTimePeriodProtoModel) : List ValueWireEvent :=
  (if m.value != "" then [.stringField 1 m.value] else []) ++ [.rawUnknown m.unknownFields]

def decodeDateTimePeriodProto (evs : List ValueWireEvent) : DateTimePeriodProtoModel :=
  evs.foldl (fun acc ev =>
    match ev with
    | .stringField 1 s => { acc with value := s }
    | .rawUnknown bs => { acc with unknownFields := acc.unknownFields ++ bs }
    | _ => acc) {}

def redactDateTimePeriodProto (m : DateTimePeriodProtoModel) : DateTimePeriodProtoModel :=
  { m with unknownFields := [] }

def encodeUuidProto (m : UuidProtoModel) : List ValueWireEvent :=
  (if m.value != "" then [.stringField 1 m.value] else []) ++ [.rawUnknown m.unknownFields]

def decodeUuidProto (evs : List ValueWireEvent) : UuidProtoModel :=
  evs.foldl (fun acc ev =>
    match ev with
    | .stringField 1 s => { acc with value := s }
    | .rawUnknown bs => { acc with unknownFields := acc.unknownFields ++ bs }
    | _ => acc) {}

def redactUuidProto (m : UuidProtoModel) : UuidProtoModel :=
  { m with unknownFields := [] }

def encodeRoundRectangleProto (m : RoundRectangleProtoModel) : List ValueWireEvent :=
  (if !isZeroFloat32 m.sizeFraction then [.floatField 1 m.sizeFraction] else []) ++
  (if !isZeroFloat32 m.cornerFraction then [.floatField 2 m.cornerFraction] else []) ++
  [.rawUnknown m.unknownFields]

def decodeRoundRectangleProto (evs : List ValueWireEvent) : RoundRectangleProtoModel :=
  evs.foldl (fun acc ev =>
    match ev with
    | .floatField 1 f => { acc with sizeFraction := f }
    | .floatField 2 f => { acc with cornerFraction := f }
    | .rawUnknown bs => { acc with unknownFields := acc.unknownFields ++ bs }
    | _ => acc) {}

def redactRoundRectangleProto (m : RoundRectangleProtoModel) : RoundRectangleProtoModel :=
  { m with unknownFields := [] }

/-- Pure model of `PreferencesProto` containing all 23 schema fields plus `unknownFields`. -/
structure PreferencesProtoRecord where
  algorithm : AlgorithmProtoModel := .algorithmUnknown
  currentShapeType : CurrentShapeTypeProtoModel := .currentShapeTypeUnknown
  roundRectangle : Option RoundRectangleProtoModel := none
  roundRectangleSessionId : Option UuidProtoModel := none
  roundRectangleValueId : Option UuidProtoModel := none
  darkThemeConfig : DarkThemeConfigProtoModel := .darkThemeUnknown
  quickAccessSettings : List QuickAccessSettingProtoModel := []
  disableAgsl : Bool := false
  disableOpengl : Bool := false
  doNotKeepProcess : Bool := false
  touchToolConfig : ToolConfigProtoModel := .toolConfigUnknown
  stylusToolConfig : ToolConfigProtoModel := .toolConfigUnknown
  mouseToolConfig : ToolConfigProtoModel := .toolConfigUnknown
  completedClipboardWatchingOnboarding : Bool := false
  enableClipboardWatching : Bool := false
  synchronizePatternCollectionsOnMeteredNetwork : Bool := false
  patternCollectionsSynchronizationPeriod : Option DateTimePeriodProtoModel := none
  patternCollectionsSynchronizationPeriodSessionId : Option UuidProtoModel := none
  patternCollectionsSynchronizationPeriodValueId : Option UuidProtoModel := none
  enableWindowShapeClipping : Bool := false
  cellStatePruningPeriod : Option DateTimePeriodProtoModel := none
  cellStatePruningPeriodSessionId : Option UuidProtoModel := none
  cellStatePruningPeriodValueId : Option UuidProtoModel := none
  unknownFields : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- Pure redaction of `PreferencesProto`: clears `unknownFields` and recursively redacts all
    present submessages (`RoundRectangleProto`, `UUIDProto`, `DateTimePeriodProto`). -/
def redactPreferencesProto (m : PreferencesProtoRecord) : PreferencesProtoRecord :=
  { m with
    roundRectangle := m.roundRectangle.map redactRoundRectangleProto
    roundRectangleSessionId := m.roundRectangleSessionId.map redactUuidProto
    roundRectangleValueId := m.roundRectangleValueId.map redactUuidProto
    patternCollectionsSynchronizationPeriod :=
      m.patternCollectionsSynchronizationPeriod.map redactDateTimePeriodProto
    patternCollectionsSynchronizationPeriodSessionId :=
      m.patternCollectionsSynchronizationPeriodSessionId.map redactUuidProto
    patternCollectionsSynchronizationPeriodValueId :=
      m.patternCollectionsSynchronizationPeriodValueId.map redactUuidProto
    cellStatePruningPeriod := m.cellStatePruningPeriod.map redactDateTimePeriodProto
    cellStatePruningPeriodSessionId := m.cellStatePruningPeriodSessionId.map redactUuidProto
    cellStatePruningPeriodValueId := m.cellStatePruningPeriodValueId.map redactUuidProto
    unknownFields := [] }

end PreferencesProto.Model

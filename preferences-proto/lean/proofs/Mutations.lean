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

import models.PreferencesProtoModel

namespace PreferencesProto.Mutations
open PreferencesProto.Model

/-- Non-vacuity witness: concrete wire round-trip and redaction across value messages and
    `PreferencesProtoRecord`. -/
theorem preferencesProto_model_nonvacuous :
    let dtp : DateTimePeriodProtoModel := { value := "PT24H", unknownFields := [1, 2] }
    let u : UuidProtoModel := { value := "01234567-89ab-cdef-0123-456789abcdef", unknownFields := [3] }
    let p : PreferencesProtoRecord :=
      { algorithm := .hashLife
        currentShapeType := .roundRectangle
        darkThemeConfig := .dark
        quickAccessSettings := [.algorithmImplementation, .darkThemeConfig]
        patternCollectionsSynchronizationPeriod := some dtp
        patternCollectionsSynchronizationPeriodSessionId := some u
        unknownFields := [9, 10] }
    let r := redactPreferencesProto p
    decodeDateTimePeriodProto (encodeDateTimePeriodProto dtp) = dtp ∧
    decodeUuidProto (encodeUuidProto u) = u ∧
    r.unknownFields = [] ∧
    r.patternCollectionsSynchronizationPeriod = some { value := "PT24H", unknownFields := [] } ∧
    r.patternCollectionsSynchronizationPeriodSessionId =
      some { value := "01234567-89ab-cdef-0123-456789abcdef", unknownFields := [] } := by
  decide +kernel

/-- Mutant 1: swapping wire values `2` and `3` in `AlgorithmProtoModel.fromValue?` violates
    `algorithmProto_roundtrip`. -/
def mutantAlgorithmFromValueSwapped (v : UInt32) : Option AlgorithmProtoModel :=
  match v.toNat with
  | 0 => some .algorithmUnknown
  | 1 => some .default
  | 2 => some .hashLife
  | 3 => some .naive
  | 4 => some .leanHashLife
  | 5 => some .flatLeanHashLife
  | _ => none

theorem mutantAlgorithmFromValueSwapped_violates_roundtrip :
    mutantAlgorithmFromValueSwapped AlgorithmProtoModel.naive.toValue ≠ some .naive := by
  decide +kernel

/-- Mutant 2: defaulting out-of-range wire values to `some .toolConfigUnknown` instead of `none`
    violates `toolConfigProto_fromValue_outOfRange`. -/
def mutantToolConfigDefaultUnknown (v : UInt32) : Option ToolConfigProtoModel :=
  match ToolConfigProtoModel.fromValue? v with
  | some t => some t
  | none => some .toolConfigUnknown

theorem mutantToolConfigDefaultUnknown_violates_outOfRange :
    mutantToolConfigDefaultUnknown 99 ≠ none := by
  decide +kernel

/-- Mutant 3: `redactDateTimePeriodProto` leaving `unknownFields` intact violates unknown-field
    clearing. -/
def mutantRedactKeepUnknown (m : DateTimePeriodProtoModel) : DateTimePeriodProtoModel := m

theorem mutantRedactKeepUnknown_violates_clear :
    (mutantRedactKeepUnknown { value := "PT1H", unknownFields := [7] }).unknownFields ≠ [] := by
  decide +kernel

/-- Mutant 4: `encodeUuidProto` emitting tag 1 even for the proto3 default empty string `""`
    violates proto3 default omission. -/
def mutantEncodeUuidEmitDefault (m : UuidProtoModel) : List ValueWireEvent :=
  [.stringField 1 m.value, .rawUnknown m.unknownFields]

theorem mutantEncodeUuidEmitDefault_violates_proto3_default_omission :
    mutantEncodeUuidEmitDefault { value := "", unknownFields := [] } ≠
      encodeUuidProto { value := "", unknownFields := [] } := by
  decide +kernel

end PreferencesProto.Mutations

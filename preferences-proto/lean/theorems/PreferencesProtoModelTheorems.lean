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
import proofs.PreferencesProtoModelProofs

namespace PreferencesProto
open PreferencesProto.Model

theorem algorithmProto_roundtrip (a : AlgorithmProtoModel) :
    AlgorithmProtoModel.fromValue? a.toValue = some a :=
  algorithmProto_roundtrip_Impl a

theorem algorithmProto_fromValue_toValue (v : UInt32) (a : AlgorithmProtoModel)
    (h : AlgorithmProtoModel.fromValue? v = some a) :
    a.toValue = v :=
  algorithmProto_fromValue_toValue_Impl v a h

theorem algorithmProto_fromValue_outOfRange (v : UInt32) (h : 6 ≤ v.toNat) :
    AlgorithmProtoModel.fromValue? v = none :=
  algorithmProto_fromValue_outOfRange_Impl v h

theorem currentShapeTypeProto_roundtrip (c : CurrentShapeTypeProtoModel) :
    CurrentShapeTypeProtoModel.fromValue? c.toValue = some c :=
  currentShapeTypeProto_roundtrip_Impl c

theorem currentShapeTypeProto_fromValue_outOfRange (v : UInt32) (h : 2 ≤ v.toNat) :
    CurrentShapeTypeProtoModel.fromValue? v = none :=
  currentShapeTypeProto_fromValue_outOfRange_Impl v h

theorem darkThemeConfigProto_roundtrip (d : DarkThemeConfigProtoModel) :
    DarkThemeConfigProtoModel.fromValue? d.toValue = some d :=
  darkThemeConfigProto_roundtrip_Impl d

theorem darkThemeConfigProto_fromValue_outOfRange (v : UInt32) (h : 4 ≤ v.toNat) :
    DarkThemeConfigProtoModel.fromValue? v = none :=
  darkThemeConfigProto_fromValue_outOfRange_Impl v h

theorem quickAccessSettingProto_roundtrip (q : QuickAccessSettingProtoModel) :
    QuickAccessSettingProtoModel.fromValue? q.toValue = some q :=
  quickAccessSettingProto_roundtrip_Impl q

theorem quickAccessSettingProto_fromValue_outOfRange (v : UInt32) (h : 13 ≤ v.toNat) :
    QuickAccessSettingProtoModel.fromValue? v = none :=
  quickAccessSettingProto_fromValue_outOfRange_Impl v h

theorem toolConfigProto_roundtrip (t : ToolConfigProtoModel) :
    ToolConfigProtoModel.fromValue? t.toValue = some t :=
  toolConfigProto_roundtrip_Impl t

theorem toolConfigProto_fromValue_outOfRange (v : UInt32) (h : 6 ≤ v.toNat) :
    ToolConfigProtoModel.fromValue? v = none :=
  toolConfigProto_fromValue_outOfRange_Impl v h

theorem protoEnums_defaultZero :
    AlgorithmProtoModel.fromValue? 0 = some .algorithmUnknown ∧
    CurrentShapeTypeProtoModel.fromValue? 0 = some .currentShapeTypeUnknown ∧
    DarkThemeConfigProtoModel.fromValue? 0 = some .darkThemeUnknown ∧
    QuickAccessSettingProtoModel.fromValue? 0 = some .settingsUnknown ∧
    ToolConfigProtoModel.fromValue? 0 = some .toolConfigUnknown :=
  protoEnums_defaultZero_Impl

theorem dateTimePeriodProto_encode_decode_roundtrip (m : DateTimePeriodProtoModel) :
    decodeDateTimePeriodProto (encodeDateTimePeriodProto m) = m :=
  dateTimePeriodProto_encode_decode_roundtrip_Impl m

theorem dateTimePeriodProto_redact_clears_unknown (m : DateTimePeriodProtoModel) :
    (redactDateTimePeriodProto m).value = m.value ∧
    (redactDateTimePeriodProto m).unknownFields = [] ∧
    redactDateTimePeriodProto (redactDateTimePeriodProto m) = redactDateTimePeriodProto m :=
  dateTimePeriodProto_redact_clears_unknown_Impl m

theorem uuidProto_encode_decode_roundtrip (m : UuidProtoModel) :
    decodeUuidProto (encodeUuidProto m) = m :=
  uuidProto_encode_decode_roundtrip_Impl m

theorem uuidProto_redact_clears_unknown (m : UuidProtoModel) :
    (redactUuidProto m).value = m.value ∧
    (redactUuidProto m).unknownFields = [] ∧
    redactUuidProto (redactUuidProto m) = redactUuidProto m :=
  uuidProto_redact_clears_unknown_Impl m

theorem roundRectangleProto_encode_decode_roundtrip (m : RoundRectangleProtoModel)
    (hSf : isZeroFloat32 m.sizeFraction = true → m.sizeFraction = Float32.ofBits 0)
    (hCf : isZeroFloat32 m.cornerFraction = true → m.cornerFraction = Float32.ofBits 0) :
    decodeRoundRectangleProto (encodeRoundRectangleProto m) = m :=
  roundRectangleProto_encode_decode_roundtrip_Impl m hSf hCf

theorem roundRectangleProto_redact_clears_unknown (m : RoundRectangleProtoModel) :
    (redactRoundRectangleProto m).sizeFraction = m.sizeFraction ∧
    (redactRoundRectangleProto m).cornerFraction = m.cornerFraction ∧
    (redactRoundRectangleProto m).unknownFields = [] ∧
    redactRoundRectangleProto (redactRoundRectangleProto m) = redactRoundRectangleProto m :=
  roundRectangleProto_redact_clears_unknown_Impl m

theorem preferencesProto_redact_clears_unknown_and_idempotent (m : PreferencesProtoRecord) :
    (redactPreferencesProto m).unknownFields = [] ∧
    redactPreferencesProto (redactPreferencesProto m) = redactPreferencesProto m :=
  preferencesProto_redact_clears_unknown_and_idempotent_Impl m

end PreferencesProto

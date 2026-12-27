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

namespace PreferencesProto
open PreferencesProto.Model

theorem algorithmProto_roundtrip_Impl (a : AlgorithmProtoModel) :
    AlgorithmProtoModel.fromValue? a.toValue = some a := by
  cases a <;> rfl

private theorem uint32_eq_of_toNat {v : UInt32} {n : Nat} (h : v.toNat = n) :
    v = UInt32.ofNat n := by
  rw [← h, UInt32.ofNat_toNat]

theorem algorithmProto_fromValue_toValue_Impl (v : UInt32) (a : AlgorithmProtoModel)
    (h : AlgorithmProtoModel.fromValue? v = some a) :
    a.toValue = v := by
  unfold AlgorithmProtoModel.fromValue? at h
  cases hv : v.toNat with
  | zero =>
    simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
  | succ n1 =>
    cases n1 with
    | zero =>
      simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
    | succ n2 =>
      cases n2 with
      | zero =>
        simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
      | succ n3 =>
        cases n3 with
        | zero =>
          simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
        | succ n4 =>
          cases n4 with
          | zero =>
            simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
          | succ n5 =>
            cases n5 with
            | zero =>
              simp [hv] at h; subst h; rw [uint32_eq_of_toNat hv]; rfl
            | succ _ => simp [hv] at h

theorem algorithmProto_fromValue_outOfRange_Impl (v : UInt32) (h : 6 ≤ v.toNat) :
    AlgorithmProtoModel.fromValue? v = none := by
  unfold AlgorithmProtoModel.fromValue?
  have h0 : v.toNat ≠ 0 := by omega
  have h1 : v.toNat ≠ 1 := by omega
  have h2 : v.toNat ≠ 2 := by omega
  have h3 : v.toNat ≠ 3 := by omega
  have h4 : v.toNat ≠ 4 := by omega
  have h5 : v.toNat ≠ 5 := by omega
  split <;> first | contradiction | rfl

theorem currentShapeTypeProto_roundtrip_Impl (c : CurrentShapeTypeProtoModel) :
    CurrentShapeTypeProtoModel.fromValue? c.toValue = some c := by
  cases c <;> rfl

theorem currentShapeTypeProto_fromValue_outOfRange_Impl (v : UInt32) (h : 2 ≤ v.toNat) :
    CurrentShapeTypeProtoModel.fromValue? v = none := by
  unfold CurrentShapeTypeProtoModel.fromValue?
  split <;> first | omega | rfl

theorem darkThemeConfigProto_roundtrip_Impl (d : DarkThemeConfigProtoModel) :
    DarkThemeConfigProtoModel.fromValue? d.toValue = some d := by
  cases d <;> rfl

theorem darkThemeConfigProto_fromValue_outOfRange_Impl (v : UInt32) (h : 4 ≤ v.toNat) :
    DarkThemeConfigProtoModel.fromValue? v = none := by
  unfold DarkThemeConfigProtoModel.fromValue?
  split <;> first | omega | rfl

theorem quickAccessSettingProto_roundtrip_Impl (q : QuickAccessSettingProtoModel) :
    QuickAccessSettingProtoModel.fromValue? q.toValue = some q := by
  cases q <;> rfl

theorem quickAccessSettingProto_fromValue_outOfRange_Impl (v : UInt32) (h : 13 ≤ v.toNat) :
    QuickAccessSettingProtoModel.fromValue? v = none := by
  unfold QuickAccessSettingProtoModel.fromValue?
  split <;> first | omega | rfl

theorem toolConfigProto_roundtrip_Impl (t : ToolConfigProtoModel) :
    ToolConfigProtoModel.fromValue? t.toValue = some t := by
  cases t <;> rfl

theorem toolConfigProto_fromValue_outOfRange_Impl (v : UInt32) (h : 6 ≤ v.toNat) :
    ToolConfigProtoModel.fromValue? v = none := by
  unfold ToolConfigProtoModel.fromValue?
  split <;> first | omega | rfl

theorem protoEnums_defaultZero_Impl :
    AlgorithmProtoModel.fromValue? 0 = some .algorithmUnknown ∧
    CurrentShapeTypeProtoModel.fromValue? 0 = some .currentShapeTypeUnknown ∧
    DarkThemeConfigProtoModel.fromValue? 0 = some .darkThemeUnknown ∧
    QuickAccessSettingProtoModel.fromValue? 0 = some .settingsUnknown ∧
    ToolConfigProtoModel.fromValue? 0 = some .toolConfigUnknown := by
  decide +kernel

theorem dateTimePeriodProto_encode_decode_roundtrip_Impl (m : DateTimePeriodProtoModel) :
    decodeDateTimePeriodProto (encodeDateTimePeriodProto m) = m := by
  cases m with
  | mk v u =>
    unfold encodeDateTimePeriodProto decodeDateTimePeriodProto
    by_cases hv : v = ""
    · subst hv; simp
    · have hne : (v != "") = true := by simp [hv]
      simp [hne]

theorem dateTimePeriodProto_redact_clears_unknown_Impl (m : DateTimePeriodProtoModel) :
    (redactDateTimePeriodProto m).value = m.value ∧
    (redactDateTimePeriodProto m).unknownFields = [] ∧
    redactDateTimePeriodProto (redactDateTimePeriodProto m) = redactDateTimePeriodProto m := by
  cases m; simp [redactDateTimePeriodProto]

theorem uuidProto_encode_decode_roundtrip_Impl (m : UuidProtoModel) :
    decodeUuidProto (encodeUuidProto m) = m := by
  cases m with
  | mk v u =>
    unfold encodeUuidProto decodeUuidProto
    by_cases hv : v = ""
    · subst hv; simp
    · have hne : (v != "") = true := by simp [hv]
      simp [hne]

theorem uuidProto_redact_clears_unknown_Impl (m : UuidProtoModel) :
    (redactUuidProto m).value = m.value ∧
    (redactUuidProto m).unknownFields = [] ∧
    redactUuidProto (redactUuidProto m) = redactUuidProto m := by
  cases m; simp [redactUuidProto]

theorem roundRectangleProto_encode_decode_roundtrip_Impl (m : RoundRectangleProtoModel)
    (hSf : isZeroFloat32 m.sizeFraction = true → m.sizeFraction = Float32.ofBits 0)
    (hCf : isZeroFloat32 m.cornerFraction = true → m.cornerFraction = Float32.ofBits 0) :
    decodeRoundRectangleProto (encodeRoundRectangleProto m) = m := by
  cases m with
  | mk sf cf u =>
    dsimp only at hSf hCf
    unfold encodeRoundRectangleProto decodeRoundRectangleProto
    cases h1 : isZeroFloat32 sf <;> cases h2 : isZeroFloat32 cf
    · simp
    · have hc := hCf h2; subst hc; simp
    · have hs := hSf h1; subst hs; simp
    · have hs := hSf h1; have hc := hCf h2; subst hs; subst hc; simp

theorem roundRectangleProto_redact_clears_unknown_Impl (m : RoundRectangleProtoModel) :
    (redactRoundRectangleProto m).sizeFraction = m.sizeFraction ∧
    (redactRoundRectangleProto m).cornerFraction = m.cornerFraction ∧
    (redactRoundRectangleProto m).unknownFields = [] ∧
    redactRoundRectangleProto (redactRoundRectangleProto m) = redactRoundRectangleProto m := by
  cases m; simp [redactRoundRectangleProto]

theorem preferencesProto_redact_clears_unknown_and_idempotent_Impl (m : PreferencesProtoRecord) :
    (redactPreferencesProto m).unknownFields = [] ∧
    redactPreferencesProto (redactPreferencesProto m) = redactPreferencesProto m := by
  cases m
  simp only [redactPreferencesProto, Option.map_map]
  constructor
  · trivial
  · congr 1 <;>
    first
    | (cases ‹Option RoundRectangleProtoModel› <;> simp [redactRoundRectangleProto])
    | (cases ‹Option UuidProtoModel› <;> simp [redactUuidProto])
    | (cases ‹Option DateTimePeriodProtoModel› <;> simp [redactDateTimePeriodProto])

end PreferencesProto

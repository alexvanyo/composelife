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

import Std.Tactic.BVDecide
import models.SerializerBridgeModel

namespace Algorithm.KotlinModel

theorem cpBmp (cp : UInt32) (h : cp ≤ 65535) : (cp &&& 0xFFFF) = cp := by
  bv_check "lrat/SerializerBridgeModelProofs.Algorithm.KotlinModel.cpBmp.lrat"

theorem rt1 (off : UInt64) :
    offsetFromLeanCellKey (leanCellKeyFromOffset off) = off := by
  unfold offsetFromLeanCellKey leanCellKeyFromOffset packIntOffset unpackIntOffsetX unpackIntOffsetY
  bv_check "lrat/SerializerBridgeModelProofs.Algorithm.KotlinModel.rt1.lrat"

theorem rt2 (key : UInt64) :
    leanCellKeyFromOffset (offsetFromLeanCellKey key) = key := by
  unfold offsetFromLeanCellKey leanCellKeyFromOffset packIntOffset unpackIntOffsetX unpackIntOffsetY
  bv_check "lrat/SerializerBridgeModelProofs.Algorithm.KotlinModel.rt2.lrat"

theorem codePointToCharModel_bmp_Impl (cp : UInt32) (h : cp ≤ 65535) :
    codePointToCharModel cp = cp := by
  unfold codePointToCharModel
  simp only [h, ↓reduceIte]
  exact cpBmp cp h

theorem codePointToCharModel_nonBmp_Impl (cp : UInt32) (h : 65535 < cp) :
    codePointToCharModel cp = 65533 := by
  unfold codePointToCharModel
  have hnot : ¬ (cp ≤ 65535) := by
    intro hle
    exact (UInt32.not_lt.mpr hle) h
  simp [hnot]

theorem offsetFromLeanCellKey_roundtrip_Impl (off : UInt64) :
    offsetFromLeanCellKey (leanCellKeyFromOffset off) = off :=
  rt1 off

theorem leanCellKeyFromOffset_roundtrip_Impl (key : UInt64) :
    leanCellKeyFromOffset (offsetFromLeanCellKey key) = key :=
  rt2 key

end Algorithm.KotlinModel

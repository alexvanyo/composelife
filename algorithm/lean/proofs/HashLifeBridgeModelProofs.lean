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

import models.HashLifeBridgeModel

namespace Algorithm.KotlinModel

theorem unpackIntOffsetX_pack_Impl (x y : UInt32) :
    unpackIntOffsetX (packIntOffset x y) = x := by
  unfold unpackIntOffsetX packIntOffset
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬ (32 + i < 32) := by omega
  have h3 : i < 64 := by omega
  simp [hi, h1, h2, h3, BitVec.getLsbD_eq_getElem]

theorem unpackIntOffsetY_pack_Impl (x y : UInt32) :
    unpackIntOffsetY (packIntOffset x y) = y := by
  unfold unpackIntOffsetY packIntOffset
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  apply UInt32.eq_of_toBitVec_eq
  ext i hi
  simp only [UInt64.toBitVec_toUInt32]
  have hmask : (4294967295#32)[i] = true := by
    rw [show (4294967295#32) = BitVec.allOnes 32 from by decide]
    exact BitVec.getElem_allOnes i hi
  simp [hmask]

theorem hashLifeOffsetBy_zero_Impl (x y : UInt32) :
    hashLifeOffsetBy (packIntOffset x y) (packIntOffset 0 0) = packIntOffset x y := by
  unfold hashLifeOffsetBy addIntOffset
  rw [unpackIntOffsetX_pack_Impl, unpackIntOffsetY_pack_Impl,
      unpackIntOffsetX_pack_Impl, unpackIntOffsetY_pack_Impl]
  simp

theorem hashLifeOffsetBy_assoc_Impl (a b c : UInt64) :
    hashLifeOffsetBy (hashLifeOffsetBy a b) c = hashLifeOffsetBy a (hashLifeOffsetBy b c) := by
  unfold hashLifeOffsetBy addIntOffset
  rw [unpackIntOffsetX_pack_Impl, unpackIntOffsetY_pack_Impl,
      unpackIntOffsetX_pack_Impl, unpackIntOffsetY_pack_Impl]
  simp [UInt32.add_assoc]

theorem leafContainsAll_nil_Impl (leaf : UInt64) (maskAt : UInt32 → UInt32 → UInt64) :
    leafContainsAll leaf maskAt [] = true := rfl

end Algorithm.KotlinModel

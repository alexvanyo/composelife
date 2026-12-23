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

import models.ExternalDepsModel

namespace ExternalDeps.Model

open ComposeLife.ExternalDeps.Model

private theorem toBitVec_mask32 (x : UInt32) :
    x.toUInt64.toBitVec &&& (4294967295#64 : BitVec 64) = x.toUInt64.toBitVec := by
  have hmask : (4294967295#64 : BitVec 64) = BitVec.allOnes 64 >>> 32 := by decide
  rw [hmask]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes,
    UInt32.toBitVec_toUInt64, BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · have h64 : i < 64 := by omega
    have h32 : 32 + i < 64 := by omega
    simp [h, h64, h32]
  · have hfalse : x.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge x.toBitVec i (by omega)
    simp [hfalse]

theorem packIntPair_unpack_roundtrip_Impl (hi lo : UInt32) :
    unpackHighI32 (packIntPair hi lo) = hi ∧
    unpackLowI32 (packIntPair hi lo) = lo := by
  unfold packIntPair unpackHighI32 unpackLowI32
  constructor
  · apply UInt32.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
      UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, toBitVec_mask32]
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases h : i < 32
    · have h32 : 32 + i < 64 := by omega
      have hge : ¬ (32 + i < 32) := by omega
      have hsub : 32 + i - 32 = i := by omega
      simp [h, h32, hge, hsub]
    · simp [h, BitVec.getLsbD_of_ge hi.toBitVec i (by omega)]
  · apply UInt32.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_or, UInt64.toBitVec_and,
      UInt64.toBitVec_shiftLeft, UInt64.toBitVec_ofNat, toBitVec_mask32]
    apply BitVec.eq_of_getLsbD_eq
    intro i
    by_cases h : i < 32
    · simp [h]
    · simp [h, BitVec.getLsbD_of_ge lo.toBitVec i (by omega)]

theorem packIntPair_repack_Impl (p : UInt64) :
    packIntPair (unpackHighI32 p) (unpackLowI32 p) = p := by
  unfold packIntPair unpackHighI32 unpackLowI32
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_ofNat, toBitVec_mask32]
  simp only [UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, UInt64.toBitVec_shiftRight]
  have hsh : (32#64 : BitVec 64) % 64 = 32#64 := by decide
  rw [hsh, BitVec.shiftLeft_eq', BitVec.ushiftRight_eq']
  have h32nat : (32#64 : BitVec 64).toNat = 32 := by decide
  rw [h32nat]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_ushiftRight]
  by_cases h64 : i < 64
  · by_cases h32 : i < 32
    · simp [h64, h32]
    · have hsub : i - 32 < 32 := by omega
      have hsub64 : i - 32 < 64 := by omega
      have hadd : 32 + (i - 32) = i := by omega
      simp [h64, h32, hsub, hsub64, hadd]
  · simp [h64, BitVec.getLsbD_of_ge p.toBitVec i (by omega)]

theorem intOffsetPlus_comm_Impl (a b : UInt64) :
    intOffsetPlus a b = intOffsetPlus b a := by
  unfold intOffsetPlus
  rw [UInt32.add_comm (unpackHighI32 a), UInt32.add_comm (unpackLowI32 a)]

theorem intOffsetPlus_minus_cancel_Impl (a b : UInt64) :
    intOffsetMinus (intOffsetPlus a b) b = a := by
  unfold intOffsetMinus intOffsetPlus
  have h := packIntPair_unpack_roundtrip_Impl
    (unpackHighI32 a + unpackHighI32 b) (unpackLowI32 a + unpackLowI32 b)
  rw [h.1, h.2]
  have h1 : unpackHighI32 a + unpackHighI32 b - unpackHighI32 b = unpackHighI32 a := by
    apply UInt32.eq_of_toBitVec_eq; simp
  have h2 : unpackLowI32 a + unpackLowI32 b - unpackLowI32 b = unpackLowI32 a := by
    apply UInt32.eq_of_toBitVec_eq; simp
  rw [h1, h2]
  exact packIntPair_repack_Impl a

theorem intOffsetUnaryMinus_involutive_Impl (a : UInt64) :
    intOffsetUnaryMinus (intOffsetUnaryMinus a) = a := by
  unfold intOffsetUnaryMinus
  have h := packIntPair_unpack_roundtrip_Impl (0 - unpackHighI32 a) (0 - unpackLowI32 a)
  rw [h.1, h.2]
  have h1 : (0 : UInt32) - ((0 : UInt32) - unpackHighI32 a) = unpackHighI32 a := by
    apply UInt32.eq_of_toBitVec_eq; simp
  have h2 : (0 : UInt32) - ((0 : UInt32) - unpackLowI32 a) = unpackLowI32 a := by
    apply UInt32.eq_of_toBitVec_eq; simp
  rw [h1, h2]
  exact packIntPair_repack_Impl a

theorem layoutDirection_ordinal_roundtrip_Impl (d : LayoutDirectionModel) :
    LayoutDirectionModel.ofOrdinal? d.ordinal = some d := by
  cases d <;> rfl

end ExternalDeps.Model

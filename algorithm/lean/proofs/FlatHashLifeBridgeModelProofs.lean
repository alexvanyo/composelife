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
import models.FlatHashLifeBridgeModel

namespace Algorithm.KotlinModel

private theorem sext32To64_eq_signExtend (x : UInt32) :
    (sext32To64 x).toBitVec = x.toBitVec.signExtend 64 := by
  unfold sext32To64
  cases x with | ofBitVec xb =>
  change BitVec.ofInt 64 xb.toInt = xb.signExtend 64
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_signExtend_of_le (by omega)]
  have hlo : -(2 ^ (32 - 1) : Int) ≤ xb.toInt := BitVec.le_toInt xb
  have hhi : xb.toInt < 2 ^ (32 - 1) := @BitVec.toInt_lt 32 xb
  rw [Int.bmod_def]
  omega

theorem keyCoordinate_add_bias_Impl (x : UInt32) :
    keyCoordinateModel (sext32To64 x + flatKeyBias) = x := by
  unfold keyCoordinateModel flatKeyBias
  apply UInt32.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_toUInt32, UInt64.toBitVec_sub, UInt64.toBitVec_add,
    sext32To64_eq_signExtend]
  bv_normalize

theorem keyCell_cellKeyOf_roundtrip_Impl (off : UInt64) :
    keyCellModel (cellKeyOfModel off) = off := by
  unfold keyCellModel cellKeyOfModel keyCoordinateModel packIntOffset
    unpackIntOffsetX unpackIntOffsetY flatKeyBias
  apply UInt64.eq_of_toBitVec_eq
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft,
    UInt64.toBitVec_shiftRight, UInt64.toBitVec_sub, UInt64.toBitVec_add,
    UInt32.toBitVec_toUInt64, UInt64.toBitVec_toUInt32, sext32To64_eq_signExtend]
  bv_check "lrat/FlatHashLifeBridgeModelProofs.Algorithm.KotlinModel.keyCell_cellKeyOf_roundtrip_Impl.lrat"

theorem fitsInIntRangeModel_rootFits_Impl (px py : Bool) :
    fitsInIntRangeModel true px py = true := rfl

theorem fitsInIntRangeModel_fallback_Impl (px py : Bool) :
    fitsInIntRangeModel false px py = (!px && !py) := rfl

theorem clearLowestBit64_zero_Impl :
    clearLowestBit64 0 = 0 := rfl

theorem clearLowestBit64_subset_Impl (m : UInt64) :
    (clearLowestBit64 m &&& m) = clearLowestBit64 m := by
  unfold clearLowestBit64
  bv_check "lrat/FlatHashLifeBridgeModelProofs.Algorithm.KotlinModel.clearLowestBit64_subset_Impl.lrat"

end Algorithm.KotlinModel

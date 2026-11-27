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

import models.FlatHashLifeBridgeModel
import proofs.FlatHashLifeBridgeModelProofs

namespace Algorithm.KotlinModel

theorem keyCoordinate_add_bias (x : UInt32) :
    keyCoordinateModel (sext32To64 x + flatKeyBias) = x :=
  keyCoordinate_add_bias_Impl x

theorem keyCell_cellKeyOf_roundtrip (off : UInt64) :
    keyCellModel (cellKeyOfModel off) = off :=
  keyCell_cellKeyOf_roundtrip_Impl off

theorem fitsInIntRangeModel_rootFits (px py : Bool) :
    fitsInIntRangeModel true px py = true :=
  fitsInIntRangeModel_rootFits_Impl px py

theorem fitsInIntRangeModel_fallback (px py : Bool) :
    fitsInIntRangeModel false px py = (!px && !py) :=
  fitsInIntRangeModel_fallback_Impl px py

theorem clearLowestBit64_zero :
    clearLowestBit64 0 = 0 :=
  clearLowestBit64_zero_Impl

theorem clearLowestBit64_subset (m : UInt64) :
    (clearLowestBit64 m &&& m) = clearLowestBit64 m :=
  clearLowestBit64_subset_Impl m

end Algorithm.KotlinModel

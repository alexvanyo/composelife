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

import models.ViewportMathModel

namespace UiCells.Model

theorem gridAnchor_roundtrip_Impl (origin scale anchor : Int) (hpos : scale ≠ 0) :
    gridAnchorClosest origin scale (gridAnchorPos origin scale anchor) = anchor := by
  unfold gridAnchorClosest cellTileAtPixel gridAnchorPos
  rw [Int.mul_ediv_cancel _ hpos]
  omega

theorem cellTileAtPixel_roundtrip_Impl (origin scale anchor : Int) (hpos : scale ≠ 0) :
    cellTileAtPixel origin scale (gridAnchorPos origin scale anchor) = anchor :=
  gridAnchor_roundtrip_Impl origin scale anchor hpos

theorem gridHandleClosest_roundtrip_Impl (origin scale anchor : Int) (hpos : 0 < scale) :
    gridHandleClosest origin scale (gridAnchorPos origin scale anchor) = anchor := by
  unfold gridHandleClosest gridAnchorPos
  have h2s : (2 * scale) ≠ 0 := by omega
  have hEq : 2 * ((anchor - origin) * scale) + scale = scale + (2 * scale) * (anchor - origin) := by
    have h1 : 2 * ((anchor - origin) * scale) = (2 * scale) * (anchor - origin) := by
      rw [Int.mul_comm (anchor - origin) scale, ← Int.mul_assoc]
    omega
  rw [hEq, Int.add_mul_ediv_left _ _ h2s]
  have hZero : scale / (2 * scale) = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  omega

theorem gridHandleClosest_ne_cellTileAtPixel_witness_Impl :
    gridHandleClosest 0 10 6 = 1 ∧
    cellTileAtPixel 0 10 6 = 0 ∧
    gridHandleClosest 0 10 6 ≠ cellTileAtPixel 0 10 6 ∧
    float32RoundToInt? (Float32.ofBits 0x3f19999a) = some 1 ∧
    float32RoundToInt? (Float32.ofBits 0x3fcccccd) = some 2 ∧
    float32RoundToInt? (Float32.ofBits 0xbecccccd) = some 0 ∧
    float32RoundToInt? (Float32.ofBits 0xbf19999a) = some 0xFFFFFFFF ∧
    float32RoundToInt? (Float32.ofBits 0x7fc00000) = none := by
  decide

theorem setScaleRange_empty_none_Impl (curScale : Float32) (r : FloatRangeModel)
    (hemp : r.isEmpty = true) :
    setScaleRangeModel curScale r = none := by
  simp [setScaleRangeModel, hemp]

theorem setScaleRange_nonempty_some_Impl (curScale : Float32) (r : FloatRangeModel)
    (hne : r.isEmpty = false) :
    setScaleRangeModel curScale r = some (r, coerceInFloatRange curScale r) := by
  simp [setScaleRangeModel, hne]

end UiCells.Model

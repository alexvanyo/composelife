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
import proofs.ViewportMathModelProofs

namespace UiCells.Model

theorem gridAnchor_roundtrip (origin scale anchor : Int) (hpos : scale ≠ 0) :
    gridAnchorClosest origin scale (gridAnchorPos origin scale anchor) = anchor :=
  gridAnchor_roundtrip_Impl origin scale anchor hpos

theorem cellTileAtPixel_roundtrip (origin scale anchor : Int) (hpos : scale ≠ 0) :
    cellTileAtPixel origin scale (gridAnchorPos origin scale anchor) = anchor :=
  cellTileAtPixel_roundtrip_Impl origin scale anchor hpos

theorem gridHandleClosest_roundtrip (origin scale anchor : Int) (hpos : 0 < scale) :
    gridHandleClosest origin scale (gridAnchorPos origin scale anchor) = anchor :=
  gridHandleClosest_roundtrip_Impl origin scale anchor hpos

theorem gridHandleClosest_ne_cellTileAtPixel_witness :
    gridHandleClosest 0 10 6 = 1 ∧
    cellTileAtPixel 0 10 6 = 0 ∧
    gridHandleClosest 0 10 6 ≠ cellTileAtPixel 0 10 6 ∧
    float32RoundToInt? (Float32.ofBits 0x3f19999a) = some 1 ∧
    float32RoundToInt? (Float32.ofBits 0x3fcccccd) = some 2 ∧
    float32RoundToInt? (Float32.ofBits 0xbecccccd) = some 0 ∧
    float32RoundToInt? (Float32.ofBits 0xbf19999a) = some 0xFFFFFFFF ∧
    float32RoundToInt? (Float32.ofBits 0x7fc00000) = none :=
  gridHandleClosest_ne_cellTileAtPixel_witness_Impl

theorem setScaleRange_empty_none (curScale : Float32) (r : FloatRangeModel)
    (hemp : r.isEmpty = true) :
    setScaleRangeModel curScale r = none :=
  setScaleRange_empty_none_Impl curScale r hemp

theorem setScaleRange_nonempty_some (curScale : Float32) (r : FloatRangeModel)
    (hne : r.isEmpty = false) :
    setScaleRangeModel curScale r = some (r, coerceInFloatRange curScale r) :=
  setScaleRange_nonempty_some_Impl curScale r hne

end UiCells.Model

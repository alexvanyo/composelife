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

/-- Pure model of `FixedFormatCellStateSerializerKt.codePointToChar`: BMP code points map to their 16-bit char,
higher code points map to U+FFFD (`65533`). -/
def codePointToCharModel (cp : UInt32) : UInt32 :=
  if cp ≤ 65535 then cp &&& 0xFFFF else 65533

/-- Pure model of the cell-key bit packing in `FixedFormatCellStateSerializerKt.toLeanCells`. -/
def leanCellKeyFromOffset (packedOffset : UInt64) : UInt64 :=
  ((unpackIntOffsetX packedOffset).toUInt64 <<< 32) ||| (unpackIntOffsetY packedOffset).toUInt64

/-- Pure model of the cell-key bit unpacking in `FixedFormatCellStateSerializerKt.leanCellsToOffsets`. -/
def offsetFromLeanCellKey (key : UInt64) : UInt64 :=
  packIntOffset (key >>> 32).toUInt32 key.toUInt32

end Algorithm.KotlinModel

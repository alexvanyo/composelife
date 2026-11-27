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

/-- Key bias `2^31` used by `FlatHashLifeCellState.kt`. -/
def flatKeyBias : UInt64 := 2147483648

/-- Sign-extend a 32-bit `UInt32` to 64-bit two's complement `UInt64` (JVM `i2l`). -/
def sext32To64 (x : UInt32) : UInt64 :=
  Int64.toUInt64 (Int64.ofInt (Int32.ofBitVec x.toBitVec).toInt)

/-- Pure model of `FlatHashLifeCellStateKt.cellKeyOf`. -/
def cellKeyOfModel (packedOffset : UInt64) : UInt64 :=
  let x := sext32To64 (unpackIntOffsetX packedOffset) + flatKeyBias
  let y := sext32To64 (unpackIntOffsetY packedOffset) + flatKeyBias
  (x <<< 32) ||| y

/-- Pure model of `FlatHashLifeCellStateKt.keyCoordinate`. -/
def keyCoordinateModel (bits : UInt64) : UInt32 :=
  (bits - flatKeyBias).toUInt32

/-- Pure model of `FlatHashLifeCellStateKt.keyCell`. -/
def keyCellModel (key : UInt64) : UInt64 :=
  packIntOffset (keyCoordinateModel (key >>> 32)) (keyCoordinateModel (key &&& 0xFFFFFFFF))

/-- Pure model of `FlatHashLifeCellState.fitsInIntRange`. -/
def fitsInIntRangeModel (rootFits emitsPastX emitsPastY : Bool) : Bool :=
  rootFits || (!emitsPastX && !emitsPastY)

/-- Pure model of `CellCursorIterator.next` lowest-set-bit clear: `mask &&& (mask - 1)`. -/
def clearLowestBit64 (mask : UInt64) : UInt64 :=
  mask &&& (mask - 1)

/-- Pure model of `ensureScratchFor` required `remapL4` size: `max(256, l4Count)`. -/
def requiredRemapL4Size (l4Count : Int32) : Int32 :=
  if 256 ≤ l4Count then l4Count else 256

/-- Pure model of `ensureScratchFor` required `remapCell` size: `cellCount + 256`. -/
def requiredRemapCellSize (cellCount : UInt32) : UInt32 :=
  cellCount + 256

end Algorithm.KotlinModel

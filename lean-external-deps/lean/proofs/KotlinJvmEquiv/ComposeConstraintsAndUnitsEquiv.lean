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

import Jvm.Semantics
import Jvm.Tactics
import ComposeLayout
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Compose `Constraints`, Unit Helpers, `Offset$Companion`, and `BiasAlignment` JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence for all 92 lifted methods across seven external Compose JAR classes:
1. `androidx/compose/ui/unit/Constraints` (29 methods)
2. `androidx/compose/ui/unit/ConstraintsKt` (21 methods)
3. `androidx/compose/ui/unit/IntOffsetKt` (8 methods)
4. `androidx/compose/ui/unit/IntSizeKt` (8 methods)
5. `androidx/compose/ui/unit/IntRectKt` (6 methods)
6. `androidx/compose/ui/geometry/Offset$Companion` (8 methods)
7. `androidx/compose/ui/BiasAlignment` (12 methods)

Also proves direct semantic equivalence theorems linking `ConstraintsKt.createConstraints`,
`ConstraintsKt.constrainWidth`, `ConstraintsKt.constrainHeight`, `ConstraintsKt.constrain(IntSize)`,
`ConstraintsKt.isSatisfiedBy`, and `ConstraintsKt.offset` to `ComposeJvm.Layout.Constraints`.
-/

/-! ### Domain Extension, State, and Heap Helpers -/

/-- Self-contained JVM extension values for `Constraints` / unit helpers / `BiasAlignment`. -/
inductive CstUnitExt where
  | layoutDirLtr
  | layoutDirRtl
  | intOffsetCompanion
  deriving DecidableEq, Repr, Inhabited

/-- Explicit structural equality on `CstUnitExt` for fast kernel reduction. -/
def cstUnitBeqExt : CstUnitExt → CstUnitExt → Bool
  | .layoutDirLtr, .layoutDirLtr => true
  | .layoutDirRtl, .layoutDirRtl => true
  | .intOffsetCompanion, .intOffsetCompanion => true
  | _, _ => false

abbrev CstUnitVal := Jvm.JvmVal CstUnitExt
abbrev CstUnitState := Jvm.JvmState CstUnitExt Unit

/-- Initial JVM state helper for `Constraints` / unit / `BiasAlignment` bytecode verification. -/
def cstUnitInitState (slots : List (Nat × CstUnitVal))
    (jvmHeap : Jvm.JvmHeap CstUnitExt := {}) : CstUnitState :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

def cstUnitConstraintsObj (v : UInt64) : Jvm.HeapObj CstUnitExt :=
  .instance "androidx/compose/ui/unit/Constraints" [("value", .i64 v)]

def cstUnitConstraintsHeap (v : UInt64) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitConstraintsObj v] }

def cstUnitIntRectObj (l t r b : UInt32) : Jvm.HeapObj CstUnitExt :=
  .instance "androidx/compose/ui/unit/IntRect"
    [("left", .i32 l), ("top", .i32 t), ("right", .i32 r), ("bottom", .i32 b)]

def cstUnitIntRectHeap (l t r b : UInt32) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitIntRectObj l t r b] }

def cstUnitIntRectTwoHeap (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitIntRectObj l1 t1 r1 b1, cstUnitIntRectObj l2 t2 r2 b2] }

def cstUnitRectObj (l t r b : Float32) : Jvm.HeapObj CstUnitExt :=
  .instance "androidx/compose/ui/geometry/Rect"
    [("left", .f32 l), ("top", .f32 t), ("right", .f32 r), ("bottom", .f32 b)]

def cstUnitRectHeap (l t r b : Float32) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitRectObj l t r b] }

def cstUnitBiasObj (hb vb : Float32) : Jvm.HeapObj CstUnitExt :=
  .instance "androidx/compose/ui/BiasAlignment"
    [("horizontalBias", .f32 hb), ("verticalBias", .f32 vb)]

def cstUnitBiasHeap (hb vb : Float32) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitBiasObj hb vb] }

def cstUnitBiasTwoHeap (hb1 vb1 hb2 vb2 : Float32) : Jvm.JvmHeap CstUnitExt :=
  { objects := #[cstUnitBiasObj hb1 vb1, cstUnitBiasObj hb2 vb2] }

def cstUnitOffsetCompanionHeap : Jvm.JvmHeap CstUnitExt :=
  { objects := #[.instance "androidx/compose/ui/geometry/Offset$Companion" []] }

/-! ### Pure Mathematical Specification Models -/

/-- Exact 32-bit packing for `IntOffset` / `IntSize`. -/
def cstUnitPackI32Pair (hi lo : UInt32) : UInt64 :=
  (hi.toUInt64 <<< 32) ||| (lo.toUInt64 &&& 0xFFFFFFFF)

/-- Exact 32-bit float packing for `Offset` / `Size`. -/
def cstUnitPackF32Pair (hi lo : Float32) : UInt64 :=
  cstUnitPackI32Pair hi.toBits lo.toBits

/-- Unpack upper 32-bit integer component. -/
def cstUnitUnpackHiI32 (p : UInt64) : UInt32 :=
  (p >>> 32).toUInt32

/-- Unpack lower 32-bit integer component. -/
def cstUnitUnpackLoI32 (p : UInt64) : UInt32 :=
  p.toUInt32

/-- Unpack upper `Float32` component. -/
def cstUnitUnpackHiF32 (p : UInt64) : Float32 :=
  Float32.ofBits (cstUnitUnpackHiI32 p)

/-- Unpack lower `Float32` component. -/
def cstUnitUnpackLoF32 (p : UInt64) : Float32 :=
  Float32.ofBits (cstUnitUnpackLoI32 p)

/-- Java `Float.floatToIntBits(float)` (collapses NaN to canonical `0x7fc00000`). -/
def cstUnitFloatToIntBits (f : Float32) : UInt32 :=
  if f.isNaN then (0x7fc00000 : UInt32) else f.toBits

/-- Java `Float.compare(float, float)`. -/
def cstUnitFloatCompare (a b : Float32) : UInt32 :=
  if a < b then (4294967295 : UInt32)
  else if a > b then 1
  else
    let ba := cstUnitFloatToIntBits a
    let bb := cstUnitFloatToIntBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then (4294967295 : UInt32)
    else 1

/-- Java `Math.round(float)`. -/
def cstUnitMathRoundF32 (a : Float32) : UInt32 :=
  if a.isNaN then 0
  else Jvm.floatToI32 (a.toFloat + 0.5).floor

/-- Java `Math.round(double)`. -/
def cstUnitJavaMathRoundF64 (d : Float) : UInt64 :=
  if d.isNaN then 0
  else Jvm.floatToI64 (d + 0.5).floor

/-- Compose `MathHelpersKt.lerp(Int, Int, Float)`. -/
def cstUnitLerpI32 (start stop : UInt32) (fraction : Float32) : UInt32 :=
  start + (cstUnitJavaMathRoundF64 (Jvm.i32ToFloat (stop - start) * fraction.toFloat)).toUInt32

/-- Compose `IntSize.times(Int)` specification. -/
def cstUnitIntSizeTimes (size : UInt64) (factor : UInt32) : UInt64 :=
  cstUnitPackI32Pair (cstUnitUnpackHiI32 size * factor) (cstUnitUnpackLoI32 size * factor)

/-- Compose `Constraints.Infinity` (`Int.MAX_VALUE = 2147483647`). -/
def cstUnitInfinity : UInt32 := 2147483647

/-- Compose `ConstraintsKt.MaxDimensionsAndFocusMask` (`0xFFFFFFFE00000003`). -/
def cstUnitMaxDimensionsAndFocusMask : UInt64 := 18446744065119617027

/-- Compose `ConstraintsKt.indexToBitOffset(index)`. -/
def cstUnitIndexToBitOffset (index : UInt32) : UInt32 :=
  ((index &&& 1) <<< 1) + ((UInt32.ofBitVec ((index &&& 2).toBitVec.sshiftRight 1)) * 3)

/-- Compose `ConstraintsKt.bitOffsetToIndex(bitOffset)`. -/
def cstUnitBitOffsetToIndex (bitOffset : UInt32) : UInt32 :=
  UInt32.ofBitVec (bitOffset.toBitVec.sshiftRight 1) + (bitOffset &&& 1)

/-- Compose `ConstraintsKt.minHeightOffsets(bitOffset)`. -/
def cstUnitMinHeightOffsets (bitOffset : UInt32) : UInt32 :=
  15 + bitOffset

/-- Compose `ConstraintsKt.widthMask(bitOffset)`. -/
def cstUnitWidthMask (bitOffset : UInt32) : UInt32 :=
  ((1 : UInt32) <<< ((13 + bitOffset) &&& 31)) - 1

/-- Compose `ConstraintsKt.heightMask(bitOffset)`. -/
def cstUnitHeightMask (bitOffset : UInt32) : UInt32 :=
  ((1 : UInt32) <<< ((18 - bitOffset) &&& 31)) - 1

/-- Compose `Constraints.focusIndex` (`(value & 3L).toInt()`). -/
def cstUnitFocusIndex (v : UInt64) : UInt32 :=
  (v &&& 3).toUInt32

/-- Bit offset derived from packed `Constraints` value `v`. -/
def cstUnitBitOffsetOf (v : UInt64) : UInt32 :=
  cstUnitIndexToBitOffset (cstUnitFocusIndex v)

/-- Width mask derived from packed `Constraints` value `v`. -/
def cstUnitWidthMaskOf (v : UInt64) : UInt32 :=
  cstUnitWidthMask (cstUnitBitOffsetOf v)

/-- Height mask derived from packed `Constraints` value `v`. -/
def cstUnitHeightMaskOf (v : UInt64) : UInt32 :=
  cstUnitHeightMask (cstUnitBitOffsetOf v)

/-- Minimum-height shift offset derived from packed `Constraints` value `v`. -/
def cstUnitMinHeightOffsetOf (v : UInt64) : UInt32 :=
  cstUnitMinHeightOffsets (cstUnitBitOffsetOf v)

/-- Maximum-height shift offset derived from packed `Constraints` value `v`. -/
def cstUnitMaxHeightOffsetOf (v : UInt64) : UInt32 :=
  cstUnitMinHeightOffsetOf v + 31

/-- Pure specification of `Constraints.getMinWidth-impl`. -/
def cstUnitGetMinWidth (v : UInt64) : UInt32 :=
  (v >>> 2).toUInt32 &&& cstUnitWidthMaskOf v

/-- Encoded `maxWidth` field (`0` represents `Infinity`, otherwise `maxWidth + 1`). -/
def cstUnitGetMaxWidthEnc (v : UInt64) : UInt32 :=
  (v >>> 33).toUInt32 &&& cstUnitWidthMaskOf v

/-- Pure specification of `Constraints.getMaxWidth-impl`. -/
def cstUnitGetMaxWidth (v : UInt64) : UInt32 :=
  let enc := cstUnitGetMaxWidthEnc v
  if enc == 0 then cstUnitInfinity else enc - 1

/-- Pure specification of `Constraints.getMinHeight-impl`. -/
def cstUnitGetMinHeight (v : UInt64) : UInt32 :=
  (v >>> (cstUnitMinHeightOffsetOf v &&& 63).toUInt64).toUInt32 &&& cstUnitHeightMaskOf v

/-- Encoded `maxHeight` field (`0` represents `Infinity`, otherwise `maxHeight + 1`). -/
def cstUnitGetMaxHeightEnc (v : UInt64) : UInt32 :=
  (v >>> (cstUnitMaxHeightOffsetOf v &&& 63).toUInt64).toUInt32 &&& cstUnitHeightMaskOf v

/-- Pure specification of `Constraints.getMaxHeight-impl`. -/
def cstUnitGetMaxHeight (v : UInt64) : UInt32 :=
  let enc := cstUnitGetMaxHeightEnc v
  if enc == 0 then cstUnitInfinity else enc - 1

/-- Pure specification of `Constraints.getHasBoundedWidth-impl`. -/
def cstUnitHasBoundedWidth (v : UInt64) : Bool :=
  cstUnitGetMaxWidthEnc v != 0

/-- Pure specification of `Constraints.getHasBoundedHeight-impl`. -/
def cstUnitHasBoundedHeight (v : UInt64) : Bool :=
  cstUnitGetMaxHeightEnc v != 0

/-- Pure specification of `Constraints.getHasFixedWidth-impl`. -/
def cstUnitHasFixedWidth (v : UInt64) : Bool :=
  cstUnitGetMinWidth v == cstUnitGetMaxWidth v

/-- Pure specification of `Constraints.getHasFixedHeight-impl`. -/
def cstUnitHasFixedHeight (v : UInt64) : Bool :=
  cstUnitGetMinHeight v == cstUnitGetMaxHeight v

/-- Pure specification of `Constraints.isZero-impl`. -/
def cstUnitIsZero (v : UInt64) : Bool :=
  (cstUnitGetMaxWidthEnc v - 1 == 0) || (cstUnitGetMaxHeightEnc v - 1 == 0)

/-- Pure specification of `Constraints.toString-impl`. -/
def cstUnitConstraintsToString (v : UInt64) : String :=
  let maxW := cstUnitGetMaxWidth v
  let maxWStr := if maxW == cstUnitInfinity then "Infinity" else Jvm.i32ToDecimalString maxW
  let maxH := cstUnitGetMaxHeight v
  let maxHStr := if maxH == cstUnitInfinity then "Infinity" else Jvm.i32ToDecimalString maxH
  "Constraints(minWidth = " ++ Jvm.i32ToDecimalString (cstUnitGetMinWidth v) ++
    ", maxWidth = " ++ maxWStr ++
    ", minHeight = " ++ Jvm.i32ToDecimalString (cstUnitGetMinHeight v) ++
    ", maxHeight = " ++ maxHStr ++ ")"

/-- Pure specification of `ConstraintsKt.bitsNeedForSizeUnchecked(Int)`. -/
def cstUnitBitsNeedForSize (size : UInt32) : UInt32 :=
  if size.toBitVec.slt (8191 : UInt32).toBitVec then 13
  else if size.toBitVec.slt (32767 : UInt32).toBitVec then 15
  else if size.toBitVec.slt (65535 : UInt32).toBitVec then 16
  else if size.toBitVec.slt (262143 : UInt32).toBitVec then 18
  else 255

/-- Pure specification of `ConstraintsKt.maxAllowedForSize(Int)` (`none` when invalid). -/
def cstUnitMaxAllowedForSize? (size : UInt32) : Option UInt32 :=
  if size.toBitVec.slt (8191 : UInt32).toBitVec then some 262142
  else if size.toBitVec.slt (32767 : UInt32).toBitVec then some 65534
  else if size.toBitVec.slt (65535 : UInt32).toBitVec then some 32766
  else if size.toBitVec.slt (262143 : UInt32).toBitVec then some 8190
  else none

/-- Sign-extend a 32-bit word to 64 bits matching JVM `i2l`. -/
def cstUnitI2L (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (BitVec.signExtend 64 x.toBitVec)

/-- Encode a single max bound (`Infinity ↦ 0`, finite `m ↦ m + 1`) matching Compose's branchless mask. -/
def cstUnitEncodeMaxBound (m : UInt32) : UInt32 :=
  let t := m + 1
  t &&& (UInt32.ofBitVec (t.toBitVec.sshiftRight 31) ^^^ 4294967295)

/-- Raw 64-bit payload computed by `ConstraintsKt.createConstraints` once the 31-bit budget holds. -/
def cstUnitCreateConstraintsRaw (minW maxW minH maxH : UInt32) : UInt64 :=
  let widthVal := if maxW == cstUnitInfinity then minW else maxW
  let widthBits := cstUnitBitsNeedForSize widthVal
  let maxWVal := cstUnitEncodeMaxBound maxW
  let maxHVal := cstUnitEncodeMaxBound maxH
  let bitOffset := widthBits - 13
  let focusIndex := cstUnitBitOffsetToIndex bitOffset
  let minHOff := cstUnitMinHeightOffsets bitOffset
  let maxHOff := minHOff + 31
  cstUnitI2L focusIndex |||
    (cstUnitI2L minW <<< ((2 : UInt32) &&& 63).toUInt64) |||
    (cstUnitI2L maxWVal <<< ((33 : UInt32) &&& 63).toUInt64) |||
    (cstUnitI2L minH <<< (minHOff &&& 63).toUInt64) |||
    (cstUnitI2L maxHVal <<< (maxHOff &&& 63).toUInt64)

/-- Budget predicate for `ConstraintsKt.createConstraints`: `widthBits + heightBits ≤ 31`. -/
def cstUnitConstraintsFitsBudget (minW maxW minH maxH : UInt32) : Bool :=
  let heightVal := if maxH == cstUnitInfinity then minH else maxH
  let heightBits := cstUnitBitsNeedForSize heightVal
  let widthVal := if maxW == cstUnitInfinity then minW else maxW
  let widthBits := cstUnitBitsNeedForSize widthVal
  (widthBits + heightBits).toBitVec.sle (31 : UInt32).toBitVec

/-- Valid-bounds predicate for `ConstraintsKt.Constraints` and `Constraints.copy`. -/
def cstUnitValidBounds (minW maxW minH maxH : UInt32) : Bool :=
  !maxW.toBitVec.slt minW.toBitVec &&
  !maxH.toBitVec.slt minH.toBitVec &&
  !minW.toBitVec.slt 0#32 &&
  !minH.toBitVec.slt 0#32

/-- Total specification of `ConstraintsKt.createConstraints` (`none` when budget exceeded). -/
def cstUnitCreateConstraints? (minW maxW minH maxH : UInt32) : Option UInt64 :=
  if cstUnitConstraintsFitsBudget minW maxW minH maxH then
    some (cstUnitCreateConstraintsRaw minW maxW minH maxH)
  else none

/-- Total specification of `ConstraintsKt.Constraints` (`none` when bounds invalid or budget exceeded). -/
def cstUnitConstraints? (minW maxW minH maxH : UInt32) : Option UInt64 :=
  if cstUnitValidBounds minW maxW minH maxH then
    cstUnitCreateConstraints? minW maxW minH maxH
  else none

/-- Two-step signed 32-bit clamping matching Kotlin `fastCoerceIn(min, max)` as compiled in `ConstraintsKt`. -/
def cstUnitFastCoerceIn (v lo hi : UInt32) : UInt32 :=
  let v1 := if v.toBitVec.slt lo.toBitVec then lo else v
  if hi.toBitVec.slt v1.toBitVec then hi else v1

/-- Signed 32-bit `fastCoerceAtLeast(0)`. -/
def cstUnitCoerceAtLeast0 (v : UInt32) : UInt32 :=
  if (0#32).sle v.toBitVec then v else 0

/-- Pure specification of `ConstraintsKt.addMaxWithMinimum(max, value)`. -/
def cstUnitAddMaxWithMinimum (maxVal delta : UInt32) : UInt32 :=
  if maxVal == cstUnitInfinity then maxVal
  else cstUnitCoerceAtLeast0 (maxVal + delta)

/-- Pure specification of `ConstraintsKt.constrainWidth`. -/
def cstUnitConstrainWidth (c : UInt64) (w : UInt32) : UInt32 :=
  cstUnitFastCoerceIn w (cstUnitGetMinWidth c) (cstUnitGetMaxWidth c)

/-- Pure specification of `ConstraintsKt.constrainHeight`. -/
def cstUnitConstrainHeight (c : UInt64) (h : UInt32) : UInt32 :=
  cstUnitFastCoerceIn h (cstUnitGetMinHeight c) (cstUnitGetMaxHeight c)

/-- Pure specification of `ConstraintsKt.constrain(IntSize)`. -/
def cstUnitConstrainSize (c size : UInt64) : UInt64 :=
  cstUnitPackI32Pair
    (cstUnitConstrainWidth c (cstUnitUnpackHiI32 size))
    (cstUnitConstrainHeight c (cstUnitUnpackLoI32 size))

/-- Pure specification of `ConstraintsKt.constrain(Constraints)`. -/
def cstUnitConstrainConstraints? (c other : UInt64) : Option UInt64 :=
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  cstUnitConstraints?
    (cstUnitFastCoerceIn (cstUnitGetMinWidth other) minW maxW)
    (cstUnitFastCoerceIn (cstUnitGetMaxWidth other) minW maxW)
    (cstUnitFastCoerceIn (cstUnitGetMinHeight other) minH maxH)
    (cstUnitFastCoerceIn (cstUnitGetMaxHeight other) minH maxH)

/-- Pure specification of `ConstraintsKt.isSatisfiedBy(IntSize)`. -/
def cstUnitIsSatisfiedBy (c size : UInt64) : Bool :=
  let w := cstUnitUnpackHiI32 size
  let h := cstUnitUnpackLoI32 size
  (cstUnitGetMinWidth c).toBitVec.sle w.toBitVec &&
  w.toBitVec.sle (cstUnitGetMaxWidth c).toBitVec &&
  (cstUnitGetMinHeight c).toBitVec.sle h.toBitVec &&
  h.toBitVec.sle (cstUnitGetMaxHeight c).toBitVec

/-- Pure specification of `ConstraintsKt.offset(horizontal, vertical)`. -/
def cstUnitOffset? (c : UInt64) (horizontal vertical : UInt32) : Option UInt64 :=
  cstUnitConstraints?
    (cstUnitCoerceAtLeast0 (cstUnitGetMinWidth c + horizontal))
    (cstUnitAddMaxWithMinimum (cstUnitGetMaxWidth c) horizontal)
    (cstUnitCoerceAtLeast0 (cstUnitGetMinHeight c + vertical))
    (cstUnitAddMaxWithMinimum (cstUnitGetMaxHeight c) vertical)

/-- Pure specification of `BiasAlignment.align` keeping all `Float32` arithmetic symbolic. -/
def cstUnitBiasAlign (hBias vBias : Float32) (size space : UInt64) (isLtr : Bool) : UInt64 :=
  let centerX : Float32 :=
    Jvm.i32ToFloat32 (cstUnitUnpackHiI32 space - cstUnitUnpackHiI32 size) / Float32.ofBits 1073741824
  let centerY : Float32 :=
    Jvm.i32ToFloat32 (cstUnitUnpackLoI32 space - cstUnitUnpackLoI32 size) / Float32.ofBits 1073741824
  let resolvedH : Float32 :=
    if isLtr then hBias else Jvm.i32ToFloat32 4294967295 * hBias
  let x : Float32 := centerX * (Jvm.i32ToFloat32 1 + resolvedH)
  let y : Float32 := centerY * (Jvm.i32ToFloat32 1 + vBias)
  cstUnitPackI32Pair (cstUnitMathRoundF32 x) (cstUnitMathRoundF32 y)

/-- Pure specification of `BiasAlignment.hashCode`. -/
def cstUnitBiasHashCode (hBias vBias : Float32) : UInt32 :=
  cstUnitFloatToIntBits hBias * 31 + cstUnitFloatToIntBits vBias

/-- Pure specification of `BiasAlignment.equals` on two instances' fields. -/
def cstUnitBiasEqualsFields (hb1 vb1 hb2 vb2 : Float32) : Bool :=
  (cstUnitFloatCompare hb1 hb2 == 0) && (cstUnitFloatCompare vb1 vb2 == 0)

/-- Pure specification of `BiasAlignment.toString` parameterized by `Float32` formatting. -/
def cstUnitBiasToString (formatF32 : Float32 → String) (hb vb : Float32) : String :=
  "BiasAlignment(horizontalBias=" ++ formatF32 hb ++ ", verticalBias=" ++ formatF32 vb ++ ")"

/-! ### Bridge to `ComposeJvm.Layout.Constraints` -/

/-- Lift a packed 64-bit Jetpack Compose `Constraints` payload into `ComposeJvm.Layout.Constraints`. -/
def cstUnitToLayoutConstraints (v : UInt64) : ComposeJvm.Layout.Constraints :=
  { minWidth := Int.ofNat (cstUnitGetMinWidth v).toNat
    maxWidth := Int.ofNat (cstUnitGetMaxWidth v).toNat
    minHeight := Int.ofNat (cstUnitGetMinHeight v).toNat
    maxHeight := Int.ofNat (cstUnitGetMaxHeight v).toNat }

/-- Lift a packed 64-bit `IntSize` into `ComposeJvm.Layout.LayoutSize` via signed 32-bit ints. -/
def cstUnitToLayoutSize (sz : UInt64) : ComposeJvm.Layout.LayoutSize :=
  { width := (cstUnitUnpackHiI32 sz).toBitVec.toInt
    height := (cstUnitUnpackLoI32 sz).toBitVec.toInt }

/-! ### Self-Contained JVM Hooks (Fast Method-First Dispatch) -/

private def cstUnitIsInstance (h : Jvm.JvmHeap CstUnitExt) (cls : String) (v : CstUnitVal) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def cstUnitReadField? (h : Jvm.JvmHeap CstUnitExt) (cls field : String) (v : CstUnitVal) :
    Option CstUnitVal :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then
        (fields.find? (fun (f, _) => f == field)).map Prod.snd
      else none
    | _ => none
  | _ => none

private def cstUnitReadI32Field? (h : Jvm.JvmHeap CstUnitExt) (cls field : String) (v : CstUnitVal) :
    Option UInt32 :=
  match cstUnitReadField? h cls field v with
  | some (.i32 x) => some x
  | _ => none

private def cstUnitReadF32Field? (h : Jvm.JvmHeap CstUnitExt) (cls field : String) (v : CstUnitVal) :
    Option Float32 :=
  match cstUnitReadField? h cls field v with
  | some (.f32 x) => some x
  | _ => none

private def cstUnitReadI64Field? (h : Jvm.JvmHeap CstUnitExt) (cls field : String) (v : CstUnitVal) :
    Option UInt64 :=
  match cstUnitReadField? h cls field v with
  | some (.i64 x) => some x
  | _ => none

private def cstUnitConstraintsEqualsImpl (h : Jvm.JvmHeap CstUnitExt) (v : UInt64)
    (other : CstUnitVal) : Option UInt32 :=
  match other with
  | .null => some 0
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance "androidx/compose/ui/unit/Constraints" fields) =>
      match (fields.find? (fun (f, _) => f == "value")).map Prod.snd with
      | some (.i64 q) => some (if v == q then 1 else 0)
      | _ => none
    | some _ => some 0
    | none => none
  | .boxedBool _ | .boxedByte _ | .boxedInt _ | .boxedLong _
  | .boxedUByte _ | .boxedUInt _ | .boxedULong _
  | .pair _ _ | .str _ | .classRef _ | .strArr _ | .ext _ => some 0
  | _ => none

/-- Parameterized self-contained JVM hooks for all seven Compose classes (method-first dispatch). -/
def mkCstUnitHooks (formatF32 : Float32 → String := toString) : Jvm.JvmHooks CstUnitExt Unit where
  beqExt := cstUnitBeqExt
  beqRefExt a b := some (cstUnitBeqExt a b)
  extDisjointFromHeap _ := true
  formatConcatArgExt _ _ v :=
    match v with
    | .f32 f => some (formatF32 f)
    | _ => none
  resolveStatic _ cls field desc :=
    match field with
    | "Companion" =>
      if cls == "androidx/compose/ui/unit/IntOffset" &&
         desc == "Landroidx/compose/ui/unit/IntOffset$Companion;" then
        some (.ext .intOffsetCompanion)
      else none
    | "Ltr" =>
      if cls == "androidx/compose/ui/unit/LayoutDirection" &&
         desc == "Landroidx/compose/ui/unit/LayoutDirection;" then
        some (.ext .layoutDirLtr)
      else none
    | _ => none
  stepNewClass st cls :=
    if cls == "androidx/compose/ui/unit/Constraints" then
      let (addr, h') := st.jvmHeap.allocFast (cstUnitConstraintsObj 0)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/ui/unit/Constraints$Companion" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/ui/unit/IntRect" then
      let (addr, h') := st.jvmHeap.allocFast (cstUnitIntRectObj 0 0 0 0)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/ui/geometry/Rect" then
      let z := Float32.ofBits 0
      let (addr, h') := st.jvmHeap.allocFast (cstUnitRectObj z z z z)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/ui/BiasAlignment" then
      let z := Float32.ofBits 0
      let (addr, h') := st.jvmHeap.allocFast (cstUnitBiasObj z z)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "java/lang/IllegalArgumentException" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .str "")])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/KotlinNothingValueException" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial st cls method desc :=
    if method != "<init>" then .inr none
    else match desc, st.stack with
    | "()V", .heapRef addr :: rest =>
      if cls == "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else if cls == "androidx/compose/ui/geometry/Offset$Companion" ||
              cls == "kotlin/KotlinNothingValueException" then
        if cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      else .inr none
    | "(J)V", .i64 v :: .heapRef addr :: rest =>
      if cls == "androidx/compose/ui/unit/Constraints" &&
         cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (cstUnitConstraintsObj v)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", _marker :: .heapRef addr :: rest =>
      if cls == "androidx/compose/ui/unit/Constraints$Companion" &&
         cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "(IIII)V", b :: r :: t :: l :: .heapRef addr :: rest =>
      if cls == "androidx/compose/ui/unit/IntRect" then
        match l.asI32?, t.asI32?, r.asI32?, b.asI32? with
        | some vl, some vt, some vr, some vb =>
          if cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr (cstUnitIntRectObj vl vt vr vb)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _, _ => .inr none
      else .inr none
    | "(FFFF)V", b :: r :: t :: l :: .heapRef addr :: rest =>
      if cls == "androidx/compose/ui/geometry/Rect" then
        match l.asF32?, t.asF32?, r.asF32?, b.asF32? with
        | some vl, some vt, some vr, some vb =>
          if cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr (cstUnitRectObj vl vt vr vb)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _, _ => .inr none
      else .inr none
    | "(FF)V", vb :: hb :: .heapRef addr :: rest =>
      if cls == "androidx/compose/ui/BiasAlignment" then
        match hb.asF32?, vb.asF32? with
        | some vhb, some vvb =>
          if cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
            let h' := st.jvmHeap.setFast addr (cstUnitBiasObj vhb vvb)
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      else .inr none
    | "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      if cls == "java/lang/IllegalArgumentException" &&
         cstUnitIsInstance st.jvmHeap cls (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance cls [("detailMessage", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match method with
    | "unbox-impl" =>
      match desc, st.stack with
      | "()J", recv :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          match cstUnitReadI64Field? st.jvmHeap cls "value" recv with
          | some v => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "getZero-nOcc-ac" =>
      match desc, st.stack with
      | "()J", .ext .intOffsetCompanion :: rest =>
        if cls == "androidx/compose/ui/unit/IntOffset$Companion" then
          .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
        else .inr none
      | _, _ => .inr none
    | "getLeft" =>
      match desc, st.stack with
      | "()I", recv :: rest =>
        match cstUnitReadI32Field? st.jvmHeap "androidx/compose/ui/unit/IntRect" "left" recv with
        | some x => if cls == "androidx/compose/ui/unit/IntRect" then
            .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest }) else .inr none
        | none => .inr none
      | "()F", recv :: rest =>
        match cstUnitReadF32Field? st.jvmHeap "androidx/compose/ui/geometry/Rect" "left" recv with
        | some x => if cls == "androidx/compose/ui/geometry/Rect" then
            .inl (some { st with pc := st.pc + 1, stack := .f32 x :: rest }) else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "getTop" =>
      match desc, st.stack with
      | "()I", recv :: rest =>
        match cstUnitReadI32Field? st.jvmHeap "androidx/compose/ui/unit/IntRect" "top" recv with
        | some x => if cls == "androidx/compose/ui/unit/IntRect" then
            .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest }) else .inr none
        | none => .inr none
      | "()F", recv :: rest =>
        match cstUnitReadF32Field? st.jvmHeap "androidx/compose/ui/geometry/Rect" "top" recv with
        | some x => if cls == "androidx/compose/ui/geometry/Rect" then
            .inl (some { st with pc := st.pc + 1, stack := .f32 x :: rest }) else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "getRight" =>
      match desc, st.stack with
      | "()I", recv :: rest =>
        match cstUnitReadI32Field? st.jvmHeap "androidx/compose/ui/unit/IntRect" "right" recv with
        | some x => if cls == "androidx/compose/ui/unit/IntRect" then
            .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest }) else .inr none
        | none => .inr none
      | "()F", recv :: rest =>
        match cstUnitReadF32Field? st.jvmHeap "androidx/compose/ui/geometry/Rect" "right" recv with
        | some x => if cls == "androidx/compose/ui/geometry/Rect" then
            .inl (some { st with pc := st.pc + 1, stack := .f32 x :: rest }) else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "getBottom" =>
      match desc, st.stack with
      | "()I", recv :: rest =>
        match cstUnitReadI32Field? st.jvmHeap "androidx/compose/ui/unit/IntRect" "bottom" recv with
        | some x => if cls == "androidx/compose/ui/unit/IntRect" then
            .inl (some { st with pc := st.pc + 1, stack := .i32 x :: rest }) else .inr none
        | none => .inr none
      | "()F", recv :: rest =>
        match cstUnitReadF32Field? st.jvmHeap "androidx/compose/ui/geometry/Rect" "bottom" recv with
        | some x => if cls == "androidx/compose/ui/geometry/Rect" then
            .inl (some { st with pc := st.pc + 1, stack := .f32 x :: rest }) else .inr none
        | none => .inr none
      | _, _ => .inr none
    | "copy" =>
      match desc, st.stack with
      | "(FF)Landroidx/compose/ui/BiasAlignment;", vb :: hb :: recv :: rest =>
        match hb.asF32?, vb.asF32? with
        | some vhb, some vvb =>
          if cls == "androidx/compose/ui/BiasAlignment" &&
             cstUnitIsInstance st.jvmHeap cls recv then
            let (addr, h') := st.jvmHeap.allocFast (cstUnitBiasObj vhb vvb)
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
          else .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match method with
    | "constructor-impl" =>
      match desc, st.stack with
      | "(J)J", .i64 p :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" ||
           cls == "androidx/compose/ui/unit/IntOffset" ||
           cls == "androidx/compose/ui/unit/IntSize" ||
           cls == "androidx/compose/ui/geometry/Offset" ||
           cls == "androidx/compose/ui/geometry/Size" then
          .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
        else .inr none
      | _, _ => .inr none
    | "getX-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 p :: rest =>
        if cls == "androidx/compose/ui/unit/IntOffset" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitUnpackHiI32 p) :: rest })
        else .inr none
      | _, _ => .inr none
    | "getY-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 p :: rest =>
        if cls == "androidx/compose/ui/unit/IntOffset" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitUnpackLoI32 p) :: rest })
        else .inr none
      | _, _ => .inr none
    | "getMinWidth-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitGetMinWidth v) :: rest })
        else .inr none
      | _, _ => .inr none
    | "getMaxWidth-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitGetMaxWidth v) :: rest })
        else .inr none
      | _, _ => .inr none
    | "getMinHeight-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitGetMinHeight v) :: rest })
        else .inr none
      | _, _ => .inr none
    | "getMaxHeight-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitGetMaxHeight v) :: rest })
        else .inr none
      | _, _ => .inr none
    | "copy-Zbe2FdA" =>
      match desc, st.stack with
      | "(JIIII)J", maxH :: minH :: maxW :: minW :: .i64 _v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          match minW.asI32?, maxW.asI32?, minH.asI32?, maxH.asI32? with
          | some vnW, some vxW, some vnH, some vxH =>
            match cstUnitConstraints? vnW vxW vnH vxH with
            | some packed => .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
            | none => .inr none
          | _, _, _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "toString-impl" =>
      match desc, st.stack with
      | "(J)Ljava/lang/String;", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .str (cstUnitConstraintsToString v) :: rest })
        else .inr none
      | _, _ => .inr none
    | "hashCode-impl" =>
      match desc, st.stack with
      | "(J)I", .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          .inl (some { st with pc := st.pc + 1, stack := .i32 (v ^^^ (v >>> 32)).toUInt32 :: rest })
        else .inr none
      | _, _ => .inr none
    | "equals-impl" =>
      match desc, st.stack with
      | "(JLjava/lang/Object;)Z", other :: .i64 v :: rest =>
        if cls == "androidx/compose/ui/unit/Constraints" then
          match cstUnitConstraintsEqualsImpl st.jvmHeap v other with
          | some b => .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "bitsNeedForSizeUnchecked" =>
      match desc, st.stack with
      | "(I)I", sz :: rest =>
        if cls == "androidx/compose/ui/unit/ConstraintsKt" then
          match sz.asI32? with
          | some vsz =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitBitsNeedForSize vsz) :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "createConstraints" =>
      match desc, st.stack with
      | "(IIII)J", maxH :: minH :: maxW :: minW :: rest =>
        if cls == "androidx/compose/ui/unit/ConstraintsKt" then
          match minW.asI32?, maxW.asI32?, minH.asI32?, maxH.asI32? with
          | some vnW, some vxW, some vnH, some vxH =>
            match cstUnitCreateConstraints? vnW vxW vnH vxH with
            | some packed => .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
            | none => .inr none
          | _, _, _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "Constraints" =>
      match desc, st.stack with
      | "(IIII)J", maxH :: minH :: maxW :: minW :: rest =>
        if cls == "androidx/compose/ui/unit/ConstraintsKt" then
          match minW.asI32?, maxW.asI32?, minH.asI32?, maxH.asI32? with
          | some vnW, some vxW, some vnH, some vxH =>
            match cstUnitConstraints? vnW vxW vnH vxH with
            | some packed => .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
            | none => .inr none
          | _, _, _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "offset-NN6Ew-U" =>
      match desc, st.stack with
      | "(JII)J", vert :: horiz :: .i64 c :: rest =>
        if cls == "androidx/compose/ui/unit/ConstraintsKt" then
          match horiz.asI32?, vert.asI32? with
          | some vh, some vv =>
            match cstUnitOffset? c vh vv with
            | some packed => .inl (some { st with pc := st.pc + 1, stack := .i64 packed :: rest })
            | none => .inr none
          | _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "times-YEO4UFw" =>
      match desc, st.stack with
      | "(JI)J", factor :: .i64 sz :: rest =>
        if cls == "androidx/compose/ui/unit/IntSize" then
          match factor.asI32? with
          | some vf =>
            .inl (some { st with pc := st.pc + 1, stack := .i64 (cstUnitIntSizeTimes sz vf) :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "IntRect-VbeCjmY" =>
      match desc, st.stack with
      | "(JJ)Landroidx/compose/ui/unit/IntRect;", .i64 sz :: .i64 off :: rest =>
        if cls == "androidx/compose/ui/unit/IntRectKt" then
          let x := cstUnitUnpackHiI32 off
          let y := cstUnitUnpackLoI32 off
          let w := cstUnitUnpackHiI32 sz
          let h := cstUnitUnpackLoI32 sz
          let (addr, h') := st.jvmHeap.allocFast (cstUnitIntRectObj x y (x + w) (y + h))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | "lerp" =>
      match desc, st.stack with
      | "(IIF)I", f :: b :: a :: rest =>
        if cls == "androidx/compose/ui/util/MathHelpersKt" then
          match a.asI32?, b.asI32?, f.asF32? with
          | some va, some vb, some vf =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitLerpI32 va vb vf) :: rest })
          | _, _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "hashCode" =>
      match desc, st.stack with
      | "(F)I", a :: rest =>
        if cls == "java/lang/Float" then
          match a.asF32? with
          | some va =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitFloatToIntBits va) :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "compare" =>
      match desc, st.stack with
      | "(FF)I", b :: a :: rest =>
        if cls == "java/lang/Float" then
          match a.asF32?, b.asF32? with
          | some va, some vb =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitFloatCompare va vb) :: rest })
          | _, _ => .inr none
        else .inr none
      | _, _ => .inr none
    | "round" =>
      match desc, st.stack with
      | "(F)I", a :: rest =>
        if cls == "java/lang/Math" then
          match a.asF32? with
          | some va =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (cstUnitMathRoundF32 va) :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "valueOf" =>
      match desc, st.stack with
      | "(I)Ljava/lang/String;", a :: rest =>
        if cls == "java/lang/String" then
          match a.asI32? with
          | some va =>
            .inl (some { st with pc := st.pc + 1, stack := .str (Jvm.i32ToDecimalString va) :: rest })
          | none => .inr none
        else .inr none
      | _, _ => .inr none
    | "trimIndent" =>
      match desc, st.stack with
      | "(Ljava/lang/String;)Ljava/lang/String;", .str s :: rest =>
        if cls == "kotlin/text/StringsKt" then
          .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none

abbrev cstUnitHooks : Jvm.JvmHooks CstUnitExt Unit := mkCstUnitHooks

local instance (formatF32 : Float32 → String) :
    Jvm.HasDefaultIsZero (mkCstUnitHooks formatF32) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cstUnitHooks := ⟨rfl⟩

/-! ### Bit-Level & Arithmetic Helper Lemmas -/

private theorem cstUnit_sext_u32_shl32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64 =
      a.toUInt64 <<< 32 := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) <<<
          ((32 : UInt32) &&& 63).toUInt64).toBitVec =
        BitVec.signExtend 64 a.toBitVec <<< (32 : Nat) := rfl
  have h2 : (a.toUInt64 <<< 32).toBitVec = BitVec.setWidth 64 a.toBitVec <<< (32 : Nat) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_shiftLeft, hlt]
  · have hlt2 : i - 32 < 32 := by omega
    simp [BitVec.getElem_shiftLeft, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt, hlt2]

private theorem cstUnit_sext_u32_and_low32 (a : UInt32) :
    UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295 =
      a.toUInt64 &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  have h1 :
      (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec) &&& 4294967295).toBitVec =
        BitVec.signExtend 64 a.toBitVec &&& (4294967295#64) := rfl
  have h2 :
      (a.toUInt64 &&& 0xFFFFFFFF).toBitVec =
        BitVec.setWidth 64 a.toBitVec &&& (4294967295#64) := rfl
  rw [h1, h2]
  ext i hi
  by_cases hlt : i < 32
  · simp [BitVec.getElem_and, BitVec.getElem_signExtend, BitVec.getElem_setWidth, hlt]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]
      simp [hlt]
    simp only [BitVec.getElem_and, hmask, Bool.and_false]

private theorem cstUnit_toUInt64_and_low32 (a : UInt32) :
    a.toUInt64 = a.toUInt64 &&& 0xFFFFFFFF := by
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change (BitVec.setWidth 64 a.toBitVec)[i] = (BitVec.setWidth 64 a.toBitVec &&& 4294967295#64)[i]
  by_cases hlt : i < 32
  · have hmask : (4294967295#64)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
    simp [BitVec.getElem_and, hmask]
  · have hmask : (4294967295#64)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
    have h0 : a.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge a.toBitVec i (by omega)
    simp [BitVec.getElem_and, BitVec.getElem_setWidth, hmask, h0]

private theorem cstUnit_pack_raw (hi lo : UInt32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 hi.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec (BitVec.signExtend 64 lo.toBitVec) &&& 4294967295) =
      cstUnitPackI32Pair hi lo := by
  rw [cstUnit_sext_u32_shl32, cstUnit_sext_u32_and_low32]
  rfl

private theorem cstUnit_pack_fused (hi lo : UInt32) :
    (UInt64.ofBitVec (BitVec.signExtend 64 hi.toBitVec) <<< ((32 : UInt32) &&& 63).toUInt64) |||
      lo.toUInt64 =
      cstUnitPackI32Pair hi lo := by
  rw [cstUnit_sext_u32_shl32, cstUnit_toUInt64_and_low32 lo]
  rfl

private theorem cstUnit_lshr32_toUInt32 (p : UInt64) :
    (UInt64.ofBitVec (p.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      cstUnitUnpackHiI32 p := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec.sshiftRight 32).setWidth 32).getLsbD i =
    ((p.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬(64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem cstUnit_and_low32_toUInt32 (p : UInt64) :
    (p &&& 4294967295).toUInt32 = cstUnitUnpackLoI32 p := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((p.toBitVec &&& (4294967295#64)).setWidth 32).getLsbD i =
    (p.toBitVec.setWidth 32).getLsbD i
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (2 ^ 32 - 1) i = true
    rw [Nat.testBit_two_pow_sub_one]; simp [hi]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hmask, Bool.and_true]

private theorem cstUnit_unpackHi_pack (hi lo : UInt32) :
    cstUnitUnpackHiI32 (cstUnitPackI32Pair hi lo) = hi := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  change ((((hi.toBitVec.setWidth 64 <<< 32) |||
    (lo.toBitVec.setWidth 64 &&& 4294967295#64)) >>> 32).setWidth 32).getLsbD i =
      hi.toBitVec.getLsbD i
  have hmask : (4294967295#64).getLsbD (32 + i) = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (2 ^ 32 - 1) (32 + i) = false
    rw [Nat.testBit_two_pow_sub_one]; simp
  have h1 : 32 + i < 64 := by omega
  have h2 : ¬(32 + i < 32) := by omega
  have h3 : 32 + i - 32 = i := by omega
  have h4 : i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hiLt, h1, h2, h3, h4, hmask,
    decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_false, Bool.or_false]

private theorem cstUnit_unpackLo_pack (hi lo : UInt32) :
    cstUnitUnpackLoI32 (cstUnitPackI32Pair hi lo) = lo := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hiLt
  change (((hi.toBitVec.setWidth 64 <<< 32) |||
    (lo.toBitVec.setWidth 64 &&& 4294967295#64)).setWidth 32).getLsbD i =
      lo.toBitVec.getLsbD i
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (2 ^ 32 - 1) i = true
    rw [Nat.testBit_two_pow_sub_one]; simp [hiLt]
  have hlt64 : i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_and, hiLt, hlt64, hmask, decide_true, Bool.not_true, Bool.false_and,
    Bool.false_or, Bool.and_true, Bool.true_and]

private theorem cstUnit_getCenter_eq (sz : UInt64) :
    (UInt64.ofBitVec (sz.toBitVec.sshiftRight ((33 : UInt32) &&& 63).toNat) <<<
        ((32 : UInt32) &&& 63).toUInt64) |||
      (UInt64.ofBitVec
          ((sz <<< ((32 : UInt32) &&& 63).toUInt64).toBitVec.sshiftRight
            ((33 : UInt32) &&& 63).toNat) &&& 4294967295) =
      cstUnitPackI32Pair
        (UInt32.ofBitVec ((cstUnitUnpackHiI32 sz).toBitVec.sshiftRight 1))
        (UInt32.ofBitVec ((cstUnitUnpackLoI32 sz).toBitVec.sshiftRight 1)) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hlt : i < 32
  · have hmask : (4294967295#64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
    change ((sz.toBitVec.sshiftRight 33 <<< 32) |||
        ((sz.toBitVec <<< 32).sshiftRight 33 &&& 4294967295#64)).getLsbD i =
      (((((sz.toBitVec >>> 32).setWidth 32).sshiftRight 1).setWidth 64 <<< 32) |||
        (((sz.toBitVec.setWidth 32).sshiftRight 1).setWidth 64 &&& 4294967295#64)).getLsbD i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hmask,
      hlt, Bool.and_true, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_sshiftRight]
    by_cases h31 : i < 31
    · have ha : 33 + i < 64 := by omega
      have hb : ¬(33 + i < 32) := by omega
      have hc : 33 + i - 32 = 1 + i := by omega
      have hd : 1 + i < 32 := by omega
      have he : ¬(64 ≤ i) := by omega
      have hf : ¬(32 ≤ i) := by omega
      simp [ha, hb, hc, hd, he, hf]
    · have hi31 : i = 31 := by omega
      subst hi31
      simp [BitVec.msb_eq_getLsbD_last]
  · have hmask : (4294967295#64).getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 32 - 1) i = false
      rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
    change ((sz.toBitVec.sshiftRight 33 <<< 32) |||
        ((sz.toBitVec <<< 32).sshiftRight 33 &&& 4294967295#64)).getLsbD i =
      (((((sz.toBitVec >>> 32).setWidth 32).sshiftRight 1).setWidth 64 <<< 32) |||
        (((sz.toBitVec.setWidth 32).sshiftRight 1).setWidth 64 &&& 4294967295#64)).getLsbD i
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, hmask,
      Bool.and_false, Bool.or_false, hi, hlt, decide_true, decide_false, Bool.not_false,
      Bool.true_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight,
      BitVec.getLsbD_ushiftRight]
    by_cases h63 : i < 63
    · have ha : 33 + (i - 32) < 64 := by omega
      have hb : 1 + (i - 32) < 32 := by omega
      have hc : 32 + (1 + (i - 32)) = 33 + (i - 32) := by omega
      have hd : ¬(64 ≤ i - 32) := by omega
      have he : ¬(32 ≤ i - 32) := by omega
      have hg : i - 32 < 64 := by omega
      simp [ha, hb, hc, hd, he, hg]
    · have hi63 : i = 63 := by omega
      subst hi63
      simp [BitVec.msb_eq_getLsbD_last]

/-- Signed right shift of a `UInt64` masked to the low `m` bits equals logical right shift whenever
`k + m ≤ 64`. -/
private theorem cstUnit_sshiftRight_and_mask (v : UInt64) (k m : Nat) (hkm : k + m ≤ 64)
    (hm : m ≤ 31) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight k)).toUInt32 &&& (((1 : UInt32) <<< m.toUInt32) - 1) =
      (v >>> k.toUInt64).toUInt32 &&& (((1 : UInt32) <<< m.toUInt32) - 1) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hpow : (((1 : UInt32) <<< m.toUInt32) - 1).toNat = 2 ^ m - 1 := by
    have hmLt32 : m < 2 ^ 32 := Nat.lt_of_le_of_lt hm (by decide)
    have hm32 : m % 32 = m := Nat.mod_eq_of_lt (by omega)
    have hlt2 : 2 ^ m < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h1 : ((1 : UInt32) <<< m.toUInt32).toNat = 2 ^ m := by
      change (1 <<< (m % 2 ^ 32 % 32)) % 2 ^ 32 = 2 ^ m
      rw [Nat.mod_eq_of_lt hmLt32, hm32, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt2]
    have hle1 : (1 : UInt32) ≤ ((1 : UInt32) <<< m.toUInt32) := by
      change (1 : Nat) ≤ ((1 : UInt32) <<< m.toUInt32).toNat
      omega
    rw [UInt32.toNat_sub_of_le _ _ hle1, h1]
    rfl
  have hmaskBit : ((((1 : UInt32) <<< m.toUInt32) - 1).toBitVec).getLsbD i = decide (i < m) := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (((1 : UInt32) <<< m.toUInt32) - 1).toNat i = decide (i < m)
    rw [hpow, Nat.testBit_two_pow_sub_one]
  change (((v.toBitVec.sshiftRight k).setWidth 32) &&&
      (((1 : UInt32) <<< m.toUInt32) - 1).toBitVec).getLsbD i =
    (((v.toBitVec >>> (k % 2 ^ 64 % 64)).setWidth 32) &&&
      (((1 : UInt32) <<< m.toUInt32) - 1).toBitVec).getLsbD i
  simp only [BitVec.getLsbD_and, hmaskBit]
  by_cases him : i < m
  · have hki : k + i < 64 := by omega
    have hklt : k < 64 := by omega
    have hklt64 : k < 2 ^ 64 := Nat.lt_of_lt_of_le hklt (by decide)
    have hkmod : k % 2 ^ 64 % 64 = k := by
      rw [Nat.mod_eq_of_lt hklt64, Nat.mod_eq_of_lt hklt]
    have hnot64 : ¬(64 ≤ i) := by omega
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
      hi, him, hki, hkmod, hnot64, decide_true, decide_false, Bool.not_false, Bool.true_and,
      ↓reduceIte]
  · simp [him]

/-- Focus index `(v &&& 3).toUInt32` takes one of the four values `0, 1, 2, 3`. -/
private theorem cstUnit_focusIndex_cases (v : UInt64) :
    cstUnitFocusIndex v = 0 ∨ cstUnitFocusIndex v = 1 ∨
    cstUnitFocusIndex v = 2 ∨ cstUnitFocusIndex v = 3 := by
  have hlt : (cstUnitFocusIndex v).toNat < 4 := by
    change ((v.toNat &&& 3) % 2 ^ 32) < 4
    have h1 : v.toNat &&& 3 ≤ 3 := Nat.and_le_right
    omega
  have hval : ∀ x : UInt32, x.toNat < 4 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
    intro x hx
    have hcases : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
    rcases hcases with h | h | h | h
    · left; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    · right; left; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    · right; right; left; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
    · right; right; right; exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  exact hval _ hlt

private theorem cstUnit_minWidth_raw (v : UInt64) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight ((2 : UInt32) &&& 63).toNat)).toUInt32 &&&
      (((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) =
      cstUnitGetMinWidth v := by
  unfold cstUnitGetMinWidth cstUnitWidthMaskOf cstUnitWidthMask cstUnitBitOffsetOf
  rcases cstUnit_focusIndex_cases v with h | h | h | h <;> rw [h]
  · exact cstUnit_sshiftRight_and_mask v 2 13 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 2 15 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 2 16 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 2 18 (by omega) (by omega)

private theorem cstUnit_maxWidthEnc_raw (v : UInt64) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight ((33 : UInt32) &&& 63).toNat)).toUInt32 &&&
      (((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) =
      cstUnitGetMaxWidthEnc v := by
  unfold cstUnitGetMaxWidthEnc cstUnitWidthMaskOf cstUnitWidthMask cstUnitBitOffsetOf
  rcases cstUnit_focusIndex_cases v with h | h | h | h <;> rw [h]
  · exact cstUnit_sshiftRight_and_mask v 33 13 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 33 15 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 33 16 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 33 18 (by omega) (by omega)

private theorem cstUnit_minHeight_raw (v : UInt64) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight
        ((15 + cstUnitBitOffsetOf v) &&& 63).toNat)).toUInt32 &&&
      (((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) =
      cstUnitGetMinHeight v := by
  unfold cstUnitGetMinHeight cstUnitHeightMaskOf cstUnitHeightMask
    cstUnitMinHeightOffsetOf cstUnitMinHeightOffsets cstUnitBitOffsetOf
  rcases cstUnit_focusIndex_cases v with h | h | h | h <;> rw [h]
  · exact cstUnit_sshiftRight_and_mask v 15 18 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 17 16 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 18 15 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 20 13 (by omega) (by omega)

private theorem cstUnit_maxHeightEnc_raw (v : UInt64) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight
        (((15 + cstUnitBitOffsetOf v) + 31) &&& 63).toNat)).toUInt32 &&&
      (((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) =
      cstUnitGetMaxHeightEnc v := by
  unfold cstUnitGetMaxHeightEnc cstUnitHeightMaskOf cstUnitHeightMask
    cstUnitMaxHeightOffsetOf cstUnitMinHeightOffsetOf cstUnitMinHeightOffsets cstUnitBitOffsetOf
  rcases cstUnit_focusIndex_cases v with h | h | h | h <;> rw [h]
  · exact cstUnit_sshiftRight_and_mask v 46 18 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 48 16 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 49 15 (by omega) (by omega)
  · exact cstUnit_sshiftRight_and_mask v 51 13 (by omega) (by omega)

/-! ### Reusable `runJvmResFast` Branch & `makeConcatWithConstants` Step Lemmas -/

private theorem cstUnit_ifeq_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (x == 0) = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_ifeq_branch cstUnitHooks (eq_of_beq h)

private theorem cstUnit_ifeq_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (x == 0) = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_ifeq_fallthrough cstUnitHooks h

private theorem cstUnit_ifne_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (x == 0) = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_ifne_branch cstUnitHooks h

private theorem cstUnit_ifne_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (x == 0) = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_ifne_fallthrough cstUnitHooks (eq_of_beq h)

private theorem cstUnit_iflt_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : x.toBitVec.slt 0#32 = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.iflt target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_ifge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_ifge_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {x : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (0#32).sle x.toBitVec = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpne_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (a == b) = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpne_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : (a == b) = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmplt_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : a.toBitVec.slt b.toBitVec = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmplt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmple_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : a.toBitVec.sle b.toBitVec = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmple_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : a.toBitVec.sle b.toBitVec = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpge_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpge_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpgt_branch {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : b.toBitVec.slt a.toBitVec = true) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog target (prog.drop target) ⟨target, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_if_icmpgt_fall {f1 pc target : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} (h : b.toBitVec.slt a.toBitVec = false) :
    Jvm.runJvmResFast cstUnitHooks (f1 + 1) prog pc (.if_icmpgt target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cstUnitHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem cstUnit_slt_iff_not_sle (a b : UInt32) :
    a.toBitVec.slt b.toBitVec = !b.toBitVec.sle a.toBitVec := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.eq_false_iff, Ne, BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le]
  omega

private theorem cstUnit_sle_iff_not_slt (a b : UInt32) :
    a.toBitVec.sle b.toBitVec = !b.toBitVec.slt a.toBitVec := by
  rw [cstUnit_slt_iff_not_sle, Bool.not_not]

private def cstUnitFoldChars : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ cstUnitFoldChars cs tail

private theorem cstUnitFoldChars_eq (cs : List Char) (tail : String) :
    cstUnitFoldChars cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [cstUnitFoldChars]
  | cons c cs ih =>
    simp only [cstUnitFoldChars, ih, ← String.append_assoc]
    congr 1
    rw [← String.toList_inj]
    simp

private theorem cstUnit_evalConcat_constraints (minW : UInt32) (maxWStr : String)
    (minH : UInt32) (maxHStr : String) (fmt : CstUnitVal → Option String) :
    Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
      "Constraints(minWidth = \x01, maxWidth = \x01, minHeight = \x01, maxHeight = \x01)"
      "(ILjava/lang/String;ILjava/lang/String;)Ljava/lang/String;"
      [.str maxHStr, .i32 minH, .str maxWStr, .i32 minW] fmt =
      some ("Constraints(minWidth = " ++ Jvm.i32ToDecimalString minW ++
        ", maxWidth = " ++ maxWStr ++
        ", minHeight = " ++ Jvm.i32ToDecimalString minH ++
        ", maxHeight = " ++ maxHStr ++ ")", []) := by
  have htags :
      Jvm.parseMethodParamTags "(ILjava/lang/String;ILjava/lang/String;)Ljava/lang/String;" =
        ['I', 'L', 'I', 'L'] := by decide
  have hlist :
      ("Constraints(minWidth = \x01, maxWidth = \x01, minHeight = \x01, maxHeight = \x01)").toList =
        "Constraints(minWidth = ".toList ++ [Char.ofNat 1] ++
        ", maxWidth = ".toList ++ [Char.ofNat 1] ++
        ", minHeight = ".toList ++ [Char.ofNat 1] ++
        ", maxHeight = ".toList ++ [Char.ofNat 1] ++ ")".toList := by decide
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "Constraints(minWidth = \x01, maxWidth = \x01, minHeight = \x01, maxHeight = \x01)"
        "(ILjava/lang/String;ILjava/lang/String;)Ljava/lang/String;"
        [.str maxHStr, .i32 minH, .str maxWStr, .i32 minW] fmt =
      some (cstUnitFoldChars "Constraints(minWidth = ".toList
        (Jvm.i32ToDecimalString minW ++
        cstUnitFoldChars ", maxWidth = ".toList
        (maxWStr ++
        cstUnitFoldChars ", minHeight = ".toList
        (Jvm.i32ToDecimalString minH ++
        cstUnitFoldChars ", maxHeight = ".toList
        (maxHStr ++ cstUnitFoldChars ")".toList "")))), []) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  simp only [cstUnitFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

private theorem cstUnit_evalConcat_biasAlignment (formatF32 : Float32 → String) (hb vb : Float32) :
    Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
      "BiasAlignment(horizontalBias=\x01, verticalBias=\x01)"
      "(FF)Ljava/lang/String;"
      [.f32 vb, .f32 hb]
      (fun v => match v with | .f32 f => some (formatF32 f) | _ => none) =
      some (cstUnitBiasToString formatF32 hb vb, []) := by
  have htags : Jvm.parseMethodParamTags "(FF)Ljava/lang/String;" = ['F', 'F'] := by decide
  have hlist :
      ("BiasAlignment(horizontalBias=\x01, verticalBias=\x01)").toList =
        "BiasAlignment(horizontalBias=".toList ++ [Char.ofNat 1] ++
        ", verticalBias=".toList ++ [Char.ofNat 1] ++ ")".toList := by decide
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "BiasAlignment(horizontalBias=\x01, verticalBias=\x01)"
        "(FF)Ljava/lang/String;"
        [.f32 vb, .f32 hb]
        (fun v => match v with | .f32 f => some (formatF32 f) | _ => none) =
      some (cstUnitFoldChars "BiasAlignment(horizontalBias=".toList
        (formatF32 hb ++
        cstUnitFoldChars ", verticalBias=".toList
        (formatF32 vb ++ cstUnitFoldChars ")".toList "")), []) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  unfold cstUnitBiasToString
  simp only [cstUnitFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

private theorem cstUnit_evalConcat_invalidConstraint (w h : UInt32) (srest : List CstUnitVal)
    (fmt : CstUnitVal → Option String) :
    Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
      "Can't represent a width of \x01 and height of \x01 in Constraints"
      "(II)Ljava/lang/String;"
      (.i32 h :: .i32 w :: srest) fmt =
      some ("Can't represent a width of " ++ Jvm.i32ToDecimalString w ++
        " and height of " ++ Jvm.i32ToDecimalString h ++ " in Constraints", srest) := by
  have htags : Jvm.parseMethodParamTags "(II)Ljava/lang/String;" = ['I', 'I'] := by decide
  have hlist :
      ("Can't represent a width of \x01 and height of \x01 in Constraints").toList =
        "Can't represent a width of ".toList ++ [Char.ofNat 1] ++
        " and height of ".toList ++ [Char.ofNat 1] ++ " in Constraints".toList := by decide
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "Can't represent a width of \x01 and height of \x01 in Constraints"
        "(II)Ljava/lang/String;"
        (.i32 h :: .i32 w :: srest) fmt =
      some (cstUnitFoldChars "Can't represent a width of ".toList
        (Jvm.i32ToDecimalString w ++
        cstUnitFoldChars " and height of ".toList
        (Jvm.i32ToDecimalString h ++ cstUnitFoldChars " in Constraints".toList "")), srest) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  simp only [cstUnitFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

private theorem cstUnit_evalConcat_invalidSize (sz : UInt32) (srest : List CstUnitVal)
    (fmt : CstUnitVal → Option String) :
    Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
      "Can't represent a size of \x01 in Constraints"
      "(I)Ljava/lang/String;"
      (.i32 sz :: srest) fmt =
      some ("Can't represent a size of " ++ Jvm.i32ToDecimalString sz ++ " in Constraints", srest) := by
  have htags : Jvm.parseMethodParamTags "(I)Ljava/lang/String;" = ['I'] := by decide
  have hlist :
      ("Can't represent a size of \x01 in Constraints").toList =
        "Can't represent a size of ".toList ++ [Char.ofNat 1] ++ " in Constraints".toList := by decide
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "Can't represent a size of \x01 in Constraints"
        "(I)Ljava/lang/String;"
        (.i32 sz :: srest) fmt =
      some (cstUnitFoldChars "Can't represent a size of ".toList
        (Jvm.i32ToDecimalString sz ++ cstUnitFoldChars " in Constraints".toList ""), srest) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  simp only [cstUnitFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

private theorem cstUnit_runHandlersFast_step_invokedyn {f1 pc : Nat}
    {prog rest : List JvmInstr} {mname rec desc : String}
    {st st' : CstUnitState}
    (hstep : Jvm.stepInstr cstUnitHooks (.invokedynamic mname rec desc) { st with pc := pc } =
      .inl (some st'))
    (hpc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast cstUnitHooks [] (fun _ _ => none) (f1 + 1) prog pc
        (.invokedynamic mname rec desc :: rest) st =
      Jvm.runJvmResWithHandlersFast cstUnitHooks [] (fun _ _ => none) f1 prog (pc + 1) rest st' := by
  simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Jvm.canThrowInstr,
    Bool.false_eq_true, ↓reduceIte, hstep, hpc]

/-! ### Fast Single-Opcode Step Lemmas & Zero-Blowup Multi-Branch Helpers -/

private theorem cstUnit_s_iload {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (h : locs slot = .i32 v) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.iload slot :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [h]) rfl

private theorem cstUnit_s_lload {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (h : locs slot = .i64 v) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lload slot :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i64 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [h]) rfl

private theorem cstUnit_s_istore {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.istore slot :: rest)
        ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, stk, Jvm.setLocal locs slot (.i32 v), jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_lstore {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lstore slot :: rest)
        ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, stk, Jvm.setLocal locs slot (.i64 v), jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_iconst {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.iconst v :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_lconst {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lconst v :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i64 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_iadd {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.iadd :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_iand {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.iand :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_land {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.land :: rest)
        ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a &&& b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_lor {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lor :: rest)
        ⟨pc, .i64 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i64 (a ||| b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_i2l_iconst {f pc : Nat} {prog rest : List JvmInstr}
    {a c : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.i2l :: .iconst c :: rest)
        ⟨pc, .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) (.iconst c :: rest)
        ⟨pc + 1, .i64 (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_i2l_zext {f pc : Nat} {prog rest : List JvmInstr}
    {a : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 3) prog pc (.i2l :: .lconst 4294967295 :: .land :: rest)
        ⟨pc, .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 3) rest
        ⟨pc + 3, .i64 a.toUInt64 :: stk, locs, jh, ()⟩ := rfl

private theorem cstUnit_s_l2i {f pc : Nat} {prog rest : List JvmInstr}
    {a : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.l2i :: rest)
        ⟨pc, .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 a.toUInt32 :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_lshl {f pc : Nat} {prog rest : List JvmInstr}
    {a : UInt64} {b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lshl :: rest)
        ⟨pc, .i32 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (a <<< (b &&& 63).toUInt64) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_nop {f pc : Nat} {prog rest : List JvmInstr}
    {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.nop :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_isub {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.isub :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a - b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_imul {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.imul :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a * b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_ior {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ior :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a ||| b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_ishl {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ishl :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (a <<< (b &&& 31)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_ishr {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ishr :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i32 (UInt32.ofBitVec (a.toBitVec.sshiftRight (b &&& 31).toNat)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_lshr {f pc : Nat} {prog rest : List JvmInstr}
    {a : UInt64} {b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal}
    {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lshr :: rest)
        ⟨pc, .i32 b :: .i64 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 (UInt64.ofBitVec (a.toBitVec.sshiftRight (b &&& 63).toNat)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_ireturn {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ireturn :: rest)
        ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
      some (.i32 v, ⟨pc, .i32 v :: stk, locs, jh, ()⟩) := rfl

private theorem cstUnit_s_lreturn {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.lreturn :: rest)
        ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      some (.i64 v, ⟨pc, .i64 v :: stk, locs, jh, ()⟩) := rfl

private theorem cstUnit_s_aload {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : CstUnitVal} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (h : locs slot = v) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.aload slot :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [h]) rfl

private theorem cstUnit_s_astore {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : CstUnitVal} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.astore slot :: rest)
        ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, stk, Jvm.setLocal locs slot v, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_ldcStr {f pc : Nat} {prog rest : List JvmInstr}
    {s : String} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ldcStr s :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .str s :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_areturn {f pc : Nat} {prog rest : List JvmInstr}
    {v : CstUnitVal} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.areturn :: rest)
        ⟨pc, v :: stk, locs, jh, ()⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, ()⟩) := rfl

private theorem cstUnit_s_ixor {f pc : Nat} {prog rest : List JvmInstr}
    {a b : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.ixor :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest ⟨pc + 1, .i32 (a ^^^ b) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_i2l_iload {f pc slot : Nat} {prog rest : List JvmInstr}
    {a : UInt32} {stk : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt} :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc (.i2l :: .iload slot :: rest)
        ⟨pc, .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) (.iload slot :: rest)
        ⟨pc + 1, .i64 (UInt64.ofBitVec (BitVec.signExtend 64 a.toBitVec)) :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl

private theorem cstUnit_s_invokestatic_createConstraints {f pc : Nat} {prog rest : List JvmInstr}
    {minW maxW minH maxH : UInt32} {packed : UInt64} {stk : List CstUnitVal}
    {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcc : cstUnitCreateConstraints? minW maxW minH maxH = some packed) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "createConstraints" "(IIII)J" :: rest)
        ⟨pc, .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 packed :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by
      change (match cstUnitCreateConstraints? minW maxW minH maxH with
        | some p => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 p :: stk) locs jh ()))
        | none => Sum.inr none) = _
      rw [hcc]) rfl

private theorem cstUnit_s_invokestatic_Constraints {f pc : Nat} {prog rest : List JvmInstr}
    {minW maxW minH maxH : UInt32} {packed : UInt64} {stk : List CstUnitVal}
    {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hC : cstUnitConstraints? minW maxW minH maxH = some packed) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "Constraints" "(IIII)J" :: rest)
        ⟨pc, .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 packed :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by
      change (match cstUnitConstraints? minW maxW minH maxH with
        | some p => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 p :: stk) locs jh ()))
        | none => Sum.inr none) = _
      rw [hC]) rfl

private theorem cstUnit_s_invokestatic_copy {f pc : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {minW maxW minH maxH : UInt32} {packed : UInt64} {stk : List CstUnitVal}
    {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hC : cstUnitConstraints? minW maxW minH maxH = some packed) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/Constraints" "copy-Zbe2FdA" "(JIIII)J" :: rest)
        ⟨pc, .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 packed :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by
      change (match cstUnitConstraints? minW maxW minH maxH with
        | some p => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 p :: stk) locs jh ()))
        | none => Sum.inr none) = _
      rw [hC]) rfl

private theorem cstUnit_s_invokestatic_offset {f pc : Nat} {prog rest : List JvmInstr}
    {c : UInt64} {h v : UInt32} {packed : UInt64} {stk : List CstUnitVal}
    {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hoff : cstUnitOffset? c h v = some packed) :
    Jvm.runJvmResFast cstUnitHooks (f + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "offset-NN6Ew-U" "(JII)J" :: rest)
        ⟨pc, .i32 v :: .i32 h :: .i64 c :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f prog (pc + 1) rest
        ⟨pc + 1, .i64 packed :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by
      change (match cstUnitOffset? c h v with
        | some p => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 p :: stk) locs jh ()))
        | none => Sum.inr none) = _
      rw [hoff]) rfl

/-- Shared 25-instruction prefix for all `Constraints` bit-unpacking getters (`focusIndex → bitOffset`). -/
private theorem cstUnit_bitOffset_prefix {f : Nat} {prog rest : List JvmInstr} {v : UInt64}
    (hp : prog =
      .lload 0 :: .lstore 3 :: .iconst 0 :: .istore 5 :: .lload 3 :: .lconst 3 :: .land :: .l2i ::
      .istore 3 :: .nop :: .iconst 0 :: .istore 4 :: .iload 3 :: .iconst 1 :: .iand :: .iconst 1 ::
      .ishl :: .iload 3 :: .iconst 2 :: .iand :: .iconst 1 :: .ishr :: .iconst 3 :: .imul ::
      .iadd :: rest) :
    ∃ locs',
      locs' 0 = .i64 v ∧
      Jvm.runJvmResFast cstUnitHooks (f + 25) prog 0 prog (cstUnitInitState [(0, .i64 v)]) =
        Jvm.runJvmResFast cstUnitHooks f prog 25 rest
          ⟨25, [.i32 (cstUnitBitOffsetOf v)], locs', {}, ()⟩ := by
  let st0 := cstUnitInitState [(0, .i64 v)]
  let fIdx := cstUnitFocusIndex v
  let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 3 (.i64 v))
    5 (.i32 0)) 3 (.i32 fIdx)) 4 (.i32 0)
  refine ⟨locs', rfl, ?_⟩
  have hrun : ∀ (instrs : List JvmInstr),
      instrs =
        .lload 0 :: .lstore 3 :: .iconst 0 :: .istore 5 :: .lload 3 :: .lconst 3 :: .land :: .l2i ::
        .istore 3 :: .nop :: .iconst 0 :: .istore 4 :: .iload 3 :: .iconst 1 :: .iand :: .iconst 1 ::
        .ishl :: .iload 3 :: .iconst 2 :: .iand :: .iconst 1 :: .ishr :: .iconst 3 :: .imul ::
        .iadd :: rest →
      Jvm.runJvmResFast cstUnitHooks (f + 25) prog 0 instrs ⟨0, [], st0.locals, {}, ()⟩ =
        Jvm.runJvmResFast cstUnitHooks f prog 25 rest
          ⟨25, [.i32 (cstUnitBitOffsetOf v)], locs', {}, ()⟩ := by
    intro instrs hi; subst hi
    rw [cstUnit_s_lload (v := v) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := v) rfl, cstUnit_s_lconst, cstUnit_s_land, cstUnit_s_l2i,
      cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := fIdx) rfl, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_s_iconst,
      cstUnit_s_ishl, cstUnit_s_iload (v := fIdx) rfl, cstUnit_s_iconst, cstUnit_s_iand,
      cstUnit_s_iconst, cstUnit_s_ishr, cstUnit_s_iconst, cstUnit_s_imul, cstUnit_s_iadd]
    rfl
  exact hrun prog hp

/-- Single mask-default step for `Constraints.copy$default`:
`if (mask & bit) != 0 { slot := getter(v) }`. -/
private theorem cstUnit_copyDefault_step {f pc slot : Nat} {prog rest : List JvmInstr}
    {v : UInt64} {mask bit : UInt32} {getter : String} {dflt : UInt32}
    {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcur : prog.drop pc =
      .iload 6 :: .iconst bit :: .iand :: .ifeq (pc + 7) ::
      .lload 0 :: .invokestatic "androidx/compose/ui/unit/Constraints" getter "(J)I" ::
      .istore slot :: rest)
    (hdrop : prog.drop (pc + 7) = rest)
    (hstep : ∀ st : CstUnitState,
      Jvm.stepInstr cstUnitHooks
        (.invokestatic "androidx/compose/ui/unit/Constraints" getter "(J)I")
        { st with stack := .i64 v :: st.stack } =
      .inl (some { st with pc := st.pc + 1, stack := .i32 dflt :: st.stack }))
    (hloc0 : locs 0 = .i64 v) (hloc6 : locs 6 = .i32 mask) :
    ∃ locs' k, k ≤ 7 ∧
      (∀ m, m ≠ slot → locs' m = locs m) ∧
      locs' slot = (if (mask &&& bit) == 0 then locs slot else .i32 dflt) ∧
      Jvm.runJvmResFast cstUnitHooks (f + 7) prog pc (prog.drop pc) ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f + (7 - k)) prog (pc + 7) rest
        ⟨pc + 7, [], locs', jh, ()⟩ := by
  rw [hcur]
  cases hm : ((mask &&& bit) == 0) with
  | true =>
    refine ⟨locs, 4, by omega, fun _ _ => rfl, by simp, ?_⟩
    rw [cstUnit_s_iload hloc6, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_ifeq_branch hm, hdrop]
  | false =>
    refine ⟨Jvm.setLocal locs slot (.i32 dflt), 7, by omega,
      fun m hne => by simp [Jvm.setLocal, hne],
      by simp [Jvm.setLocal], ?_⟩
    rw [cstUnit_s_iload hloc6, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_ifeq_fall hm,
      cstUnit_s_lload hloc0]
    have hst := hstep ⟨pc + 1 + 1 + 1 + 1 + 1, [], locs, jh, ()⟩
    dsimp only at hst
    rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) hst rfl, cstUnit_s_istore]
    rfl

/-- Single mask-default step for `ConstraintsKt.Constraints$default` / `offset$default`:
`if (mask & bit) != 0 { slot := dflt }`. -/
private theorem cstUnit_constDefault_step {f pc maskSlot slot : Nat} {prog rest : List JvmInstr}
    {mask bit dflt : UInt32} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcur : prog.drop pc =
      .iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 6) ::
      .iconst dflt :: .istore slot :: rest)
    (hdrop : prog.drop (pc + 6) = rest)
    (hmask : locs maskSlot = .i32 mask) :
    ∃ locs' k, k ≤ 6 ∧
      (∀ m, m ≠ slot → locs' m = locs m) ∧
      locs' slot = (if (mask &&& bit) == 0 then locs slot else .i32 dflt) ∧
      Jvm.runJvmResFast cstUnitHooks (f + 6) prog pc (prog.drop pc) ⟨pc, [], locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f + (6 - k)) prog (pc + 6) rest
        ⟨pc + 6, [], locs', jh, ()⟩ := by
  rw [hcur]
  cases hm : ((mask &&& bit) == 0) with
  | true =>
    refine ⟨locs, 4, by omega, fun _ _ => rfl, by simp, ?_⟩
    rw [cstUnit_s_iload hmask, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_ifeq_branch hm, hdrop]
  | false =>
    refine ⟨Jvm.setLocal locs slot (.i32 dflt), 6, by omega,
      fun m hne => by simp [Jvm.setLocal, hne],
      by simp [Jvm.setLocal], ?_⟩
    rw [cstUnit_s_iload hmask, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_ifeq_fall hm,
      cstUnit_s_iconst, cstUnit_s_istore]
    rfl

/-- Single inlined `fastCoerceIn(v, lo, hi)` step used by `ConstraintsKt.constrain*`. -/
private theorem cstUnit_fastCoerceIn_block_step {f pc vSlot loSlot hiSlot tmpSlot : Nat}
    {prog rest : List JvmInstr} {a lo hi : UInt32}
    {srest : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcur : prog.drop pc =
      .if_icmpge (pc + 3) :: .iload loSlot :: .goto (pc + 4) ::
      .iload vSlot :: .istore vSlot ::
      .iload hiSlot :: .istore loSlot :: .iconst 0 :: .istore tmpSlot ::
      .iload vSlot :: .iload loSlot :: .if_icmple (pc + 14) ::
      .iload loSlot :: .goto (pc + 15) :: .iload vSlot :: .nop :: rest)
    (hdt1 : prog.drop (pc + 3) = .iload vSlot :: .istore vSlot ::
      .iload hiSlot :: .istore loSlot :: .iconst 0 :: .istore tmpSlot ::
      .iload vSlot :: .iload loSlot :: .if_icmple (pc + 14) ::
      .iload loSlot :: .goto (pc + 15) :: .iload vSlot :: .nop :: rest)
    (hdt2 : prog.drop (pc + 4) = .istore vSlot ::
      .iload hiSlot :: .istore loSlot :: .iconst 0 :: .istore tmpSlot ::
      .iload vSlot :: .iload loSlot :: .if_icmple (pc + 14) ::
      .iload loSlot :: .goto (pc + 15) :: .iload vSlot :: .nop :: rest)
    (hdt14 : prog.drop (pc + 14) = .iload vSlot :: .nop :: rest)
    (hdt15 : prog.drop (pc + 15) = .nop :: rest)
    (hDistinct : vSlot ≠ loSlot ∧ vSlot ≠ hiSlot ∧ vSlot ≠ tmpSlot ∧
      loSlot ≠ hiSlot ∧ loSlot ≠ tmpSlot ∧ hiSlot ≠ tmpSlot)
    (hlv : locs vSlot = .i32 a) (hllo : locs loSlot = .i32 lo) (hlhi : locs hiSlot = .i32 hi) :
    ∃ locs' k, k ≤ 18 ∧
      (∀ m, m ≠ vSlot → m ≠ loSlot → m ≠ tmpSlot → locs' m = locs m) ∧
      Jvm.runJvmResFast cstUnitHooks (f + 18) prog pc (prog.drop pc)
        ⟨pc, .i32 lo :: .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f + (18 - k)) prog (pc + 16) rest
        ⟨pc + 16, .i32 (cstUnitFastCoerceIn a lo hi) :: srest, locs', jh, ()⟩ := by
  rw [hcur]
  rcases hDistinct with ⟨hvl, hvh, hvt, hlh, hlt, hht⟩
  have hStepTail : ∀ (g : Nat) (x : UInt32),
      ∃ locs' k, k ≤ 13 ∧
        (∀ m, m ≠ vSlot → m ≠ loSlot → m ≠ tmpSlot → locs' m = locs m) ∧
        Jvm.runJvmResFast cstUnitHooks (g + 13) prog (pc + 4)
          (.istore vSlot ::
            .iload hiSlot :: .istore loSlot :: .iconst 0 :: .istore tmpSlot ::
            .iload vSlot :: .iload loSlot :: .if_icmple (pc + 14) ::
            .iload loSlot :: .goto (pc + 15) :: .iload vSlot :: .nop :: rest)
          ⟨pc + 4, .i32 x :: srest, locs, jh, ()⟩ =
        Jvm.runJvmResFast cstUnitHooks (g + (13 - k)) prog (pc + 16) rest
          ⟨pc + 16, .i32 (if hi.toBitVec.slt x.toBitVec then hi else x) :: srest, locs', jh, ()⟩ := by
    intro g x
    let l1 := Jvm.setLocal locs vSlot (.i32 x)
    let l2 := Jvm.setLocal l1 loSlot (.i32 hi)
    let l3 := Jvm.setLocal l2 tmpSlot (.i32 0)
    have h1hi : l1 hiSlot = .i32 hi := by simp [l1, Jvm.setLocal, hvh.symm, hlhi]
    have h3v : l3 vSlot = .i32 x := by simp [l3, l2, l1, Jvm.setLocal, hvt, hvl]
    have h3lo : l3 loSlot = .i32 hi := by simp [l3, l2, Jvm.setLocal, hlt]
    cases hhi : hi.toBitVec.slt x.toBitVec with
    | true =>
      have hle : x.toBitVec.sle hi.toBitVec = false := by
        rw [cstUnit_sle_iff_not_slt, hhi]; rfl
      refine ⟨l3, 11, by omega, fun m h1 h2 h3 => by simp [l3, l2, l1, Jvm.setLocal, h1, h2, h3], ?_⟩
      simp only [↓reduceIte]
      rw [cstUnit_s_istore, cstUnit_s_iload h1hi, cstUnit_s_istore, cstUnit_s_iconst,
        cstUnit_s_istore, cstUnit_s_iload h3v, cstUnit_s_iload h3lo, cstUnit_if_icmple_fall hle,
        cstUnit_s_iload h3lo, Jvm.runJvmResFast_goto cstUnitHooks, hdt15, cstUnit_s_nop]
    | false =>
      have hle : x.toBitVec.sle hi.toBitVec = true := by
        rw [cstUnit_sle_iff_not_slt, hhi]; rfl
      refine ⟨l3, 10, by omega, fun m h1 h2 h3 => by simp [l3, l2, l1, Jvm.setLocal, h1, h2, h3], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cstUnit_s_istore, cstUnit_s_iload h1hi, cstUnit_s_istore, cstUnit_s_iconst,
        cstUnit_s_istore, cstUnit_s_iload h3v, cstUnit_s_iload h3lo,
        cstUnit_if_icmple_branch hle, hdt14, cstUnit_s_iload h3v, cstUnit_s_nop]
  unfold cstUnitFastCoerceIn
  cases hlo : a.toBitVec.slt lo.toBitVec with
  | true =>
    have hge : lo.toBitVec.sle a.toBitVec = false := by
      rw [cstUnit_sle_iff_not_slt, hlo]; rfl
    simp only [↓reduceIte]
    obtain ⟨locs', k', hk', hpres, htail⟩ := hStepTail (f + 2) lo
    refine ⟨locs', k' + 3, by omega, hpres, ?_⟩
    rw [cstUnit_if_icmpge_fall hge, cstUnit_s_iload hllo, Jvm.runJvmResFast_goto cstUnitHooks, hdt2]
    rw [show f + 15 = (f + 2) + 13 by omega, htail]
    rw [show f + 2 + (13 - k') = f + (18 - (k' + 3)) by omega]
  | false =>
    have hge : lo.toBitVec.sle a.toBitVec = true := by
      rw [cstUnit_sle_iff_not_slt, hlo]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨locs', k', hk', hpres, htail⟩ := hStepTail (f + 3) a
    refine ⟨locs', k' + 2, by omega, hpres, ?_⟩
    rw [cstUnit_if_icmpge_branch hge, hdt1, cstUnit_s_iload hlv]
    rw [show f + 16 = (f + 3) + 13 by omega, htail]
    rw [show f + 3 + (13 - k') = f + (18 - (k' + 2)) by omega]

/-- Single `coerceAtLeast0` block step used in `ConstraintsKt.offset`. -/
private theorem cstUnit_coerce0_block_step {f pc : Nat} {prog rest : List JvmInstr}
    {a : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcur : prog.drop pc = .ifge (pc + 3) :: .iload 5 :: .goto (pc + 4) :: .iload 4 :: rest)
    (hdt3 : prog.drop (pc + 3) = .iload 4 :: rest)
    (hdt4 : prog.drop (pc + 4) = rest)
    (hl4 : locs 4 = .i32 a) (hl5 : locs 5 = .i32 0) :
    ∃ k, k ≤ 4 ∧
      Jvm.runJvmResFast cstUnitHooks (f + 4) prog pc (prog.drop pc)
        ⟨pc, .i32 a :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f + (4 - k)) prog (pc + 4) rest
        ⟨pc + 4, .i32 (cstUnitCoerceAtLeast0 a) :: srest, locs, jh, ()⟩ := by
  rw [hcur]
  unfold cstUnitCoerceAtLeast0
  cases hge : (0#32).sle a.toBitVec with
  | true =>
    refine ⟨2, by omega, ?_⟩
    simp only [↓reduceIte]
    rw [cstUnit_ifge_branch hge, hdt3, cstUnit_s_iload hl4]
  | false =>
    refine ⟨3, by omega, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [cstUnit_ifge_fall hge, cstUnit_s_iload hl5, Jvm.runJvmResFast_goto cstUnitHooks, hdt4]

/-- Single `addMaxWithMinimum` block step used in `ConstraintsKt.offset`. -/
private theorem cstUnit_addMax_block_step {f pc : Nat} {prog rest : List JvmInstr}
    {m d : UInt32} {srest : List CstUnitVal} {locs : Nat → CstUnitVal} {jh : Jvm.JvmHeap CstUnitExt}
    (hcur : prog.drop pc =
      .if_icmpne (pc + 3) :: .iload 4 :: .goto (pc + 16) ::
      .iload 4 :: .iload 5 :: .iadd :: .istore 7 ::
      .iconst 0 :: .istore 8 :: .iconst 0 :: .istore 9 :: .iload 7 ::
      .ifge (pc + 15) :: .iload 8 :: .goto (pc + 16) :: .iload 7 :: .nop :: rest)
    (hdt3 : prog.drop (pc + 3) = .iload 4 :: .iload 5 :: .iadd :: .istore 7 ::
      .iconst 0 :: .istore 8 :: .iconst 0 :: .istore 9 :: .iload 7 ::
      .ifge (pc + 15) :: .iload 8 :: .goto (pc + 16) :: .iload 7 :: .nop :: rest)
    (hdt15 : prog.drop (pc + 15) = .iload 7 :: .nop :: rest)
    (hdt16 : prog.drop (pc + 16) = .nop :: rest)
    (hl4 : locs 4 = .i32 m) (hl5 : locs 5 = .i32 d) :
    ∃ locs' k, k ≤ 18 ∧
      (∀ j, j < 7 → locs' j = locs j) ∧
      Jvm.runJvmResFast cstUnitHooks (f + 18) prog pc (prog.drop pc)
        ⟨pc, .i32 2147483647 :: .i32 m :: srest, locs, jh, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f + (18 - k)) prog (pc + 17) rest
        ⟨pc + 17, .i32 (cstUnitAddMaxWithMinimum m d) :: srest, locs', jh, ()⟩ := by
  rw [hcur]
  unfold cstUnitAddMaxWithMinimum cstUnitCoerceAtLeast0 cstUnitInfinity
  cases hinf : (m == 2147483647) with
  | true =>
    refine ⟨locs, 4, by omega, fun _ _ => rfl, ?_⟩
    simp only [↓reduceIte]
    rw [cstUnit_if_icmpne_fall hinf, cstUnit_s_iload hl4,
      Jvm.runJvmResFast_goto cstUnitHooks, hdt16, cstUnit_s_nop]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let l1 := Jvm.setLocal locs 7 (.i32 (m + d))
    let l2 := Jvm.setLocal l1 8 (.i32 0)
    let l3 := Jvm.setLocal l2 9 (.i32 0)
    have hl37 : l3 7 = .i32 (m + d) := by simp [l3, l2, l1, Jvm.setLocal]
    have hl38 : l3 8 = .i32 0 := by simp [l3, l2, Jvm.setLocal]
    have hpres : ∀ j, j < 7 → l3 j = locs j := fun j hj => by
      simp [l3, l2, l1, Jvm.setLocal, show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 9 by omega]
    cases hge : (0#32).sle (m + d).toBitVec with
    | true =>
      refine ⟨l3, 13, by omega, hpres, ?_⟩
      simp only [↓reduceIte]
      rw [cstUnit_if_icmpne_branch hinf, hdt3, cstUnit_s_iload hl4, cstUnit_s_iload hl5,
        cstUnit_s_iadd, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
        cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload hl37,
        cstUnit_ifge_branch hge, hdt15, cstUnit_s_iload hl37, cstUnit_s_nop]
    | false =>
      refine ⟨l3, 14, by omega, hpres, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cstUnit_if_icmpne_branch hinf, hdt3, cstUnit_s_iload hl4, cstUnit_s_iload hl5,
        cstUnit_s_iadd, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
        cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload hl37,
        cstUnit_ifge_fall hge, cstUnit_s_iload hl38, Jvm.runJvmResFast_goto cstUnitHooks,
        hdt16, cstUnit_s_nop]

/-! ## Part 1: `androidx/compose/ui/unit/Constraints` (29 methods) -/

/-- 1/92: `Constraints.getValue$annotations()V` is a no-op returning `Unit`. -/
theorem constraints_getValue_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Constraints_getValue_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 2/92: `Constraints.getFocusIndex-impl(J)I` extracts the low 2-bit focus index `value & 3`. -/
theorem constraints_getFocusIndex_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_getFocusIndex_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i32 (cstUnitFocusIndex v), endSt) := by
  jvm_prove

/-- 3/92: `Constraints.getMinWidth-impl(J)I` unpacks `minWidth` at bit offset 2 using `widthMask`. -/
theorem constraints_getMinWidth_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 Constraints_getMinWidth_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i32 (cstUnitGetMinWidth v), endSt) := by
  rw [← cstUnit_minWidth_raw v]
  jvm_prove

/-- 4/92: `Constraints.getMaxWidth-impl(J)I` unpacks `maxWidth` (`0 ↦ Infinity`, `enc ↦ enc - 1`). -/
theorem constraints_getMaxWidth_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 Constraints_getMaxWidth_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i32 (cstUnitGetMaxWidth v), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 55)
    (prog := Constraints_getMaxWidth_impl_prog)
    (rest := Constraints_getMaxWidth_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let wm := cstUnitWidthMaskOf v
  let enc := cstUnitGetMaxWidthEnc v
  let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 3 (.i32 bo))
    4 (.i32 0)) 2 (.i32 wm)) 3 (.i32 enc)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 55 Constraints_getMaxWidth_impl_prog 25
        (Constraints_getMaxWidth_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 35 Constraints_getMaxWidth_impl_prog 45
        (Constraints_getMaxWidth_impl_prog.drop 45) ⟨45, [.i32 enc], locs2, {}, ()⟩ := by
    dsimp only [Constraints_getMaxWidth_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd,
      cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]), cstUnit_s_iconst, cstUnit_s_lshr,
      cstUnit_s_l2i, cstUnit_s_iload (v := ((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxWidthEnc_raw v,
      cstUnit_s_istore, cstUnit_s_iload (v := enc) rfl]
    rfl
  unfold cstUnitGetMaxWidth
  cases h : (enc == 0) with
  | true =>
    simp only [enc, h, ↓reduceIte]
    refine ⟨⟨51, [.i32 cstUnitInfinity], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getMaxWidth_impl_prog, List.drop]
    rw [cstUnit_ifne_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [Constraints_getMaxWidth_impl_prog, List.drop]
    exact cstUnit_s_ireturn
  | false =>
    simp only [enc, h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨51, [.i32 (enc - 1)], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getMaxWidth_impl_prog, List.drop]
    rw [cstUnit_ifne_branch h]
    dsimp only [Constraints_getMaxWidth_impl_prog, List.drop]
    rw [cstUnit_s_iload (v := enc) rfl, cstUnit_s_iconst, cstUnit_s_isub]
    exact cstUnit_s_ireturn

/-- 5/92: `Constraints.getMinHeight-impl(J)I` unpacks `minHeight` at `15 + bitOffset` using `heightMask`. -/
theorem constraints_getMinHeight_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 70 Constraints_getMinHeight_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i32 (cstUnitGetMinHeight v), endSt) := by
  rw [← cstUnit_minHeight_raw v]
  jvm_prove

/-- 6/92: `Constraints.getMaxHeight-impl(J)I` unpacks `maxHeight` (`0 ↦ Infinity`, `enc ↦ enc - 1`). -/
theorem constraints_getMaxHeight_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 90 Constraints_getMaxHeight_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i32 (cstUnitGetMaxHeight v), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 65)
    (prog := Constraints_getMaxHeight_impl_prog)
    (rest := Constraints_getMaxHeight_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let hm := cstUnitHeightMaskOf v
  let mho := cstUnitMaxHeightOffsetOf v
  let enc := cstUnitGetMaxHeightEnc v
  let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 bo)) 4 (.i32 bo)) 5 (.i32 0))
    3 (.i32 hm)) 5 (.i32 bo)) 6 (.i32 0)) 4 (.i32 mho)) 5 (.i32 enc)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 65 Constraints_getMaxHeight_impl_prog 25
        (Constraints_getMaxHeight_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 34 Constraints_getMaxHeight_impl_prog 56
        (Constraints_getMaxHeight_impl_prog.drop 56) ⟨56, [.i32 enc], locs2, {}, ()⟩ := by
    dsimp only [Constraints_getMaxHeight_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst,
      cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl,
      cstUnit_s_isub, cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd, cstUnit_s_iconst,
      cstUnit_s_iadd, cstUnit_s_istore, cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]),
      cstUnit_s_iload (v := (15 + cstUnitBitOffsetOf v) + 31) rfl, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := ((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxHeightEnc_raw v,
      cstUnit_s_istore, cstUnit_s_iload (v := enc) rfl]
    rfl
  unfold cstUnitGetMaxHeight
  cases h : (enc == 0) with
  | true =>
    simp only [enc, h, ↓reduceIte]
    refine ⟨⟨62, [.i32 cstUnitInfinity], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getMaxHeight_impl_prog, List.drop]
    rw [cstUnit_ifne_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [Constraints_getMaxHeight_impl_prog, List.drop]
    exact cstUnit_s_ireturn
  | false =>
    simp only [enc, h, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨62, [.i32 (enc - 1)], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getMaxHeight_impl_prog, List.drop]
    rw [cstUnit_ifne_branch h]
    dsimp only [Constraints_getMaxHeight_impl_prog, List.drop]
    rw [cstUnit_s_iload (v := enc) rfl, cstUnit_s_iconst, cstUnit_s_isub]
    exact cstUnit_s_ireturn

/-- 7/92: `Constraints.getHasBoundedWidth-impl(J)Z` returns `1` iff encoded `maxWidth ≠ 0`. -/
theorem constraints_getHasBoundedWidth_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 Constraints_getHasBoundedWidth_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (if cstUnitHasBoundedWidth v then 1 else 0), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 55)
    (prog := Constraints_getHasBoundedWidth_impl_prog)
    (rest := Constraints_getHasBoundedWidth_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let wm := cstUnitWidthMaskOf v
  let enc := cstUnitGetMaxWidthEnc v
  let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 3 (.i32 bo)) 4 (.i32 0)) 2 (.i32 wm)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 55 Constraints_getHasBoundedWidth_impl_prog 25
        (Constraints_getHasBoundedWidth_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 37 Constraints_getHasBoundedWidth_impl_prog 43
        (Constraints_getHasBoundedWidth_impl_prog.drop 43) ⟨43, [.i32 enc], locs2, {}, ()⟩ := by
    dsimp only [Constraints_getHasBoundedWidth_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd,
      cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]), cstUnit_s_iconst, cstUnit_s_lshr,
      cstUnit_s_l2i, cstUnit_s_iload (v := ((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxWidthEnc_raw v]
    rfl
  unfold cstUnitHasBoundedWidth bne
  cases h : (enc == 0) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨47, [.i32 0], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasBoundedWidth_impl_prog, List.drop]
    rw [cstUnit_ifeq_branch h]
    dsimp only [Constraints_getHasBoundedWidth_impl_prog, List.drop]
    rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨⟨47, [.i32 1], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasBoundedWidth_impl_prog, List.drop]
    rw [cstUnit_ifeq_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [Constraints_getHasBoundedWidth_impl_prog, List.drop]
    exact cstUnit_s_ireturn

/-- 8/92: `Constraints.getHasBoundedHeight-impl(J)Z` returns `1` iff encoded `maxHeight ≠ 0`. -/
theorem constraints_getHasBoundedHeight_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 90 Constraints_getHasBoundedHeight_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (if cstUnitHasBoundedHeight v then 1 else 0), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 65)
    (prog := Constraints_getHasBoundedHeight_impl_prog)
    (rest := Constraints_getHasBoundedHeight_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let hm := cstUnitHeightMaskOf v
  let mho := cstUnitMaxHeightOffsetOf v
  let enc := cstUnitGetMaxHeightEnc v
  let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 bo)) 4 (.i32 bo)) 5 (.i32 0))
    3 (.i32 hm)) 5 (.i32 bo)) 6 (.i32 0)) 4 (.i32 mho)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 65 Constraints_getHasBoundedHeight_impl_prog 25
        (Constraints_getHasBoundedHeight_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 36 Constraints_getHasBoundedHeight_impl_prog 54
        (Constraints_getHasBoundedHeight_impl_prog.drop 54) ⟨54, [.i32 enc], locs2, {}, ()⟩ := by
    dsimp only [Constraints_getHasBoundedHeight_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst,
      cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl,
      cstUnit_s_isub, cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd, cstUnit_s_iconst,
      cstUnit_s_iadd, cstUnit_s_istore, cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]),
      cstUnit_s_iload (v := (15 + cstUnitBitOffsetOf v) + 31) rfl, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := ((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxHeightEnc_raw v]
    rfl
  unfold cstUnitHasBoundedHeight bne
  cases h : (enc == 0) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨58, [.i32 0], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasBoundedHeight_impl_prog, List.drop]
    rw [cstUnit_ifeq_branch h]
    dsimp only [Constraints_getHasBoundedHeight_impl_prog, List.drop]
    rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    refine ⟨⟨58, [.i32 1], locs2, {}, ()⟩, ?_⟩
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasBoundedHeight_impl_prog, List.drop]
    rw [cstUnit_ifeq_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [Constraints_getHasBoundedHeight_impl_prog, List.drop]
    exact cstUnit_s_ireturn

/-- 9/92: `Constraints.getHasFixedWidth-impl(J)Z` returns `1` iff `minWidth == maxWidth`. -/
theorem constraints_getHasFixedWidth_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 100 Constraints_getHasFixedWidth_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (if cstUnitHasFixedWidth v then 1 else 0), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 75)
    (prog := Constraints_getHasFixedWidth_impl_prog)
    (rest := Constraints_getHasFixedWidth_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let wm := cstUnitWidthMaskOf v
  let minW := cstUnitGetMinWidth v
  let enc := cstUnitGetMaxWidthEnc v
  let locs2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locs1 3 (.i32 bo)) 4 (.i32 0)) 2 (.i32 wm))
    3 (.i32 minW)) 6 (.i32 enc)) 7 (.i32 0)) 7 (.i32 0)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 75 Constraints_getHasFixedWidth_impl_prog 25
        (Constraints_getHasFixedWidth_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 46 Constraints_getHasFixedWidth_impl_prog 54
        (Constraints_getHasFixedWidth_impl_prog.drop 54)
        ⟨54, [.i32 enc],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal locs1 3 (.i32 bo)) 4 (.i32 0)) 2 (.i32 wm))
            3 (.i32 minW)) 6 (.i32 enc)) 7 (.i32 0),
          {}, ()⟩ := by
    dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd,
      cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]), cstUnit_s_iconst, cstUnit_s_lshr,
      cstUnit_s_l2i, cstUnit_s_iload (v := ((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_minWidth_raw v, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]), cstUnit_s_iconst, cstUnit_s_lshr,
      cstUnit_s_l2i, cstUnit_s_iload (v := ((1 : UInt32) <<< ((13 + cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxWidthEnc_raw v,
      cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload (v := enc) rfl]
    rfl
  let locsB := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal locs1 3 (.i32 bo)) 4 (.i32 0)) 2 (.i32 wm))
    3 (.i32 minW)) 6 (.i32 enc)) 7 (.i32 0)
  have hFinish : ∀ {rem : Nat} {maxW : UInt32}, 8 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem Constraints_getHasFixedWidth_impl_prog 60
        (Constraints_getHasFixedWidth_impl_prog.drop 60) ⟨60, [.i32 maxW], locsB, {}, ()⟩ =
      some (.i32 (if minW == maxW then 1 else 0),
        ⟨68, [.i32 (if minW == maxW then 1 else 0)], Jvm.setLocal locsB 4 (.i32 maxW), {}, ()⟩) := by
    intro rem maxW hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 8 := ⟨rem - 8, by omega⟩
    dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
    rw [cstUnit_s_nop, cstUnit_s_istore, cstUnit_s_iload (v := minW) rfl,
      cstUnit_s_iload (v := maxW) rfl]
    cases heq : (minW == maxW) with
    | true =>
      simp only [↓reduceIte]
      rw [cstUnit_if_icmpne_fall heq, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
      exact cstUnit_s_ireturn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cstUnit_if_icmpne_branch heq]
      dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
      rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
  unfold cstUnitHasFixedWidth cstUnitGetMaxWidth
  cases h : (enc == 0) with
  | true =>
    simp only [enc, h, ↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
    rw [cstUnit_ifne_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    exact hFinish (maxW := cstUnitInfinity) (by omega)
  | false =>
    simp only [enc, h, Bool.false_eq_true, ↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
    rw [cstUnit_ifne_branch h]
    dsimp only [Constraints_getHasFixedWidth_impl_prog, List.drop]
    rw [cstUnit_s_iload (v := enc) rfl, cstUnit_s_iconst, cstUnit_s_isub]
    exact hFinish (maxW := enc - 1) (by omega)

/-- 10/92: `Constraints.getHasFixedWidth$annotations()V` is a no-op returning `Unit`. -/
theorem constraints_getHasFixedWidth_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Constraints_getHasFixedWidth_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 11/92: `Constraints.getHasFixedHeight-impl(J)Z` returns `1` iff `minHeight == maxHeight`. -/
theorem constraints_getHasFixedHeight_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 110 Constraints_getHasFixedHeight_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (if cstUnitHasFixedHeight v then 1 else 0), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 85)
    (prog := Constraints_getHasFixedHeight_impl_prog)
    (rest := Constraints_getHasFixedHeight_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let hm := cstUnitHeightMaskOf v
  let minHO := cstUnitMinHeightOffsetOf v
  let minH := cstUnitGetMinHeight v
  let enc := cstUnitGetMaxHeightEnc v
  let locsB := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 bo))
      4 (.i32 bo)) 5 (.i32 0)) 3 (.i32 hm)) 5 (.i32 bo)) 6 (.i32 0)) 4 (.i32 minHO))
    5 (.i32 minH)) 7 (.i32 enc)) 8 (.i32 0)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 85 Constraints_getHasFixedHeight_impl_prog 25
        (Constraints_getHasFixedHeight_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 45 Constraints_getHasFixedHeight_impl_prog 65
        (Constraints_getHasFixedHeight_impl_prog.drop 65) ⟨65, [.i32 enc], locsB, {}, ()⟩ := by
    dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
    rw [cstUnit_s_istore, cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst,
      cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl,
      cstUnit_s_isub, cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]),
      cstUnit_s_iload (v := 15 + cstUnitBitOffsetOf v) rfl,
      cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := ((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_minHeight_raw v, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]),
      cstUnit_s_iload (v := 15 + cstUnitBitOffsetOf v) rfl,
      cstUnit_s_iconst, cstUnit_s_iadd, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := ((1 : UInt32) <<< ((18 - cstUnitBitOffsetOf v) &&& 31)) - 1) rfl,
      cstUnit_s_iand, cstUnit_maxHeightEnc_raw v,
      cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload (v := enc) rfl]
    rfl
  have hFinish : ∀ {rem : Nat} {maxH : UInt32}, 8 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem Constraints_getHasFixedHeight_impl_prog 71
        (Constraints_getHasFixedHeight_impl_prog.drop 71) ⟨71, [.i32 maxH], locsB, {}, ()⟩ =
      some (.i32 (if minH == maxH then 1 else 0),
        ⟨79, [.i32 (if minH == maxH then 1 else 0)], Jvm.setLocal locsB 6 (.i32 maxH), {}, ()⟩) := by
    intro rem maxH hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 8 := ⟨rem - 8, by omega⟩
    dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
    rw [cstUnit_s_nop, cstUnit_s_istore, cstUnit_s_iload (v := minH) rfl,
      cstUnit_s_iload (v := maxH) rfl]
    cases heq : (minH == maxH) with
    | true =>
      simp only [↓reduceIte]
      rw [cstUnit_if_icmpne_fall heq, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
      exact cstUnit_s_ireturn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cstUnit_if_icmpne_branch heq]
      dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
      rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
  unfold cstUnitHasFixedHeight cstUnitGetMaxHeight
  cases h : (enc == 0) with
  | true =>
    simp only [enc, h, ↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
    rw [cstUnit_ifne_fall h, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    exact hFinish (maxH := cstUnitInfinity) (by omega)
  | false =>
    simp only [enc, h, Bool.false_eq_true, ↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
    rw [cstUnit_ifne_branch h]
    dsimp only [Constraints_getHasFixedHeight_impl_prog, List.drop]
    rw [cstUnit_s_iload (v := enc) rfl, cstUnit_s_iconst, cstUnit_s_isub]
    exact hFinish (maxH := enc - 1) (by omega)

/-- 12/92: `Constraints.getHasFixedHeight$annotations()V` is a no-op returning `Unit`. -/
theorem constraints_getHasFixedHeight_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Constraints_getHasFixedHeight_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 13/92: `Constraints.isZero-impl(J)Z` returns `1` iff `maxWidth == 0 || maxHeight == 0`. -/
theorem constraints_isZero_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 120 Constraints_isZero_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (if cstUnitIsZero v then 1 else 0), endSt) := by
  obtain ⟨locs1, h0, hpre⟩ := cstUnit_bitOffset_prefix (f := 95)
    (prog := Constraints_isZero_impl_prog)
    (rest := Constraints_isZero_impl_prog.drop 25) (v := v) rfl
  let bo := cstUnitBitOffsetOf v
  let mho := cstUnitMaxHeightOffsetOf v
  let mw := cstUnitGetMaxWidthEnc v - 1
  let mh := cstUnitGetMaxHeightEnc v - 1
  let locsM := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs1 2 (.i32 bo))
      4 (.i32 bo)) 5 (.i32 0)) 3 (.i32 mw)) 5 (.i32 bo)) 6 (.i32 0)) 4 (.i32 mho))
      6 (.i32 bo)) 7 (.i32 0)) 5 (.i32 mh)
  have hmid :
      Jvm.runJvmResFast cstUnitHooks 95 Constraints_isZero_impl_prog 25
        (Constraints_isZero_impl_prog.drop 25) ⟨25, [.i32 bo], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 45 Constraints_isZero_impl_prog 75
        (Constraints_isZero_impl_prog.drop 75) ⟨75, [.i32 mw], locsM, {}, ()⟩ := by
    dsimp only [Constraints_isZero_impl_prog, List.drop]
    rw [cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]), cstUnit_s_iconst, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd,
      cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_iand, cstUnit_maxWidthEnc_raw v,
      cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_iadd, cstUnit_s_iconst,
      cstUnit_s_iadd, cstUnit_s_istore,
      cstUnit_s_lload (v := v) (by simp [Jvm.setLocal, h0]),
      cstUnit_s_iload (v := (15 + cstUnitBitOffsetOf v) + 31) rfl,
      cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_iload (v := bo) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_iconst, cstUnit_s_iload (v := bo) rfl, cstUnit_s_isub,
      cstUnit_s_ishl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_iand, cstUnit_maxHeightEnc_raw v,
      cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
      cstUnit_s_iload (v := mw) rfl]
    rfl
  have hTail : ∀ {rem : Nat} {b1 : UInt32}, 10 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem Constraints_isZero_impl_prog 79
        (Constraints_isZero_impl_prog.drop 79) ⟨79, [.i32 b1], locsM, {}, ()⟩ =
      some (.i32 (b1 ||| (if mh == 0 then 1 else 0)),
        ⟨85, [.i32 (b1 ||| (if mh == 0 then 1 else 0))], locsM, {}, ()⟩) := by
    intro rem b1 hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 10 := ⟨rem - 10, by omega⟩
    dsimp only [Constraints_isZero_impl_prog, List.drop]
    rw [cstUnit_s_iload (v := mh) rfl]
    cases hh : (mh == 0) with
    | true =>
      simp only [↓reduceIte]
      rw [cstUnit_ifne_fall hh, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [Constraints_isZero_impl_prog, List.drop]
      rw [cstUnit_s_ior]; exact cstUnit_s_ireturn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [cstUnit_ifne_branch hh]
      dsimp only [Constraints_isZero_impl_prog, List.drop]
      rw [cstUnit_s_iconst, cstUnit_s_ior]; exact cstUnit_s_ireturn
  unfold cstUnitIsZero
  cases hw : (mw == 0) with
  | true =>
    have hOr : ((1 : UInt32) ||| if (mh == 0) = true then 1 else 0) =
        (if (true || (mh == 0)) = true then 1 else 0) := by
      cases (mh == 0) <;> decide
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_isZero_impl_prog, List.drop]
    rw [cstUnit_ifne_fall hw, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    change Jvm.runJvmResFast cstUnitHooks 42 Constraints_isZero_impl_prog 79
      (Constraints_isZero_impl_prog.drop 79) ⟨79, [.i32 1], locsM, {}, ()⟩ = _
    rw [hTail (b1 := 1) (by omega), hOr]
  | false =>
    have hOr : ((0 : UInt32) ||| if (mh == 0) = true then 1 else 0) =
        (if (false || (mh == 0)) = true then 1 else 0) := by
      cases (mh == 0) <;> decide
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    rw [hpre, hmid]
    dsimp only [Constraints_isZero_impl_prog, List.drop]
    rw [cstUnit_ifne_branch hw]
    dsimp only [Constraints_isZero_impl_prog, List.drop]
    rw [cstUnit_s_iconst]
    change Jvm.runJvmResFast cstUnitHooks 43 Constraints_isZero_impl_prog 79
      (Constraints_isZero_impl_prog.drop 79) ⟨79, [.i32 0], locsM, {}, ()⟩ = _
    rw [hTail (b1 := 0) (by omega), hOr]

/-- 14/92: `Constraints.isZero$annotations()V` is a no-op returning `Unit`. -/
theorem constraints_isZero_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Constraints_isZero_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 15/92: `Constraints.copy-Zbe2FdA(JIIII)J` validates bounds and delegates to `createConstraints`. -/
theorem constraints_copy_equiv (v : UInt64) (minW maxW minH maxH : UInt32)
    (hValid : cstUnitValidBounds minW maxW minH maxH = true)
    (hFits : cstUnitConstraintsFitsBudget minW maxW minH maxH = true) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 Constraints_copy_prog
        (cstUnitInitState [(0, .i64 v), (2, .i32 minW), (3, .i32 maxW),
          (4, .i32 minH), (5, .i32 maxH)]) =
        some (.i64 (cstUnitCreateConstraintsRaw minW maxW minH maxH), endSt) := by
  unfold cstUnitValidBounds at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid
  rcases hValid with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hcc : cstUnitCreateConstraints? minW maxW minH maxH =
      some (cstUnitCreateConstraintsRaw minW maxW minH maxH) := by
    simp [cstUnitCreateConstraints?, hFits]
  let st0 := cstUnitInitState [(0, .i64 v), (2, .i32 minW), (3, .i32 maxW),
    (4, .i32 minH), (5, .i32 maxH)]
  let locs2 := Jvm.setLocal (Jvm.setLocal st0.locals 6 (.i32 1)) 7 (.i32 0)
  refine ⟨⟨36, [.i64 (cstUnitCreateConstraintsRaw minW maxW minH maxH)], locs2, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 60 Constraints_copy_prog 0 Constraints_copy_prog
    ⟨0, [], st0.locals, {}, ()⟩ = _
  dsimp only [Constraints_copy_prog]
  rw [cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iload (v := minW) rfl,
    cstUnit_if_icmplt_fall h1,
    cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iload (v := minH) rfl,
    cstUnit_if_icmplt_fall h2,
    cstUnit_s_iload (v := minW) rfl, cstUnit_iflt_fall h3,
    cstUnit_s_iload (v := minH) rfl, cstUnit_iflt_fall h4,
    cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
  dsimp only [Constraints_copy_prog, List.drop]
  rw [cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iload (v := 1) rfl, cstUnit_ifne_branch rfl]
  dsimp only [Constraints_copy_prog, List.drop]
  rw [cstUnit_s_nop, cstUnit_s_iload (v := minW) rfl, cstUnit_s_iload (v := maxW) rfl,
    cstUnit_s_iload (v := minH) rfl, cstUnit_s_iload (v := maxH) rfl,
    cstUnit_s_invokestatic_createConstraints hcc]
  exact cstUnit_s_lreturn

/-- 16/92: `Constraints.copy-Zbe2FdA$default` fills defaulted bounds from `v` according to `mask`
and delegates to `copy-Zbe2FdA`. -/
theorem constraints_copy_default_equiv (v : UInt64) (minW maxW minH maxH mask : UInt32)
    (effMinW effMaxW effMinH effMaxH : UInt32)
    (heMinW : effMinW = if (mask &&& 1) == 0 then minW else cstUnitGetMinWidth v)
    (heMaxW : effMaxW = if (mask &&& 2) == 0 then maxW else cstUnitGetMaxWidth v)
    (heMinH : effMinH = if (mask &&& 4) == 0 then minH else cstUnitGetMinHeight v)
    (heMaxH : effMaxH = if (mask &&& 8) == 0 then maxH else cstUnitGetMaxHeight v)
    (hValid : cstUnitValidBounds effMinW effMaxW effMinH effMaxH = true)
    (hFits : cstUnitConstraintsFitsBudget effMinW effMaxW effMinH effMaxH = true) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 Constraints_copy_Zbe2FdA_default_prog
        (cstUnitInitState [(0, .i64 v), (2, .i32 minW), (3, .i32 maxW),
          (4, .i32 minH), (5, .i32 maxH), (6, .i32 mask)]) =
        some (.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH), endSt) := by
  have hC : cstUnitConstraints? effMinW effMaxW effMinH effMaxH =
      some (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH) := by
    simp [cstUnitConstraints?, cstUnitCreateConstraints?, hValid, hFits]
  let st0 := cstUnitInitState [(0, .i64 v), (2, .i32 minW), (3, .i32 maxW),
    (4, .i32 minH), (5, .i32 maxH), (6, .i32 mask)]
  obtain ⟨l1, k1, hk1, hl1o, hl1s, hstep1⟩ := cstUnit_copyDefault_step (f := 53) (pc := 0) (slot := 2)
    (prog := Constraints_copy_Zbe2FdA_default_prog)
    (rest := Constraints_copy_Zbe2FdA_default_prog.drop 7)
    (v := v) (mask := mask) (bit := 1) (getter := "getMinWidth-impl")
    (dflt := cstUnitGetMinWidth v) (locs := st0.locals) (jh := {})
    rfl rfl (fun _ => rfl) rfl rfl
  obtain ⟨l2, k2, hk2, hl2o, hl2s, hstep2⟩ := cstUnit_copyDefault_step (f := 53 - k1) (pc := 7) (slot := 3)
    (prog := Constraints_copy_Zbe2FdA_default_prog)
    (rest := Constraints_copy_Zbe2FdA_default_prog.drop 14)
    (v := v) (mask := mask) (bit := 2) (getter := "getMaxWidth-impl")
    (dflt := cstUnitGetMaxWidth v) (locs := l1) (jh := {})
    rfl rfl (fun _ => rfl) (by rw [hl1o 0 (by omega)]; rfl) (by rw [hl1o 6 (by omega)]; rfl)
  obtain ⟨l3, k3, hk3, hl3o, hl3s, hstep3⟩ := cstUnit_copyDefault_step (f := 53 - k1 - k2) (pc := 14) (slot := 4)
    (prog := Constraints_copy_Zbe2FdA_default_prog)
    (rest := Constraints_copy_Zbe2FdA_default_prog.drop 21)
    (v := v) (mask := mask) (bit := 4) (getter := "getMinHeight-impl")
    (dflt := cstUnitGetMinHeight v) (locs := l2) (jh := {})
    rfl rfl (fun _ => rfl)
    (by rw [hl2o 0 (by omega), hl1o 0 (by omega)]; rfl)
    (by rw [hl2o 6 (by omega), hl1o 6 (by omega)]; rfl)
  obtain ⟨l4, k4, hk4, hl4o, hl4s, hstep4⟩ := cstUnit_copyDefault_step (f := 53 - k1 - k2 - k3) (pc := 21) (slot := 5)
    (prog := Constraints_copy_Zbe2FdA_default_prog)
    (rest := Constraints_copy_Zbe2FdA_default_prog.drop 28)
    (v := v) (mask := mask) (bit := 8) (getter := "getMaxHeight-impl")
    (dflt := cstUnitGetMaxHeight v) (locs := l3) (jh := {})
    rfl rfl (fun _ => rfl)
    (by rw [hl3o 0 (by omega), hl2o 0 (by omega), hl1o 0 (by omega)]; rfl)
    (by rw [hl3o 6 (by omega), hl2o 6 (by omega), hl1o 6 (by omega)]; rfl)
  have hv0 : l4 0 = .i64 v := by
    rw [hl4o 0 (by omega), hl3o 0 (by omega), hl2o 0 (by omega), hl1o 0 (by omega)]; rfl
  have hv2 : l4 2 = .i32 effMinW := by
    rw [hl4o 2 (by omega), hl3o 2 (by omega), hl2o 2 (by omega), hl1s, heMinW]
    cases ((mask &&& 1) == 0) <;> rfl
  have hv3 : l4 3 = .i32 effMaxW := by
    rw [hl4o 3 (by omega), hl3o 3 (by omega), hl2s, hl1o 3 (by omega), heMaxW]
    cases ((mask &&& 2) == 0) <;> rfl
  have hv4 : l4 4 = .i32 effMinH := by
    rw [hl4o 4 (by omega), hl3s, hl2o 4 (by omega), hl1o 4 (by omega), heMinH]
    cases ((mask &&& 4) == 0) <;> rfl
  have hv5 : l4 5 = .i32 effMaxH := by
    rw [hl4s, hl3o 5 (by omega), hl2o 5 (by omega), hl1o 5 (by omega), heMaxH]
    cases ((mask &&& 8) == 0) <;> rfl
  have hTail : ∀ rem, 7 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem Constraints_copy_Zbe2FdA_default_prog 28
        (Constraints_copy_Zbe2FdA_default_prog.drop 28) ⟨28, [], l4, {}, ()⟩ =
      some (.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH),
        ⟨34, [.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH)], l4, {}, ()⟩) := by
    intro rem hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 7 := ⟨rem - 7, by omega⟩
    dsimp only [Constraints_copy_Zbe2FdA_default_prog, List.drop]
    rw [cstUnit_s_lload hv0, cstUnit_s_iload hv2, cstUnit_s_iload hv3, cstUnit_s_iload hv4,
      cstUnit_s_iload hv5, cstUnit_s_invokestatic_copy hC]
    exact cstUnit_s_lreturn
  refine ⟨⟨34, [.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH)], l4, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks (53 + 7) Constraints_copy_Zbe2FdA_default_prog 0
    (Constraints_copy_Zbe2FdA_default_prog.drop 0) ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hstep1]
  rw [show 53 + (7 - k1) = (53 - k1) + 7 by omega, hstep2]
  rw [show 53 - k1 + (7 - k2) = (53 - k1 - k2) + 7 by omega, hstep3]
  rw [show 53 - k1 - k2 + (7 - k3) = (53 - k1 - k2 - k3) + 7 by omega, hstep4]
  exact hTail _ (by omega)

/-- 17/92: `Constraints.copyMaxDimensions-msEJaDk(J)J` masks out `minWidth`/`minHeight`, preserving
the focus index and max dimensions (`value & MaxDimensionsAndFocusMask`). -/
theorem constraints_copyMaxDimensions_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 Constraints_copyMaxDimensions_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i64 (v &&& cstUnitMaxDimensionsAndFocusMask), endSt) := by
  jvm_prove

/-- 18/92: `Constraints.toString-impl(J)Ljava/lang/String;` formats all four bounds, replacing
`Int.MAX_VALUE` with `"Infinity"`. -/
theorem constraints_toString_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 50 Constraints_toString_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.str (cstUnitConstraintsToString v), endSt) := by
  let st0 := cstUnitInitState [(0, .i64 v)]
  let maxW := cstUnitGetMaxWidth v
  let maxH := cstUnitGetMaxHeight v
  let maxWStr := if maxW == cstUnitInfinity then "Infinity" else Jvm.i32ToDecimalString maxW
  let maxHStr := if maxH == cstUnitInfinity then "Infinity" else Jvm.i32ToDecimalString maxH
  let locs1 := Jvm.setLocal st0.locals 2 (.i32 maxW)
  let locs2 := Jvm.setLocal locs1 3 (.str maxWStr)
  let locs3 := Jvm.setLocal locs2 4 (.i32 maxH)
  let locs4 := Jvm.setLocal locs3 5 (.str maxHStr)
  have hW : ∃ k1, k1 ≤ 4 ∧
      Jvm.runJvmResFast cstUnitHooks 45 Constraints_toString_impl_prog 5
        (Constraints_toString_impl_prog.drop 5) ⟨5, [.i32 2147483647, .i32 maxW], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (45 - k1) Constraints_toString_impl_prog 10
        (Constraints_toString_impl_prog.drop 10) ⟨10, [.str maxWStr], locs1, {}, ()⟩ := by
    cases hw : (maxW == 2147483647) with
    | true =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [maxWStr, cstUnitInfinity]; simp only [hw, ↓reduceIte]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_if_icmpne_fall hw, cstUnit_s_ldcStr, Jvm.runJvmResFast_goto cstUnitHooks]
      rfl
    | false =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [maxWStr, cstUnitInfinity]; simp only [hw, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_if_icmpne_branch hw]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_s_iload (v := maxW) rfl,
        Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
  obtain ⟨k1, hk1, hStepW⟩ := hW
  have hH : ∀ rem, 15 ≤ rem →
      ∃ k2, k2 ≤ 4 ∧
      Jvm.runJvmResFast cstUnitHooks rem Constraints_toString_impl_prog 16
        (Constraints_toString_impl_prog.drop 16) ⟨16, [.i32 2147483647, .i32 maxH], locs3, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (rem - k2) Constraints_toString_impl_prog 21
        (Constraints_toString_impl_prog.drop 21) ⟨21, [.str maxHStr], locs3, {}, ()⟩ := by
    intro rem hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 15 := ⟨rem - 15, by omega⟩
    cases hh : (maxH == 2147483647) with
    | true =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [maxHStr, cstUnitInfinity]; simp only [hh, ↓reduceIte]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_if_icmpne_fall hh, cstUnit_s_ldcStr, Jvm.runJvmResFast_goto cstUnitHooks]
      rw [show r' + 12 = r' + 15 - 3 by omega]; rfl
    | false =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [maxHStr, cstUnitInfinity]; simp only [hh, Bool.false_eq_true, ↓reduceIte]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_if_icmpne_branch hh]
      dsimp only [Constraints_toString_impl_prog, List.drop]
      rw [cstUnit_s_iload (v := maxH) rfl,
        Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
      rw [show r' + 12 = r' + 15 - 3 by omega]
  obtain ⟨r1, hr1⟩ : ∃ r1, 45 - k1 = r1 + 6 := ⟨45 - k1 - 6, by omega⟩
  obtain ⟨k2, hk2, hStepH⟩ := hH r1 (by omega)
  refine ⟨⟨29, [.str (cstUnitConstraintsToString v)], locs4, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 50 Constraints_toString_impl_prog 0
    Constraints_toString_impl_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  dsimp only [Constraints_toString_impl_prog]
  rw [cstUnit_s_lload (v := v) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_istore, cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iconst]
  change Jvm.runJvmResFast cstUnitHooks 45 Constraints_toString_impl_prog 5
    (Constraints_toString_impl_prog.drop 5) ⟨5, [.i32 2147483647, .i32 maxW], locs1, {}, ()⟩ = _
  rw [hStepW, hr1]
  dsimp only [Constraints_toString_impl_prog, List.drop]
  rw [cstUnit_s_astore, cstUnit_s_lload (v := v) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_istore, cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iconst]
  change Jvm.runJvmResFast cstUnitHooks r1 Constraints_toString_impl_prog 16
    (Constraints_toString_impl_prog.drop 16) ⟨16, [.i32 2147483647, .i32 maxH], locs3, {}, ()⟩ = _
  rw [hStepH]
  obtain ⟨r2, hr2⟩ : ∃ r2, r1 - k2 = r2 + 9 := ⟨r1 - k2 - 9, by omega⟩
  rw [hr2]
  dsimp only [Constraints_toString_impl_prog, List.drop]
  rw [cstUnit_s_astore, cstUnit_s_lload (v := v) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_aload (v := .str maxWStr) rfl, cstUnit_s_lload (v := v) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_aload (v := .str maxHStr) rfl]
  change Jvm.runJvmResFast cstUnitHooks (r2 + 2) Constraints_toString_impl_prog 28
    (Constraints_toString_impl_prog.drop 28)
    ⟨28, [.str maxHStr, .i32 (cstUnitGetMinHeight v), .str maxWStr, .i32 (cstUnitGetMinWidth v)],
      locs4, {}, ()⟩ = _
  dsimp only [Constraints_toString_impl_prog, List.drop]
  rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
          "Constraints(minWidth = \x01, maxWidth = \x01, minHeight = \x01, maxHeight = \x01)"
          "(ILjava/lang/String;ILjava/lang/String;)Ljava/lang/String;"
          [.str maxHStr, .i32 (cstUnitGetMinHeight v), .str maxWStr, .i32 (cstUnitGetMinWidth v)]
          (cstUnitHooks.formatConcatArgExt {} ()) with
        | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk 29 (.str s :: stk') locs4 {} ()))
        | none => Sum.inr none) = _
      rw [cstUnit_evalConcat_constraints]) rfl]
  exact cstUnit_s_areturn

/-- 19/92: `Constraints.toString()Ljava/lang/String;` reads `value` and delegates to `toString-impl`. -/
theorem constraints_toString_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_toString_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitConstraintsHeap v)) =
        some (.str (cstUnitConstraintsToString v), endSt) := by
  jvm_prove

/-- 20/92: `Constraints.hashCode-impl(J)I` computes `java.lang.Long.hashCode(value)`. -/
theorem constraints_hashCode_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Constraints_hashCode_impl_prog
        (cstUnitInitState [(0, .i64 v)]) =
        some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_prove

/-- 21/92: `Constraints.hashCode()I` reads `value` and delegates to `hashCode-impl`. -/
theorem constraints_hashCode_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_hashCode_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitConstraintsHeap v)) =
        some (.i32 (v ^^^ (v >>> 32)).toUInt32, endSt) := by
  jvm_prove

/-- 22/92 (boxed `Constraints`): `Constraints.equals-impl(JLjava/lang/Object;)Z` compares packed values. -/
theorem constraints_equals_impl_equiv (v w : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 Constraints_equals_impl_prog
        (cstUnitInitState [(0, .i64 v), (2, .heapRef 0)] (cstUnitConstraintsHeap w)) =
        some (.i32 (if v == w then 1 else 0), endSt) := by
  cases heq : (v == w) with
  | true =>
    simp only [↓reduceIte]
    jvm_to_fast
    dsimp only [cstUnitInitState, initJvmState, cstUnitConstraintsHeap, cstUnitConstraintsObj]
    jvm_auto_step
    have hz : ((if v == w then (0 : UInt32) else if v.toBitVec.slt w.toBitVec then 4294967295 else 1) == 0) = true := by
      simp [heq]
    rw [cstUnit_ifeq_branch hz]
    dsimp only [Constraints_equals_impl_prog, List.drop]; jvm_auto_step
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlt : v.toBitVec.slt w.toBitVec <;>
    (jvm_to_fast
     dsimp only [cstUnitInitState, initJvmState, cstUnitConstraintsHeap, cstUnitConstraintsObj]
     jvm_auto_step
     have hne : ((if v == w then (0 : UInt32) else if v.toBitVec.slt w.toBitVec then 4294967295 else 1) == 0) = false := by
       simp [heq, hlt]
     rw [cstUnit_ifeq_fall hne]
     dsimp only [Constraints_equals_impl_prog, List.drop]; jvm_auto_step)

/-- 22/92 (null): `Constraints.equals-impl(J, null)` returns `0`. -/
theorem constraints_equals_impl_null_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 Constraints_equals_impl_prog
        (cstUnitInitState [(0, .i64 v), (2, .null)]) = some (.i32 0, endSt) := by
  jvm_prove

/-- 23/92: `Constraints.equals(Ljava/lang/Object;)Z` reads `value` and delegates to `equals-impl`. -/
theorem constraints_equals_equiv (v w : UInt64) :
    let h0 : Jvm.JvmHeap CstUnitExt :=
      { objects := #[cstUnitConstraintsObj v, cstUnitConstraintsObj w] }
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_equals_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .heapRef 1)] h0) =
        some (.i32 (if v == w then 1 else 0), endSt) := by
  intro h0
  jvm_prove

/-- 24/92: `Constraints.<init>(J)V` initializes `Object` and stores `value`. -/
theorem constraints_init_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_init_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .i64 v)] (cstUnitConstraintsHeap 0)) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i64 v) := by
  jvm_prove

/-- 25/92: `Constraints.constructor-impl(J)J` is the identity on the packed `UInt64` value. -/
theorem constraints_constructor_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Constraints_constructor_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.i64 v, endSt) := by
  jvm_prove

/-- 26/92: `Constraints.box-impl(J)Landroidx/compose/ui/unit/Constraints;` allocates a boxed instance. -/
theorem constraints_box_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 Constraints_box_impl_prog
        (cstUnitInitState [(0, .i64 v)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "value" = some (.i64 v) := by
  jvm_prove

/-- 27/92: `Constraints.unbox-impl()J` reads the `value` field from a boxed `Constraints` instance. -/
theorem constraints_unbox_impl_equiv (v : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Constraints_unbox_impl_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitConstraintsHeap v)) =
        some (.i64 v, endSt) := by
  jvm_prove

/-- 28/92: `Constraints.equals-impl0(JJ)Z` compares two packed `UInt64` values for equality. -/
theorem constraints_equals_impl0_equiv (v w : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 Constraints_equals_impl0_prog
        (cstUnitInitState [(0, .i64 v), (2, .i64 w)]) =
        some (.i32 (if v == w then 1 else 0), endSt) := by
  cases heq : (v == w) with
  | true =>
    simp only [↓reduceIte]
    jvm_to_fast; dsimp only [cstUnitInitState, initJvmState]; jvm_auto_step
    have hz : ((if v == w then (0 : UInt32) else if v.toBitVec.slt w.toBitVec then 4294967295 else 1) == 0) = true := by
      simp [heq]
    rw [cstUnit_ifne_fall hz]
    dsimp only [Constraints_equals_impl0_prog, List.drop]; jvm_auto_step
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hlt : v.toBitVec.slt w.toBitVec <;>
    (jvm_to_fast; dsimp only [cstUnitInitState, initJvmState]; jvm_auto_step
     have hne : ((if v == w then (0 : UInt32) else if v.toBitVec.slt w.toBitVec then 4294967295 else 1) == 0) = false := by
       simp [heq, hlt]
     rw [cstUnit_ifne_branch hne]
     dsimp only [Constraints_equals_impl0_prog, List.drop]; jvm_auto_step)

/-- 29/92: `Constraints.<clinit>()V` allocates `Constraints$Companion` and stores `Constraints.Companion`. -/
theorem constraints_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 Constraints_clinit_prog
        (cstUnitInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/ui/unit/Constraints" "Companion" =
        some (.heapRef 0) := by
  jvm_prove

/-! ## Part 2: `androidx/compose/ui/unit/ConstraintsKt` (21 methods) -/

/-- 30/92: `ConstraintsKt.getMaxDimensionsAndFocusMask$annotations()V` is a no-op returning `Unit`. -/
theorem constraintsKt_getMaxDimensionsAndFocusMask_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 ConstraintsKt_getMaxDimensionsAndFocusMask_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 31/92: `ConstraintsKt.throwInvalidConstraintException(II)V` throws `IllegalArgumentException`
with the formatted width/height message. -/
theorem constraintsKt_throwInvalidConstraintException_equiv (width height : UInt32) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cstUnitHooks [] (fun _ _ => none) 25
        ConstraintsKt_throwInvalidConstraintException_prog
        (cstUnitInitState [(0, .i32 width), (1, .i32 height)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str ("Can't represent a width of " ++ Jvm.i32ToDecimalString width ++
          " and height of " ++ Jvm.i32ToDecimalString height ++ " in Constraints")) := by
  let msg := "Can't represent a width of " ++ Jvm.i32ToDecimalString width ++
    " and height of " ++ Jvm.i32ToDecimalString height ++ " in Constraints"
  let st0 := cstUnitInitState [(0, .i32 width), (1, .i32 height)]
  let endSt : CstUnitState :=
    { pc := 6
      stack := [.heapRef 0]
      locals := st0.locals
      jvmHeap := { objects := #[.instance "java/lang/IllegalArgumentException"
        [("detailMessage", .str msg)]] }
      heap := () }
  refine ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 cstUnitHooks [] (fun _ _ => none) _ _ _ _ rfl ?_, rfl⟩
  dsimp only [st0, cstUnitInitState, initJvmState, endSt]
  jvm_step_n 4
  have hstep :
      Jvm.stepInstr cstUnitHooks
        (.invokedynamic "makeConcatWithConstants"
          "Can't represent a width of \x01 and height of \x01 in Constraints" "(II)Ljava/lang/String;")
        ⟨4, [.i32 height, .i32 width, .heapRef 0, .heapRef 0],
          (cstUnitInitState [(0, .i32 width), (1, .i32 height)]).locals,
          { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩ =
      .inl (some ⟨5, [.str msg, .heapRef 0, .heapRef 0],
          (cstUnitInitState [(0, .i32 width), (1, .i32 height)]).locals,
          { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩) := by
    change (match Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "Can't represent a width of \x01 and height of \x01 in Constraints"
        "(II)Ljava/lang/String;" [.i32 height, .i32 width, .heapRef 0, .heapRef 0]
        (cstUnitHooks.formatConcatArgExt { objects := #[.instance "java/lang/IllegalArgumentException" []] } ()) with
      | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk 5 (.str s :: stk')
          (cstUnitInitState [(0, .i32 width), (1, .i32 height)]).locals
          { objects := #[.instance "java/lang/IllegalArgumentException" []] } ()))
      | none => Sum.inr none) = _
    rw [cstUnit_evalConcat_invalidConstraint]
  change Jvm.runJvmResWithHandlersFast cstUnitHooks [] (fun _ _ => none) 21
    ConstraintsKt_throwInvalidConstraintException_prog 4
    (.invokedynamic "makeConcatWithConstants"
      "Can't represent a width of \x01 and height of \x01 in Constraints" "(II)Ljava/lang/String;" ::
      ConstraintsKt_throwInvalidConstraintException_prog.drop 5)
    ⟨4, [.i32 height, .i32 width, .heapRef 0, .heapRef 0],
      (cstUnitInitState [(0, .i32 width), (1, .i32 height)]).locals,
      { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩ = _
  rw [cstUnit_runHandlersFast_step_invokedyn hstep rfl]
  rfl

/-- 32/92: `ConstraintsKt.throwInvalidConstraintsSizeException(I)Ljava/lang/Void;` throws
`IllegalArgumentException` with the formatted size message. -/
theorem constraintsKt_throwInvalidConstraintsSizeException_equiv (size : UInt32) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers cstUnitHooks [] (fun _ _ => none) 25
        ConstraintsKt_throwInvalidConstraintsSizeException_prog
        (cstUnitInitState [(0, .i32 size)]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str ("Can't represent a size of " ++ Jvm.i32ToDecimalString size ++
          " in Constraints")) := by
  let msg := "Can't represent a size of " ++ Jvm.i32ToDecimalString size ++ " in Constraints"
  let st0 := cstUnitInitState [(0, .i32 size)]
  let endSt : CstUnitState :=
    { pc := 5
      stack := [.heapRef 0]
      locals := st0.locals
      jvmHeap := { objects := #[.instance "java/lang/IllegalArgumentException"
        [("detailMessage", .str msg)]] }
      heap := () }
  refine ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 cstUnitHooks [] (fun _ _ => none) _ _ _ _ rfl ?_, rfl⟩
  dsimp only [st0, cstUnitInitState, initJvmState, endSt]
  jvm_step_n 3
  have hstep :
      Jvm.stepInstr cstUnitHooks
        (.invokedynamic "makeConcatWithConstants"
          "Can't represent a size of \x01 in Constraints" "(I)Ljava/lang/String;")
        ⟨3, [.i32 size, .heapRef 0, .heapRef 0],
          (cstUnitInitState [(0, .i32 size)]).locals,
          { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩ =
      .inl (some ⟨4, [.str msg, .heapRef 0, .heapRef 0],
          (cstUnitInitState [(0, .i32 size)]).locals,
          { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩) := by
    change (match Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
        "Can't represent a size of \x01 in Constraints"
        "(I)Ljava/lang/String;" [.i32 size, .heapRef 0, .heapRef 0]
        (cstUnitHooks.formatConcatArgExt { objects := #[.instance "java/lang/IllegalArgumentException" []] } ()) with
      | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk 4 (.str s :: stk')
          (cstUnitInitState [(0, .i32 size)]).locals
          { objects := #[.instance "java/lang/IllegalArgumentException" []] } ()))
      | none => Sum.inr none) = _
    rw [cstUnit_evalConcat_invalidSize]
  change Jvm.runJvmResWithHandlersFast cstUnitHooks [] (fun _ _ => none) 22
    ConstraintsKt_throwInvalidConstraintsSizeException_prog 3
    (.invokedynamic "makeConcatWithConstants"
      "Can't represent a size of \x01 in Constraints" "(I)Ljava/lang/String;" ::
      ConstraintsKt_throwInvalidConstraintsSizeException_prog.drop 4)
    ⟨3, [.i32 size, .heapRef 0, .heapRef 0],
      (cstUnitInitState [(0, .i32 size)]).locals,
      { objects := #[.instance "java/lang/IllegalArgumentException" []] }, ()⟩ = _
  rw [cstUnit_runHandlersFast_step_invokedyn hstep rfl]
  rfl

/-- 33/92: `ConstraintsKt.createConstraints(IIII)J` packs `(minW, maxW, minH, maxH)` into Compose's
64-bit representation whenever `widthBits + heightBits ≤ 31`. -/
theorem constraintsKt_createConstraints_equiv (minW maxW minH maxH : UInt32)
    (hFits : cstUnitConstraintsFitsBudget minW maxW minH maxH = true) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 110 ConstraintsKt_createConstraints_prog
        (cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH), (3, .i32 maxH)]) =
        some (.i64 (cstUnitCreateConstraintsRaw minW maxW minH maxH), endSt) := by
  let st0 := cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH), (3, .i32 maxH)]
  let heightVal := if maxH == 2147483647 then minH else maxH
  let widthVal := if maxW == 2147483647 then minW else maxW
  let heightBits := cstUnitBitsNeedForSize heightVal
  let widthBits := cstUnitBitsNeedForSize widthVal
  let locs1 := Jvm.setLocal (Jvm.setLocal st0.locals 4 (.i32 heightVal)) 5 (.i32 heightBits)
  let locs2 := Jvm.setLocal (Jvm.setLocal locs1 6 (.i32 widthVal)) 7 (.i32 widthBits)
  have hHStep : ∃ k1, k1 ≤ 4 ∧
      Jvm.runJvmResFast cstUnitHooks 108 ConstraintsKt_createConstraints_prog 2
        (ConstraintsKt_createConstraints_prog.drop 2)
        ⟨2, [.i32 2147483647, .i32 maxH], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (108 - k1) ConstraintsKt_createConstraints_prog 6
        (ConstraintsKt_createConstraints_prog.drop 6)
        ⟨6, [.i32 heightVal], st0.locals, {}, ()⟩ := by
    cases hH : (maxH == 2147483647) with
    | true =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [heightVal]; simp only [hH, ↓reduceIte]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_if_icmpne_fall hH, cstUnit_s_iload (v := minH) rfl,
        Jvm.runJvmResFast_goto cstUnitHooks]
      rfl
    | false =>
      refine ⟨2, by omega, ?_⟩
      dsimp only [heightVal]; simp only [hH, Bool.false_eq_true, ↓reduceIte]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_if_icmpne_branch hH]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_s_iload (v := maxH) rfl]
  obtain ⟨k1, hk1, hStepH⟩ := hHStep
  obtain ⟨r1, hr1⟩ : ∃ r1, 108 - k1 = r1 + 6 := ⟨108 - k1 - 6, by omega⟩
  have hWStep : ∃ k2, k2 ≤ 4 ∧
      Jvm.runJvmResFast cstUnitHooks r1 ConstraintsKt_createConstraints_prog 12
        (ConstraintsKt_createConstraints_prog.drop 12)
        ⟨12, [.i32 2147483647, .i32 maxW], locs1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (r1 - k2) ConstraintsKt_createConstraints_prog 16
        (ConstraintsKt_createConstraints_prog.drop 16)
        ⟨16, [.i32 widthVal], locs1, {}, ()⟩ := by
    obtain ⟨r', rfl⟩ : ∃ r', r1 = r' + 4 := ⟨r1 - 4, by omega⟩
    cases hW : (maxW == 2147483647) with
    | true =>
      refine ⟨3, by omega, ?_⟩
      dsimp only [widthVal]; simp only [hW, ↓reduceIte]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_if_icmpne_fall hW, cstUnit_s_iload (v := minW) rfl,
        Jvm.runJvmResFast_goto cstUnitHooks]
      rw [show r' + 1 = r' + 4 - 3 by omega]; rfl
    | false =>
      refine ⟨2, by omega, ?_⟩
      dsimp only [widthVal]; simp only [hW, Bool.false_eq_true, ↓reduceIte]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_if_icmpne_branch hW]
      dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
      rw [cstUnit_s_iload (v := maxW) rfl]
      rw [show r' + 2 = r' + 4 - 2 by omega]
  obtain ⟨k2, hk2, hStepW⟩ := hWStep
  obtain ⟨r2, hr2⟩ : ∃ r2, r1 - k2 = r2 + 94 := ⟨r1 - k2 - 94, by omega⟩
  have hFits' : (widthBits + heightBits).toBitVec.sle (31 : UInt32).toBitVec = true := hFits
  let encMaxW := cstUnitEncodeMaxBound maxW
  let encMaxH := cstUnitEncodeMaxBound maxH
  let bitOff := widthBits - 13
  let fIdx := cstUnitBitOffsetToIndex bitOff
  let minHO := cstUnitMinHeightOffsets bitOff
  let maxHO := minHO + 31
  let packed := cstUnitCreateConstraintsRaw minW maxW minH maxH
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 110 ConstraintsKt_createConstraints_prog 0
    ConstraintsKt_createConstraints_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  dsimp only [ConstraintsKt_createConstraints_prog]
  rw [cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iconst]
  change Jvm.runJvmResFast cstUnitHooks 108 ConstraintsKt_createConstraints_prog 2
    (ConstraintsKt_createConstraints_prog.drop 2)
    ⟨2, [.i32 2147483647, .i32 maxH], st0.locals, {}, ()⟩ = _
  rw [hStepH, hr1]
  dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
  rw [cstUnit_s_istore, cstUnit_s_iload (v := heightVal) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_istore, cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iconst]
  change Jvm.runJvmResFast cstUnitHooks r1 ConstraintsKt_createConstraints_prog 12
    (ConstraintsKt_createConstraints_prog.drop 12)
    ⟨12, [.i32 2147483647, .i32 maxW], locs1, {}, ()⟩ = _
  rw [hStepW, hr2]
  dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
  rw [cstUnit_s_istore, cstUnit_s_iload (v := widthVal) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_istore, cstUnit_s_iload (v := widthBits) rfl, cstUnit_s_iload (v := heightBits) rfl,
    cstUnit_s_iadd, cstUnit_s_iconst, cstUnit_if_icmple_branch hFits']
  dsimp only [ConstraintsKt_createConstraints_prog, List.drop]
  rw [cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iconst, cstUnit_s_iadd, cstUnit_s_istore,
    cstUnit_s_iload (v := maxW + 1) rfl, cstUnit_s_iload (v := maxW + 1) rfl, cstUnit_s_iconst,
    cstUnit_s_ishr, cstUnit_s_iconst, cstUnit_s_ixor, cstUnit_s_iand, cstUnit_s_istore,
    cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iconst, cstUnit_s_iadd, cstUnit_s_istore,
    cstUnit_s_iload (v := maxH + 1) rfl, cstUnit_s_iload (v := maxH + 1) rfl, cstUnit_s_iconst,
    cstUnit_s_ishr, cstUnit_s_iconst, cstUnit_s_ixor, cstUnit_s_iand, cstUnit_s_istore,
    cstUnit_s_iload (v := widthBits) rfl, cstUnit_s_iconst, cstUnit_s_isub, cstUnit_s_istore,
    cstUnit_s_iload (v := bitOff) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iload (v := bitOff) rfl, cstUnit_s_iconst, cstUnit_s_ishr,
    cstUnit_s_iload (v := bitOff) rfl, cstUnit_s_iconst, cstUnit_s_iand, cstUnit_s_iadd,
    cstUnit_s_istore,
    cstUnit_s_iload (v := bitOff) rfl, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iconst, cstUnit_s_iload (v := bitOff) rfl, cstUnit_s_iadd, cstUnit_s_istore,
    cstUnit_s_iload (v := minHO) rfl, cstUnit_s_iconst, cstUnit_s_iadd, cstUnit_s_istore,
    cstUnit_s_iload (v := fIdx) rfl, cstUnit_s_i2l_iload,
    cstUnit_s_iload (v := minW) rfl, cstUnit_s_i2l_iconst, cstUnit_s_iconst, cstUnit_s_lshl,
    cstUnit_s_lor,
    cstUnit_s_iload (v := encMaxW) rfl, cstUnit_s_i2l_iconst, cstUnit_s_iconst, cstUnit_s_lshl,
    cstUnit_s_lor,
    cstUnit_s_iload (v := minH) rfl, cstUnit_s_i2l_iload,
    cstUnit_s_iload (v := minHO) rfl, cstUnit_s_lshl, cstUnit_s_lor,
    cstUnit_s_iload (v := encMaxH) rfl, cstUnit_s_i2l_iload,
    cstUnit_s_iload (v := maxHO) rfl, cstUnit_s_lshl, cstUnit_s_lor,
    cstUnit_s_lstore, cstUnit_s_lload (v := packed) rfl,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
  exact cstUnit_s_lreturn

/-- 34/92: `ConstraintsKt.bitsNeedForSizeUnchecked(I)I` classifies a dimension into `13/15/16/18/255` bits. -/
theorem constraintsKt_bitsNeedForSizeUnchecked_equiv (size : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog
        (cstUnitInitState [(0, .i32 size)]) =
        some (.i32 (cstUnitBitsNeedForSize size), endSt) := by
  let st0 := cstUnitInitState [(0, .i32 size)]
  unfold cstUnitBitsNeedForSize
  cases h1 : size.toBitVec.slt (8191 : UInt32).toBitVec with
  | true =>
    have hge1 : (8191 : UInt32).toBitVec.sle size.toBitVec = false := by
      rw [cstUnit_sle_iff_not_slt, h1]; rfl
    simp only [↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    change Jvm.runJvmResFast cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog 0
      ConstraintsKt_bitsNeedForSizeUnchecked_prog ⟨0, [], st0.locals, {}, ()⟩ = _
    dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog]
    rw [cstUnit_s_nop, cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
      cstUnit_if_icmpge_fall hge1, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
    exact cstUnit_s_ireturn
  | false =>
    have hge1 : (8191 : UInt32).toBitVec.sle size.toBitVec = true := by
      rw [cstUnit_sle_iff_not_slt, h1]; rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : size.toBitVec.slt (32767 : UInt32).toBitVec with
    | true =>
      have hge2 : (32767 : UInt32).toBitVec.sle size.toBitVec = false := by
        rw [cstUnit_sle_iff_not_slt, h2]; rfl
      simp only [↓reduceIte]
      apply Exists.intro
      apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
      change Jvm.runJvmResFast cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog 0
        ConstraintsKt_bitsNeedForSizeUnchecked_prog ⟨0, [], st0.locals, {}, ()⟩ = _
      dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog]
      rw [cstUnit_s_nop, cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
        cstUnit_if_icmpge_branch hge1]
      dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
      rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
        cstUnit_if_icmpge_fall hge2, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
      exact cstUnit_s_ireturn
    | false =>
      have hge2 : (32767 : UInt32).toBitVec.sle size.toBitVec = true := by
        rw [cstUnit_sle_iff_not_slt, h2]; rfl
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h3 : size.toBitVec.slt (65535 : UInt32).toBitVec with
      | true =>
        have hge3 : (65535 : UInt32).toBitVec.sle size.toBitVec = false := by
          rw [cstUnit_sle_iff_not_slt, h3]; rfl
        simp only [↓reduceIte]
        apply Exists.intro
        apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
        change Jvm.runJvmResFast cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog 0
          ConstraintsKt_bitsNeedForSizeUnchecked_prog ⟨0, [], st0.locals, {}, ()⟩ = _
        dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog]
        rw [cstUnit_s_nop, cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
          cstUnit_if_icmpge_branch hge1]
        dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
        rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge2]
        dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
        rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
          cstUnit_if_icmpge_fall hge3, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
        dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
        exact cstUnit_s_ireturn
      | false =>
        have hge3 : (65535 : UInt32).toBitVec.sle size.toBitVec = true := by
          rw [cstUnit_sle_iff_not_slt, h3]; rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h4 : size.toBitVec.slt (262143 : UInt32).toBitVec with
        | true =>
          have hge4 : (262143 : UInt32).toBitVec.sle size.toBitVec = false := by
            rw [cstUnit_sle_iff_not_slt, h4]; rfl
          simp only [↓reduceIte]
          apply Exists.intro
          apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
          change Jvm.runJvmResFast cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog 0
            ConstraintsKt_bitsNeedForSizeUnchecked_prog ⟨0, [], st0.locals, {}, ()⟩ = _
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog]
          rw [cstUnit_s_nop, cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
            cstUnit_if_icmpge_branch hge1]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge2]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge3]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
            cstUnit_if_icmpge_fall hge4, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          exact cstUnit_s_ireturn
        | false =>
          have hge4 : (262143 : UInt32).toBitVec.sle size.toBitVec = true := by
            rw [cstUnit_sle_iff_not_slt, h4]; rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply Exists.intro
          apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
          change Jvm.runJvmResFast cstUnitHooks 40 ConstraintsKt_bitsNeedForSizeUnchecked_prog 0
            ConstraintsKt_bitsNeedForSizeUnchecked_prog ⟨0, [], st0.locals, {}, ()⟩ = _
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog]
          rw [cstUnit_s_nop, cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst,
            cstUnit_if_icmpge_branch hge1]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge2]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge3]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge4]
          dsimp only [ConstraintsKt_bitsNeedForSizeUnchecked_prog, List.drop]
          rw [cstUnit_s_iconst]
          exact cstUnit_s_ireturn

/-- 35/92: `ConstraintsKt.maxAllowedForSize(I)I` returns the complementary max dimension for all
valid sizes `< 262143`. -/
theorem constraintsKt_maxAllowedForSize_equiv (size res : UInt32)
    (hres : cstUnitMaxAllowedForSize? size = some res) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 45 ConstraintsKt_maxAllowedForSize_prog
        (cstUnitInitState [(0, .i32 size)]) = some (.i32 res, endSt) := by
  let st0 := cstUnitInitState [(0, .i32 size)]
  unfold cstUnitMaxAllowedForSize? at hres
  cases h1 : size.toBitVec.slt (8191 : UInt32).toBitVec with
  | true =>
    simp only [h1, ↓reduceIte, Option.some.injEq] at hres; subst hres
    have hge1 : (8191 : UInt32).toBitVec.sle size.toBitVec = false := by
      rw [cstUnit_sle_iff_not_slt, h1]; rfl
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    change Jvm.runJvmResFast cstUnitHooks 45 ConstraintsKt_maxAllowedForSize_prog 0
      ConstraintsKt_maxAllowedForSize_prog ⟨0, [], st0.locals, {}, ()⟩ = _
    dsimp only [ConstraintsKt_maxAllowedForSize_prog]
    rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iload (v := size) rfl,
      cstUnit_s_iconst, cstUnit_if_icmpge_fall hge1, cstUnit_s_iconst,
      Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
    exact cstUnit_s_ireturn
  | false =>
    have hge1 : (8191 : UInt32).toBitVec.sle size.toBitVec = true := by
      rw [cstUnit_sle_iff_not_slt, h1]; rfl
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at hres
    cases h2 : size.toBitVec.slt (32767 : UInt32).toBitVec with
    | true =>
      simp only [h2, ↓reduceIte, Option.some.injEq] at hres; subst hres
      have hge2 : (32767 : UInt32).toBitVec.sle size.toBitVec = false := by
        rw [cstUnit_sle_iff_not_slt, h2]; rfl
      apply Exists.intro
      apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
      change Jvm.runJvmResFast cstUnitHooks 45 ConstraintsKt_maxAllowedForSize_prog 0
        ConstraintsKt_maxAllowedForSize_prog ⟨0, [], st0.locals, {}, ()⟩ = _
      dsimp only [ConstraintsKt_maxAllowedForSize_prog]
      rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iload (v := size) rfl,
        cstUnit_s_iconst, cstUnit_if_icmpge_branch hge1]
      dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
      rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_fall hge2,
        cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
      exact cstUnit_s_ireturn
    | false =>
      have hge2 : (32767 : UInt32).toBitVec.sle size.toBitVec = true := by
        rw [cstUnit_sle_iff_not_slt, h2]; rfl
      simp only [h2, Bool.false_eq_true, ↓reduceIte] at hres
      cases h3 : size.toBitVec.slt (65535 : UInt32).toBitVec with
      | true =>
        simp only [h3, ↓reduceIte, Option.some.injEq] at hres; subst hres
        have hge3 : (65535 : UInt32).toBitVec.sle size.toBitVec = false := by
          rw [cstUnit_sle_iff_not_slt, h3]; rfl
        apply Exists.intro
        apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
        change Jvm.runJvmResFast cstUnitHooks 45 ConstraintsKt_maxAllowedForSize_prog 0
          ConstraintsKt_maxAllowedForSize_prog ⟨0, [], st0.locals, {}, ()⟩ = _
        dsimp only [ConstraintsKt_maxAllowedForSize_prog]
        rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iload (v := size) rfl,
          cstUnit_s_iconst, cstUnit_if_icmpge_branch hge1]
        dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
        rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge2]
        dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
        rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_fall hge3,
          cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
        dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
        exact cstUnit_s_ireturn
      | false =>
        have hge3 : (65535 : UInt32).toBitVec.sle size.toBitVec = true := by
          rw [cstUnit_sle_iff_not_slt, h3]; rfl
        simp only [h3, Bool.false_eq_true, ↓reduceIte] at hres
        cases h4 : size.toBitVec.slt (262143 : UInt32).toBitVec with
        | true =>
          simp only [h4, ↓reduceIte, Option.some.injEq] at hres; subst hres
          have hge4 : (262143 : UInt32).toBitVec.sle size.toBitVec = false := by
            rw [cstUnit_sle_iff_not_slt, h4]; rfl
          apply Exists.intro
          apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
          change Jvm.runJvmResFast cstUnitHooks 45 ConstraintsKt_maxAllowedForSize_prog 0
            ConstraintsKt_maxAllowedForSize_prog ⟨0, [], st0.locals, {}, ()⟩ = _
          dsimp only [ConstraintsKt_maxAllowedForSize_prog]
          rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iload (v := size) rfl,
            cstUnit_s_iconst, cstUnit_if_icmpge_branch hge1]
          dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge2]
          dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_branch hge3]
          dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
          rw [cstUnit_s_iload (v := size) rfl, cstUnit_s_iconst, cstUnit_if_icmpge_fall hge4,
            cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_maxAllowedForSize_prog, List.drop]
          exact cstUnit_s_ireturn
        | false =>
          simp only [h4, Bool.false_eq_true, ↓reduceIte] at hres
          cases hres

/-- 36/92: `ConstraintsKt.Constraints(IIII)J` validates all four bounds and delegates to
`createConstraints`. -/
theorem constraintsKt_Constraints_equiv (minW maxW minH maxH : UInt32)
    (hValid : cstUnitValidBounds minW maxW minH maxH = true)
    (hFits : cstUnitConstraintsFitsBudget minW maxW minH maxH = true) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 70 ConstraintsKt_Constraints_prog
        (cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH), (3, .i32 maxH)]) =
        some (.i64 (cstUnitCreateConstraintsRaw minW maxW minH maxH), endSt) := by
  unfold cstUnitValidBounds at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid
  rcases hValid with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hcc : cstUnitCreateConstraints? minW maxW minH maxH =
      some (cstUnitCreateConstraintsRaw minW maxW minH maxH) := by
    simp [cstUnitCreateConstraints?, hFits]
  let st0 := cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH), (3, .i32 maxH)]
  let locs2 := Jvm.setLocal (Jvm.setLocal st0.locals 4 (.i32 1)) 5 (.i32 0)
  refine ⟨⟨48, [.i64 (cstUnitCreateConstraintsRaw minW maxW minH maxH)], locs2, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 70 ConstraintsKt_Constraints_prog 0
    ConstraintsKt_Constraints_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  dsimp only [ConstraintsKt_Constraints_prog]
  rw [cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iload (v := minW) rfl,
    cstUnit_if_icmplt_fall h1, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
  dsimp only [ConstraintsKt_Constraints_prog, List.drop]
  rw [cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iload (v := minH) rfl,
    cstUnit_if_icmplt_fall h2, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
  dsimp only [ConstraintsKt_Constraints_prog, List.drop]
  rw [cstUnit_s_iand, cstUnit_s_iload (v := minW) rfl, cstUnit_iflt_fall h3,
    cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
  dsimp only [ConstraintsKt_Constraints_prog, List.drop]
  rw [cstUnit_s_iand, cstUnit_s_iload (v := minH) rfl, cstUnit_iflt_fall h4,
    cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
  dsimp only [ConstraintsKt_Constraints_prog, List.drop]
  rw [cstUnit_s_iand, cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iload (v := ((1 &&& 1) &&& 1) &&& 1) rfl, cstUnit_ifne_branch rfl]
  dsimp only [ConstraintsKt_Constraints_prog, List.drop]
  rw [cstUnit_s_nop, cstUnit_s_iload (v := minW) rfl, cstUnit_s_iload (v := maxW) rfl,
    cstUnit_s_iload (v := minH) rfl, cstUnit_s_iload (v := maxH) rfl,
    cstUnit_s_invokestatic_createConstraints hcc]
  exact cstUnit_s_lreturn

/-- 37/92: `ConstraintsKt.Constraints$default` fills defaulted bounds (`0`, `Infinity`, `0`,
`Infinity`) according to `mask` and delegates to `ConstraintsKt.Constraints`. -/
theorem constraintsKt_Constraints_default_equiv (minW maxW minH maxH mask : UInt32)
    (effMinW effMaxW effMinH effMaxH : UInt32)
    (heMinW : effMinW = if (mask &&& 1) == 0 then minW else 0)
    (heMaxW : effMaxW = if (mask &&& 2) == 0 then maxW else cstUnitInfinity)
    (heMinH : effMinH = if (mask &&& 4) == 0 then minH else 0)
    (heMaxH : effMaxH = if (mask &&& 8) == 0 then maxH else cstUnitInfinity)
    (hValid : cstUnitValidBounds effMinW effMaxW effMinH effMaxH = true)
    (hFits : cstUnitConstraintsFitsBudget effMinW effMaxW effMinH effMaxH = true) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 ConstraintsKt_Constraints_default_prog
        (cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH),
          (3, .i32 maxH), (4, .i32 mask)]) =
        some (.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH), endSt) := by
  have hC : cstUnitConstraints? effMinW effMaxW effMinH effMaxH =
      some (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH) := by
    simp [cstUnitConstraints?, cstUnitCreateConstraints?, hValid, hFits]
  let st0 := cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH),
    (3, .i32 maxH), (4, .i32 mask)]
  obtain ⟨l1, k1, hk1, hl1o, hl1s, hstep1⟩ := cstUnit_constDefault_step (f := 54) (pc := 0) (maskSlot := 4)
    (slot := 0) (prog := ConstraintsKt_Constraints_default_prog)
    (rest := ConstraintsKt_Constraints_default_prog.drop 6)
    (mask := mask) (bit := 1) (dflt := 0) (locs := st0.locals) (jh := {}) rfl rfl rfl
  obtain ⟨l2, k2, hk2, hl2o, hl2s, hstep2⟩ := cstUnit_constDefault_step (f := 54 - k1) (pc := 6) (maskSlot := 4)
    (slot := 1) (prog := ConstraintsKt_Constraints_default_prog)
    (rest := ConstraintsKt_Constraints_default_prog.drop 12)
    (mask := mask) (bit := 2) (dflt := cstUnitInfinity) (locs := l1) (jh := {}) rfl rfl
    (by rw [hl1o 4 (by omega)]; rfl)
  obtain ⟨l3, k3, hk3, hl3o, hl3s, hstep3⟩ := cstUnit_constDefault_step (f := 54 - k1 - k2) (pc := 12) (maskSlot := 4)
    (slot := 2) (prog := ConstraintsKt_Constraints_default_prog)
    (rest := ConstraintsKt_Constraints_default_prog.drop 18)
    (mask := mask) (bit := 4) (dflt := 0) (locs := l2) (jh := {}) rfl rfl
    (by rw [hl2o 4 (by omega), hl1o 4 (by omega)]; rfl)
  obtain ⟨l4, k4, hk4, hl4o, hl4s, hstep4⟩ := cstUnit_constDefault_step (f := 54 - k1 - k2 - k3) (pc := 18) (maskSlot := 4)
    (slot := 3) (prog := ConstraintsKt_Constraints_default_prog)
    (rest := ConstraintsKt_Constraints_default_prog.drop 24)
    (mask := mask) (bit := 8) (dflt := cstUnitInfinity) (locs := l3) (jh := {}) rfl rfl
    (by rw [hl3o 4 (by omega), hl2o 4 (by omega), hl1o 4 (by omega)]; rfl)
  have hv0 : l4 0 = .i32 effMinW := by
    rw [hl4o 0 (by omega), hl3o 0 (by omega), hl2o 0 (by omega), hl1s, heMinW]
    cases ((mask &&& 1) == 0) <;> rfl
  have hv1 : l4 1 = .i32 effMaxW := by
    rw [hl4o 1 (by omega), hl3o 1 (by omega), hl2s, hl1o 1 (by omega), heMaxW]
    cases ((mask &&& 2) == 0) <;> rfl
  have hv2 : l4 2 = .i32 effMinH := by
    rw [hl4o 2 (by omega), hl3s, hl2o 2 (by omega), hl1o 2 (by omega), heMinH]
    cases ((mask &&& 4) == 0) <;> rfl
  have hv3 : l4 3 = .i32 effMaxH := by
    rw [hl4s, hl3o 3 (by omega), hl2o 3 (by omega), hl1o 3 (by omega), heMaxH]
    cases ((mask &&& 8) == 0) <;> rfl
  have hTail : ∀ rem, 6 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem ConstraintsKt_Constraints_default_prog 24
        (ConstraintsKt_Constraints_default_prog.drop 24) ⟨24, [], l4, {}, ()⟩ =
      some (.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH),
        ⟨29, [.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH)], l4, {}, ()⟩) := by
    intro rem hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 6 := ⟨rem - 6, by omega⟩
    dsimp only [ConstraintsKt_Constraints_default_prog, List.drop]
    rw [cstUnit_s_iload hv0, cstUnit_s_iload hv1, cstUnit_s_iload hv2, cstUnit_s_iload hv3,
      cstUnit_s_invokestatic_Constraints hC]
    exact cstUnit_s_lreturn
  refine ⟨⟨29, [.i64 (cstUnitCreateConstraintsRaw effMinW effMaxW effMinH effMaxH)], l4, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks (54 + 6) ConstraintsKt_Constraints_default_prog 0
    (ConstraintsKt_Constraints_default_prog.drop 0) ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hstep1]
  rw [show 54 + (6 - k1) = (54 - k1) + 6 by omega, hstep2]
  rw [show 54 - k1 + (6 - k2) = (54 - k1 - k2) + 6 by omega, hstep3]
  rw [show 54 - k1 - k2 + (6 - k3) = (54 - k1 - k2 - k3) + 6 by omega, hstep4]
  exact hTail _ (by omega)

/-- 38/92: `ConstraintsKt.constrain-N9IONVI(JJ)J` clamps all four bounds of `other` into `c`'s
ranges and constructs the resulting `Constraints`. -/
theorem constraintsKt_constrain_constraints_equiv (c other packed : UInt64)
    (hres : cstUnitConstrainConstraints? c other = some packed) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 220 ConstraintsKt_constrain_prog
        (cstUnitInitState [(0, .i64 c), (2, .i64 other)]) =
        some (.i64 packed, endSt) := by
  unfold cstUnitConstrainConstraints? at hres
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  let oMinW := cstUnitGetMinWidth other
  let oMaxW := cstUnitGetMaxWidth other
  let oMinH := cstUnitGetMinHeight other
  let oMaxH := cstUnitGetMaxHeight other
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i64 other)]
  have hStep : ∀ {rem pc : Nat} {a lo hi : UInt32} {srest : List CstUnitVal}
      {locs : Nat → CstUnitVal} {rest : List JvmInstr},
      ConstraintsKt_constrain_prog.drop pc =
        .if_icmpge (pc + 3) :: .iload 13 :: .goto (pc + 4) ::
        .iload 12 :: .istore 12 :: .iload 10 :: .istore 13 :: .iconst 0 :: .istore 14 ::
        .iload 12 :: .iload 13 :: .if_icmple (pc + 14) ::
        .iload 13 :: .goto (pc + 15) :: .iload 12 :: .nop :: rest →
      ConstraintsKt_constrain_prog.drop (pc + 3) =
        .iload 12 :: .istore 12 :: .iload 10 :: .istore 13 :: .iconst 0 :: .istore 14 ::
        .iload 12 :: .iload 13 :: .if_icmple (pc + 14) ::
        .iload 13 :: .goto (pc + 15) :: .iload 12 :: .nop :: rest →
      ConstraintsKt_constrain_prog.drop (pc + 4) =
        .istore 12 :: .iload 10 :: .istore 13 :: .iconst 0 :: .istore 14 ::
        .iload 12 :: .iload 13 :: .if_icmple (pc + 14) ::
        .iload 13 :: .goto (pc + 15) :: .iload 12 :: .nop :: rest →
      ConstraintsKt_constrain_prog.drop (pc + 14) = .iload 12 :: .nop :: rest →
      ConstraintsKt_constrain_prog.drop (pc + 15) = .nop :: rest →
      locs 12 = .i32 a → locs 13 = .i32 lo → locs 10 = .i32 hi →
      ∃ locs' k, k ≤ 18 ∧
        (∀ m, m ≠ 12 → m ≠ 13 → m ≠ 14 → locs' m = locs m) ∧
        Jvm.runJvmResFast cstUnitHooks (rem + 18) ConstraintsKt_constrain_prog pc
          (ConstraintsKt_constrain_prog.drop pc)
          ⟨pc, .i32 lo :: .i32 a :: srest, locs, {}, ()⟩ =
        Jvm.runJvmResFast cstUnitHooks (rem + (18 - k)) ConstraintsKt_constrain_prog (pc + 16) rest
          ⟨pc + 16, .i32 (cstUnitFastCoerceIn a lo hi) :: srest, locs', {}, ()⟩ := by
    intro rem pc a lo hi srest locs rest hd0 hd3 hd4 hd14 hd15 h12 h13 h10
    exact cstUnit_fastCoerceIn_block_step hd0 hd3 hd4 hd14 hd15
      (by omega) h12 h13 h10
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      4 (.i32 minW)) 5 (.i32 maxW)) 6 (.i32 minH)) 7 (.i32 maxH)) 8 (.i32 oMinW))
    9 (.i32 minW)) 10 (.i32 maxW)) 11 (.i32 0)) 12 (.i32 oMinW)) 13 (.i32 minW)) 14 (.i32 0)
  have hpre :
      Jvm.runJvmResFast cstUnitHooks 220 ConstraintsKt_constrain_prog 0 ConstraintsKt_constrain_prog
        ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (173 + 18) ConstraintsKt_constrain_prog 29
        (ConstraintsKt_constrain_prog.drop 29) ⟨29, [.i32 minW, .i32 oMinW], locs0, {}, ()⟩ := by
    dsimp only [ConstraintsKt_constrain_prog]
    rw [cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := other) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := maxW) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMinW) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMinW) rfl, cstUnit_s_iload (v := minW) rfl]
    rfl
  -- pc 29: clamp oMinW into [minW, maxW]
  obtain ⟨l1, k1, hk1, hl1, hs1⟩ := hStep (rem := 173) (pc := 29)
    (a := oMinW) (lo := minW) (hi := maxW) (srest := [])
    (locs := locs0) (rest := ConstraintsKt_constrain_prog.drop 45)
    rfl rfl rfl rfl rfl rfl rfl rfl
  -- step pc 45..62
  let locs1b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal l1 8 (.i32 oMaxW)) 9 (.i32 minW)) 10 (.i32 maxW))
    11 (.i32 0)) 12 (.i32 oMaxW)) 13 (.i32 minW)) 14 (.i32 0)
  have hmid1 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 36) ConstraintsKt_constrain_prog 45
        (ConstraintsKt_constrain_prog.drop 45)
        ⟨45, [.i32 (cstUnitFastCoerceIn oMinW minW maxW)], l1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 19) ConstraintsKt_constrain_prog 62
        (ConstraintsKt_constrain_prog.drop 62)
        ⟨62, [.i32 minW, .i32 oMaxW, .i32 (cstUnitFastCoerceIn oMinW minW maxW)],
          locs1b, {}, ()⟩ := by
    intro f'
    have h2 : l1 2 = .i64 other := by rw [hl1 2 (by omega) (by omega) (by omega)]; rfl
    have h4 : l1 4 = .i32 minW := by rw [hl1 4 (by omega) (by omega) (by omega)]; rfl
    have h5 : l1 5 = .i32 maxW := by rw [hl1 5 (by omega) (by omega) (by omega)]; rfl
    dsimp only [ConstraintsKt_constrain_prog, List.drop]
    rw [cstUnit_s_lload h2]
    rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
    rw [cstUnit_s_istore,
      cstUnit_s_iload (v := minW) (by simp [Jvm.setLocal, h4]), cstUnit_s_istore,
      cstUnit_s_iload (v := maxW) (by simp [Jvm.setLocal, h5]), cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMaxW) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMaxW) rfl, cstUnit_s_iload (v := minW) rfl]
  -- pc 62: clamp oMaxW into [minW, maxW]
  obtain ⟨l2, k2, hk2, hl2, hs2⟩ := hStep (rem := (173 - k1 - 18) + 1) (pc := 62)
    (a := oMaxW) (lo := minW) (hi := maxW)
    (srest := [.i32 (cstUnitFastCoerceIn oMinW minW maxW)]) (locs := locs1b)
    (rest := ConstraintsKt_constrain_prog.drop 78)
    rfl rfl rfl rfl rfl rfl rfl rfl
  -- step pc 78..95
  let locs2b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal l2 8 (.i32 oMinH)) 9 (.i32 minH)) 10 (.i32 maxH))
    11 (.i32 0)) 12 (.i32 oMinH)) 13 (.i32 minH)) 14 (.i32 0)
  have hmid2 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 36) ConstraintsKt_constrain_prog 78
        (ConstraintsKt_constrain_prog.drop 78)
        ⟨78, [.i32 (cstUnitFastCoerceIn oMaxW minW maxW),
          .i32 (cstUnitFastCoerceIn oMinW minW maxW)], l2, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 19) ConstraintsKt_constrain_prog 95
        (ConstraintsKt_constrain_prog.drop 95)
        ⟨95, [.i32 minH, .i32 oMinH, .i32 (cstUnitFastCoerceIn oMaxW minW maxW),
          .i32 (cstUnitFastCoerceIn oMinW minW maxW)],
          locs2b, {}, ()⟩ := by
    intro f'
    have h2 : l2 2 = .i64 other := by
      rw [hl2 2 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 2 (by omega) (by omega) (by omega)]; rfl
    have h6 : l2 6 = .i32 minH := by
      rw [hl2 6 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 6 (by omega) (by omega) (by omega)]; rfl
    have h7 : l2 7 = .i32 maxH := by
      rw [hl2 7 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 7 (by omega) (by omega) (by omega)]; rfl
    dsimp only [ConstraintsKt_constrain_prog, List.drop]
    rw [cstUnit_s_lload h2]
    rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
    rw [cstUnit_s_istore,
      cstUnit_s_iload (v := minH) (by simp [Jvm.setLocal, h6]), cstUnit_s_istore,
      cstUnit_s_iload (v := maxH) (by simp [Jvm.setLocal, h7]), cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMinH) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minH) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMinH) rfl, cstUnit_s_iload (v := minH) rfl]
  -- pc 95: clamp oMinH into [minH, maxH]
  obtain ⟨l3, k3, hk3, hl3, hs3⟩ := hStep (rem := (173 - k1 - k2 - 35) + 1) (pc := 95)
    (a := oMinH) (lo := minH) (hi := maxH)
    (srest := [.i32 (cstUnitFastCoerceIn oMaxW minW maxW),
      .i32 (cstUnitFastCoerceIn oMinW minW maxW)]) (locs := locs2b)
    (rest := ConstraintsKt_constrain_prog.drop 111)
    rfl rfl rfl rfl rfl rfl rfl rfl
  -- step pc 111..128
  let locs3b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal l3 8 (.i32 oMaxH)) 9 (.i32 minH)) 10 (.i32 maxH))
    11 (.i32 0)) 12 (.i32 oMaxH)) 13 (.i32 minH)) 14 (.i32 0)
  have hmid3 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 36) ConstraintsKt_constrain_prog 111
        (ConstraintsKt_constrain_prog.drop 111)
        ⟨111, [.i32 (cstUnitFastCoerceIn oMinH minH maxH),
          .i32 (cstUnitFastCoerceIn oMaxW minW maxW),
          .i32 (cstUnitFastCoerceIn oMinW minW maxW)], l3, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 19) ConstraintsKt_constrain_prog 128
        (ConstraintsKt_constrain_prog.drop 128)
        ⟨128, [.i32 minH, .i32 oMaxH, .i32 (cstUnitFastCoerceIn oMinH minH maxH),
          .i32 (cstUnitFastCoerceIn oMaxW minW maxW),
          .i32 (cstUnitFastCoerceIn oMinW minW maxW)],
          locs3b, {}, ()⟩ := by
    intro f'
    have h2 : l3 2 = .i64 other := by
      rw [hl3 2 (by omega) (by omega) (by omega)]
      simp only [locs2b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl2 2 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 2 (by omega) (by omega) (by omega)]; rfl
    have h6 : l3 6 = .i32 minH := by
      rw [hl3 6 (by omega) (by omega) (by omega)]
      simp only [locs2b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl2 6 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 6 (by omega) (by omega) (by omega)]; rfl
    have h7 : l3 7 = .i32 maxH := by
      rw [hl3 7 (by omega) (by omega) (by omega)]
      simp only [locs2b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl2 7 (by omega) (by omega) (by omega)]
      simp only [locs1b, Jvm.setLocal, Nat.reduceEqDiff, ↓reduceIte]
      rw [hl1 7 (by omega) (by omega) (by omega)]; rfl
    dsimp only [ConstraintsKt_constrain_prog, List.drop]
    rw [cstUnit_s_lload h2]
    rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
    rw [cstUnit_s_istore,
      cstUnit_s_iload (v := minH) (by simp [Jvm.setLocal, h6]), cstUnit_s_istore,
      cstUnit_s_iload (v := maxH) (by simp [Jvm.setLocal, h7]), cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMaxH) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minH) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := oMaxH) rfl, cstUnit_s_iload (v := minH) rfl]
  -- pc 128: clamp oMaxH into [minH, maxH]
  obtain ⟨l4, k4, hk4, _, hs4⟩ := hStep (rem := (173 - k1 - k2 - k3 - 52) + 1) (pc := 128)
    (a := oMaxH) (lo := minH) (hi := maxH)
    (srest := [.i32 (cstUnitFastCoerceIn oMinH minH maxH),
      .i32 (cstUnitFastCoerceIn oMaxW minW maxW),
      .i32 (cstUnitFastCoerceIn oMinW minW maxW)]) (locs := locs3b)
    (rest := ConstraintsKt_constrain_prog.drop 144)
    rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨r', hr'⟩ : ∃ r', ((173 - k1 - k2 - k3 - 52) + 1 + (18 - k4)) = r' + 5 :=
    ⟨((173 - k1 - k2 - k3 - 52) + 1 + (18 - k4)) - 5, by omega⟩
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 220 ConstraintsKt_constrain_prog 0 ConstraintsKt_constrain_prog
    ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hpre, hs1]
  rw [show 173 + (18 - k1) = (173 - k1 - 18) + 36 by omega, hmid1]
  rw [show (173 - k1 - 18) + 19 = ((173 - k1 - 18) + 1) + 18 by omega, hs2]
  rw [show (173 - k1 - 18) + 1 + (18 - k2) = (173 - k1 - k2 - 35) + 36 by omega, hmid2]
  rw [show (173 - k1 - k2 - 35) + 19 = ((173 - k1 - k2 - 35) + 1) + 18 by omega, hs3]
  rw [show (173 - k1 - k2 - 35) + 1 + (18 - k3) = (173 - k1 - k2 - k3 - 52) + 36 by omega, hmid3]
  rw [show (173 - k1 - k2 - k3 - 52) + 19 = ((173 - k1 - k2 - k3 - 52) + 1) + 18 by omega, hs4, hr']
  dsimp only [ConstraintsKt_constrain_prog, List.drop]
  rw [cstUnit_s_invokestatic_Constraints hres, cstUnit_s_lreturn]

/-- 39/92: `ConstraintsKt.constrain-4WqzIAM(JJ)J` constrains `size : IntSize` within `c`'s width and
height bounds and packs the resulting `IntSize`. -/
theorem constraintsKt_constrain_size_equiv (c size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 160 ConstraintsKt_constrain_1_prog
        (cstUnitInitState [(0, .i64 c), (2, .i64 size)]) =
        some (.i64 (cstUnitConstrainSize c size), endSt) := by
  unfold cstUnitConstrainSize cstUnitConstrainWidth cstUnitConstrainHeight
  let w := cstUnitUnpackHiI32 size
  let h := cstUnitUnpackLoI32 size
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  rw [← cstUnit_pack_fused]
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i64 size)]
  have hwRaw : (UInt64.ofBitVec (size.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 = w :=
    cstUnit_lshr32_toUInt32 size
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals
      4 (.i64 size)) 6 (.i32 0)) 7 (.i64 size)) 9 (.i32 0)) 4 (.i32 w))
    5 (.i32 minW)) 6 (.i32 maxW)) 7 (.i32 0)) 8 (.i32 w)) 9 (.i32 minW)) 10 (.i32 0)
  have hpre :
      Jvm.runJvmResFast cstUnitHooks 160 ConstraintsKt_constrain_1_prog 0 ConstraintsKt_constrain_1_prog
        ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (112 + 18) ConstraintsKt_constrain_1_prog 30
        (ConstraintsKt_constrain_1_prog.drop 30) ⟨30, [.i32 minW, .i32 w], locs0, {}, ()⟩ := by
    dsimp only [ConstraintsKt_constrain_1_prog]
    rw [cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_iconst, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_nop, hwRaw, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := w) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := w) rfl, cstUnit_s_iload (v := minW) rfl]
    rfl
  -- pc 30: clamp w into [minW, maxW] (vSlot=8, loSlot=9, hiSlot=6, tmpSlot=10)
  obtain ⟨l1, k1, hk1, hl1, hs1⟩ := cstUnit_fastCoerceIn_block_step (f := 112) (pc := 30)
    (vSlot := 8) (loSlot := 9) (hiSlot := 6) (tmpSlot := 10)
    (prog := ConstraintsKt_constrain_1_prog) (rest := ConstraintsKt_constrain_1_prog.drop 46)
    (a := w) (lo := minW) (hi := maxW) (srest := []) (locs := locs0) (jh := {})
    rfl rfl rfl rfl rfl (by omega) rfl rfl rfl
  -- step pc 46..77
  let locs1b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal l1 4 (.i32 (cstUnitFastCoerceIn w minW maxW)))
        5 (.i64 size)) 7 (.i32 0)) 8 (.i64 size)) 10 (.i32 0))
      5 (.i32 h)) 6 (.i32 minH)) 7 (.i32 maxH)) 8 (.i32 0))
    9 (.i32 h)) 10 (.i32 minH)) 11 (.i32 0)
  have hmid : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 40) ConstraintsKt_constrain_1_prog 46
        (ConstraintsKt_constrain_1_prog.drop 46)
        ⟨46, [.i32 (cstUnitFastCoerceIn w minW maxW)], l1, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 9) ConstraintsKt_constrain_1_prog 77
        (ConstraintsKt_constrain_1_prog.drop 77)
        ⟨77, [.i32 minH, .i32 h], locs1b, {}, ()⟩ := by
    intro f'
    have h0 : l1 0 = .i64 c := by rw [hl1 0 (by omega) (by omega) (by omega)]; rfl
    have h2 : l1 2 = .i64 size := by rw [hl1 2 (by omega) (by omega) (by omega)]; rfl
    have hhRaw : (size &&& 4294967295).toUInt32 = h := cstUnit_and_low32_toUInt32 size
    dsimp only [ConstraintsKt_constrain_1_prog, List.drop]
    rw [cstUnit_s_istore,
      cstUnit_s_lload (v := size) (by simp [Jvm.setLocal, h2]), cstUnit_s_lstore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lconst, cstUnit_s_land,
      cstUnit_s_l2i, cstUnit_s_nop, hhRaw, cstUnit_s_istore,
      cstUnit_s_lload (v := c) (by simp [Jvm.setLocal, h0]),
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_istore,
      cstUnit_s_lload (v := c) (by simp [Jvm.setLocal, h0]),
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := h) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minH) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := h) rfl, cstUnit_s_iload (v := minH) rfl]
  -- pc 77: clamp h into [minH, maxH] (vSlot=9, loSlot=10, hiSlot=7, tmpSlot=11)
  obtain ⟨l2, k2, hk2, hl2, hs2⟩ := cstUnit_fastCoerceIn_block_step (f := (112 - k1 - 22) - 9)
    (pc := 77) (vSlot := 9) (loSlot := 10) (hiSlot := 7) (tmpSlot := 11)
    (prog := ConstraintsKt_constrain_1_prog) (rest := ConstraintsKt_constrain_1_prog.drop 93)
    (a := h) (lo := minH) (hi := maxH) (srest := []) (locs := locs1b) (jh := {})
    rfl rfl rfl rfl rfl (by omega) rfl rfl rfl
  obtain ⟨r', hr'⟩ : ∃ r', ((112 - k1 - 22) - 9 + (18 - k2)) = r' + 25 :=
    ⟨((112 - k1 - 22) - 9 + (18 - k2)) - 25, by omega⟩
  have hl4 : l2 4 = .i32 (cstUnitFastCoerceIn w minW maxW) := by
    rw [hl2 4 (by omega) (by omega) (by omega)]
    simp [locs1b, Jvm.setLocal]
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 160 ConstraintsKt_constrain_1_prog 0
    ConstraintsKt_constrain_1_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hpre, hs1]
  rw [show 112 + (18 - k1) = (112 - k1 - 22) + 40 by omega, hmid]
  rw [show (112 - k1 - 22) + 9 = ((112 - k1 - 22) - 9) + 18 by omega, hs2, hr']
  dsimp only [ConstraintsKt_constrain_1_prog, List.drop]
  rw [cstUnit_s_istore, cstUnit_s_nop, cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iload (v := cstUnitFastCoerceIn w minW maxW) (by simp [Jvm.setLocal, hl4]),
    cstUnit_s_istore,
    cstUnit_s_iload (v := cstUnitFastCoerceIn h minH maxH) rfl, cstUnit_s_istore,
    cstUnit_s_iconst, cstUnit_s_istore,
    cstUnit_s_iload (v := cstUnitFastCoerceIn w minW maxW) rfl,
    cstUnit_s_i2l_iconst, cstUnit_s_iconst, cstUnit_s_lshl,
    cstUnit_s_iload (v := cstUnitFastCoerceIn h minH maxH) rfl, cstUnit_s_i2l_zext,
    cstUnit_s_lor,
    Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
    cstUnit_s_lreturn]

/-- 40/92: `ConstraintsKt.constrainWidth-K40F9xA(JI)I` clamps `width` to `[minWidth, maxWidth]`. -/
theorem constraintsKt_constrainWidth_equiv (c : UInt64) (width : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 ConstraintsKt_constrainWidth_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 width)]) =
        some (.i32 (cstUnitConstrainWidth c width), endSt) := by
  unfold cstUnitConstrainWidth
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i32 width)]
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal st0.locals 3 (.i32 width)) 4 (.i32 minW)) 5 (.i32 maxW))
    6 (.i32 0)) 7 (.i32 width)) 8 (.i32 minW)) 9 (.i32 0)
  have hpre :
      Jvm.runJvmResFast cstUnitHooks 60 ConstraintsKt_constrainWidth_prog 0
        ConstraintsKt_constrainWidth_prog ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (24 + 18) ConstraintsKt_constrainWidth_prog 18
        (ConstraintsKt_constrainWidth_prog.drop 18) ⟨18, [.i32 minW, .i32 width], locs0, {}, ()⟩ := by
    dsimp only [ConstraintsKt_constrainWidth_prog]
    rw [cstUnit_s_iload (v := width) rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := width) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := width) rfl, cstUnit_s_iload (v := minW) rfl]
    rfl
  obtain ⟨l1, k1, hk1, _, hs1⟩ := cstUnit_fastCoerceIn_block_step (f := 24) (pc := 18)
    (vSlot := 7) (loSlot := 8) (hiSlot := 5) (tmpSlot := 9)
    (prog := ConstraintsKt_constrainWidth_prog) (rest := ConstraintsKt_constrainWidth_prog.drop 34)
    (a := width) (lo := minW) (hi := maxW) (srest := []) (locs := locs0) (jh := {})
    rfl rfl rfl rfl rfl (by omega) rfl rfl rfl
  obtain ⟨r', hr'⟩ : ∃ r', 24 + (18 - k1) = r' + 3 := ⟨24 + (18 - k1) - 3, by omega⟩
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 60 ConstraintsKt_constrainWidth_prog 0
    ConstraintsKt_constrainWidth_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hpre, hs1, hr']
  dsimp only [ConstraintsKt_constrainWidth_prog, List.drop]
  rw [cstUnit_s_ireturn]

/-- 41/92: `ConstraintsKt.constrainHeight-K40F9xA(JI)I` clamps `height` to `[minHeight, maxHeight]`. -/
theorem constraintsKt_constrainHeight_equiv (c : UInt64) (height : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 60 ConstraintsKt_constrainHeight_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 height)]) =
        some (.i32 (cstUnitConstrainHeight c height), endSt) := by
  unfold cstUnitConstrainHeight
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i32 height)]
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal st0.locals 3 (.i32 height)) 4 (.i32 minH)) 5 (.i32 maxH))
    6 (.i32 0)) 7 (.i32 height)) 8 (.i32 minH)) 9 (.i32 0)
  have hpre :
      Jvm.runJvmResFast cstUnitHooks 60 ConstraintsKt_constrainHeight_prog 0
        ConstraintsKt_constrainHeight_prog ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (24 + 18) ConstraintsKt_constrainHeight_prog 18
        (ConstraintsKt_constrainHeight_prog.drop 18) ⟨18, [.i32 minH, .i32 height], locs0, {}, ()⟩ := by
    dsimp only [ConstraintsKt_constrainHeight_prog]
    rw [cstUnit_s_iload (v := height) rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := height) rfl, cstUnit_s_istore,
      cstUnit_s_iload (v := minH) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := height) rfl, cstUnit_s_iload (v := minH) rfl]
    rfl
  obtain ⟨l1, k1, hk1, _, hs1⟩ := cstUnit_fastCoerceIn_block_step (f := 24) (pc := 18)
    (vSlot := 7) (loSlot := 8) (hiSlot := 5) (tmpSlot := 9)
    (prog := ConstraintsKt_constrainHeight_prog) (rest := ConstraintsKt_constrainHeight_prog.drop 34)
    (a := height) (lo := minH) (hi := maxH) (srest := []) (locs := locs0) (jh := {})
    rfl rfl rfl rfl rfl (by omega) rfl rfl rfl
  obtain ⟨r', hr'⟩ : ∃ r', 24 + (18 - k1) = r' + 3 := ⟨24 + (18 - k1) - 3, by omega⟩
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 60 ConstraintsKt_constrainHeight_prog 0
    ConstraintsKt_constrainHeight_prog ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hpre, hs1, hr']
  dsimp only [ConstraintsKt_constrainHeight_prog, List.drop]
  rw [cstUnit_s_ireturn]

/-- 42/92: `ConstraintsKt.isSatisfiedBy-4WqzIAM(JJ)Z` returns `1` iff `size.width ∈ [minW, maxW]`
and `size.height ∈ [minH, maxH]`. -/
theorem constraintsKt_isSatisfiedBy_equiv (c size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog
        (cstUnitInitState [(0, .i64 c), (2, .i64 size)]) =
        some (.i32 (if cstUnitIsSatisfiedBy c size then 1 else 0), endSt) := by
  unfold cstUnitIsSatisfiedBy
  let w := cstUnitUnpackHiI32 size
  let h := cstUnitUnpackLoI32 size
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i64 size)]
  have hwRaw : (UInt64.ofBitVec (size.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 = w :=
    cstUnit_lshr32_toUInt32 size
  have hhRaw : (size &&& 4294967295).toUInt32 = h := cstUnit_and_low32_toUInt32 size
  let locsW := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal st0.locals 4 (.i32 minW)) 5 (.i32 maxW)) 7 (.i64 size))
    9 (.i32 0)) 10 (.i64 size)) 12 (.i32 0)) 6 (.i32 w)
  have hPreW :
      Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
        ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks 78 ConstraintsKt_isSatisfiedBy_prog 22
        (ConstraintsKt_isSatisfiedBy_prog.drop 22) ⟨22, [.i32 w, .i32 minW], locsW, {}, ()⟩ := by
    dsimp only [ConstraintsKt_isSatisfiedBy_prog]
    rw [cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_iconst, cstUnit_s_lshr, cstUnit_s_l2i,
      cstUnit_s_nop, hwRaw, cstUnit_s_istore,
      cstUnit_s_iload (v := minW) rfl, cstUnit_s_iload (v := w) rfl]
    rfl
  let locsH := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal locsW 4 (.i32 minH)) 5 (.i32 maxH)) 7 (.i64 size))
    9 (.i32 0)) 10 (.i64 size)) 12 (.i32 0)) 6 (.i32 h)
  have hPreH : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 22) ConstraintsKt_isSatisfiedBy_prog 32
        (ConstraintsKt_isSatisfiedBy_prog.drop 32) ⟨32, [], locsW, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks f' ConstraintsKt_isSatisfiedBy_prog 54
        (ConstraintsKt_isSatisfiedBy_prog.drop 54) ⟨54, [.i32 h, .i32 minH], locsH, {}, ()⟩ := by
    intro f'
    dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
    rw [cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lstore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_lload (v := size) rfl, cstUnit_s_lconst, cstUnit_s_land, cstUnit_s_l2i,
      cstUnit_s_nop, hhRaw, cstUnit_s_istore,
      cstUnit_s_iload (v := minH) rfl, cstUnit_s_iload (v := h) rfl]
  cases h1 : minW.toBitVec.sle w.toBitVec with
  | false =>
    have hgt1 : w.toBitVec.slt minW.toBitVec = true := by
      rw [cstUnit_slt_iff_not_sle, h1]; rfl
    simp only [minW, w, h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    change Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
      ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ = _
    rw [hPreW]
    dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
    rw [cstUnit_if_icmpgt_branch hgt1]
    dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
    rw [cstUnit_s_iconst, cstUnit_ifeq_branch rfl]
    dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
    rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
  | true =>
    have hgt1 : w.toBitVec.slt minW.toBitVec = false := by
      rw [cstUnit_slt_iff_not_sle, h1]; rfl
    cases h2 : w.toBitVec.sle maxW.toBitVec with
    | false =>
      have hgt2 : maxW.toBitVec.slt w.toBitVec = true := by
        rw [cstUnit_slt_iff_not_sle, h2]; rfl
      simp only [minW, maxW, w, h1, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro
      apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
      change Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
        ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ = _
      rw [hPreW]
      dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
      rw [cstUnit_if_icmpgt_fall hgt1, cstUnit_s_iload (v := w) rfl, cstUnit_s_iload (v := maxW) rfl,
        cstUnit_if_icmpgt_branch hgt2]
      dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
      rw [cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
      rw [cstUnit_ifeq_branch rfl]
      dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
      rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
    | true =>
      have hgt2 : maxW.toBitVec.slt w.toBitVec = false := by
        rw [cstUnit_slt_iff_not_sle, h2]; rfl
      cases h3 : minH.toBitVec.sle h.toBitVec with
      | false =>
        have hgt3 : h.toBitVec.slt minH.toBitVec = true := by
          rw [cstUnit_slt_iff_not_sle, h3]; rfl
        simp only [minW, maxW, minH, w, h, h1, h2, h3, Bool.true_and, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte]
        apply Exists.intro
        apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
        change Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
          ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ = _
        rw [hPreW]
        dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
        rw [cstUnit_if_icmpgt_fall hgt1, cstUnit_s_iload (v := w) rfl, cstUnit_s_iload (v := maxW) rfl,
          cstUnit_if_icmpgt_fall hgt2, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
        dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
        rw [cstUnit_ifeq_fall rfl]
        change Jvm.runJvmResFast cstUnitHooks (49 + 22) ConstraintsKt_isSatisfiedBy_prog 32
          (ConstraintsKt_isSatisfiedBy_prog.drop 32) ⟨32, [], locsW, {}, ()⟩ = _
        rw [hPreH]
        dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
        rw [cstUnit_if_icmpgt_branch hgt3]
        dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
        rw [cstUnit_s_iconst, cstUnit_ifeq_branch rfl]
        dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
        rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
      | true =>
        have hgt3 : h.toBitVec.slt minH.toBitVec = false := by
          rw [cstUnit_slt_iff_not_sle, h3]; rfl
        cases h4 : h.toBitVec.sle maxH.toBitVec with
        | false =>
          have hgt4 : maxH.toBitVec.slt h.toBitVec = true := by
            rw [cstUnit_slt_iff_not_sle, h4]; rfl
          simp only [minW, maxW, minH, maxH, w, h, h1, h2, h3, h4, Bool.true_and,
            Bool.false_eq_true, ↓reduceIte]
          apply Exists.intro
          apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
          change Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
            ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ = _
          rw [hPreW]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_if_icmpgt_fall hgt1, cstUnit_s_iload (v := w) rfl, cstUnit_s_iload (v := maxW) rfl,
            cstUnit_if_icmpgt_fall hgt2, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_ifeq_fall rfl]
          change Jvm.runJvmResFast cstUnitHooks (49 + 22) ConstraintsKt_isSatisfiedBy_prog 32
            (ConstraintsKt_isSatisfiedBy_prog.drop 32) ⟨32, [], locsW, {}, ()⟩ = _
          rw [hPreH]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_if_icmpgt_fall hgt3, cstUnit_s_iload (v := h) rfl, cstUnit_s_iload (v := maxH) rfl,
            cstUnit_if_icmpgt_branch hgt4]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_ifeq_branch rfl]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_s_iconst]; exact cstUnit_s_ireturn
        | true =>
          have hgt4 : maxH.toBitVec.slt h.toBitVec = false := by
            rw [cstUnit_slt_iff_not_sle, h4]; rfl
          simp only [minW, maxW, minH, maxH, w, h, h1, h2, h3, h4, Bool.true_and, ↓reduceIte]
          apply Exists.intro
          apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
          change Jvm.runJvmResFast cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog 0
            ConstraintsKt_isSatisfiedBy_prog ⟨0, [], st0.locals, {}, ()⟩ = _
          rw [hPreW]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_if_icmpgt_fall hgt1, cstUnit_s_iload (v := w) rfl, cstUnit_s_iload (v := maxW) rfl,
            cstUnit_if_icmpgt_fall hgt2, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_ifeq_fall rfl]
          change Jvm.runJvmResFast cstUnitHooks (49 + 22) ConstraintsKt_isSatisfiedBy_prog 32
            (ConstraintsKt_isSatisfiedBy_prog.drop 32) ⟨32, [], locsW, {}, ()⟩ = _
          rw [hPreH]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_if_icmpgt_fall hgt3, cstUnit_s_iload (v := h) rfl, cstUnit_s_iload (v := maxH) rfl,
            cstUnit_if_icmpgt_fall hgt4, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          rw [cstUnit_ifeq_fall rfl, cstUnit_s_iconst, Jvm.runJvmResFast_goto cstUnitHooks]
          dsimp only [ConstraintsKt_isSatisfiedBy_prog, List.drop]
          exact cstUnit_s_ireturn

/-- 43/92: `ConstraintsKt.offset-NN6Ew-U(JII)J` offsets all four bounds by `(horizontal, vertical)`
clamped at `0` (preserving `Infinity` on unbounded maxes) and packs the resulting `Constraints`. -/
theorem constraintsKt_offset_equiv (c : UInt64) (horizontal vertical : UInt32) (packed : UInt64)
    (hres : cstUnitOffset? c horizontal vertical = some packed) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 140 ConstraintsKt_offset_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 horizontal), (3, .i32 vertical)]) =
        some (.i64 packed, endSt) := by
  unfold cstUnitOffset? at hres
  let minW := cstUnitGetMinWidth c
  let maxW := cstUnitGetMaxWidth c
  let minH := cstUnitGetMinHeight c
  let maxH := cstUnitGetMaxHeight c
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i32 horizontal), (3, .i32 vertical)]
  let locs0 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 4 (.i32 (minW + horizontal)))
    5 (.i32 0)) 6 (.i32 0)
  have hpre :
      Jvm.runJvmResFast cstUnitHooks 140 ConstraintsKt_offset_prog 0 ConstraintsKt_offset_prog
        ⟨0, [], st0.locals, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (126 + 4) ConstraintsKt_offset_prog 10
        (ConstraintsKt_offset_prog.drop 10) ⟨10, [.i32 (minW + horizontal)], locs0, {}, ()⟩ := by
    dsimp only [ConstraintsKt_offset_prog]
    rw [cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_iload (v := horizontal) rfl, cstUnit_s_iadd, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := minW + horizontal) rfl]
    rfl
  -- pc 10: coerceAtLeast0 (minW + horizontal)
  obtain ⟨k1, hk1, hs1⟩ := cstUnit_coerce0_block_step (f := 126) (pc := 10)
    (prog := ConstraintsKt_offset_prog) (rest := ConstraintsKt_offset_prog.drop 14)
    (a := minW + horizontal) (srest := []) (locs := locs0) (jh := {}) rfl rfl rfl rfl rfl
  -- step pc 14..23
  let locs1b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 4 (.i32 maxW)) 5 (.i32 horizontal)) 6 (.i32 0)
  have hmid1 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 30) ConstraintsKt_offset_prog 14
        (ConstraintsKt_offset_prog.drop 14)
        ⟨14, [.i32 (cstUnitCoerceAtLeast0 (minW + horizontal))], locs0, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 21) ConstraintsKt_offset_prog 23
        (ConstraintsKt_offset_prog.drop 23)
        ⟨23, [.i32 2147483647, .i32 maxW, .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))],
          locs1b, {}, ()⟩ := by
    intro f'
    dsimp only [ConstraintsKt_offset_prog, List.drop]
    rw [cstUnit_s_lload (v := c) rfl,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_istore,
      cstUnit_s_iload (v := horizontal) rfl, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := maxW) rfl, cstUnit_s_iconst]
  -- pc 23: addMaxWithMinimum maxW horizontal
  obtain ⟨l2, k2, hk2, hl2, hs2⟩ := cstUnit_addMax_block_step (f := (126 - k1 - 26) + 3) (pc := 23)
    (prog := ConstraintsKt_offset_prog) (rest := ConstraintsKt_offset_prog.drop 40)
    (m := maxW) (d := horizontal)
    (srest := [.i32 (cstUnitCoerceAtLeast0 (minW + horizontal))]) (locs := locs1b) (jh := {})
    rfl rfl rfl rfl rfl rfl
  -- step pc 40..50
  let locs2b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l2 4 (.i32 (minH + vertical)))
    5 (.i32 0)) 6 (.i32 0)
  have hmid2 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 30) ConstraintsKt_offset_prog 40
        (ConstraintsKt_offset_prog.drop 40)
        ⟨40, [.i32 (cstUnitAddMaxWithMinimum maxW horizontal),
          .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))], l2, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 20) ConstraintsKt_offset_prog 50
        (ConstraintsKt_offset_prog.drop 50)
        ⟨50, [.i32 (minH + vertical), .i32 (cstUnitAddMaxWithMinimum maxW horizontal),
          .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))], locs2b, {}, ()⟩ := by
    intro f'
    have h0 : l2 0 = .i64 c := by rw [hl2 0 (by omega)]; rfl
    have h3 : l2 3 = .i32 vertical := by rw [hl2 3 (by omega)]; rfl
    dsimp only [ConstraintsKt_offset_prog, List.drop]
    rw [cstUnit_s_lload h0,
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_iload h3, cstUnit_s_iadd, cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := minH + vertical) rfl]
  -- pc 50: coerceAtLeast0 (minH + vertical)
  obtain ⟨k3, hk3, hs3⟩ := cstUnit_coerce0_block_step (f := (126 - k1 - k2 - 35) + 16) (pc := 50)
    (prog := ConstraintsKt_offset_prog) (rest := ConstraintsKt_offset_prog.drop 54)
    (a := minH + vertical)
    (srest := [.i32 (cstUnitAddMaxWithMinimum maxW horizontal),
      .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))]) (locs := locs2b) (jh := {})
    rfl rfl rfl rfl rfl
  -- step pc 54..63
  let locs3b := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs2b 4 (.i32 maxH)) 5 (.i32 vertical)) 6 (.i32 0)
  have hmid3 : ∀ f',
      Jvm.runJvmResFast cstUnitHooks (f' + 30) ConstraintsKt_offset_prog 54
        (ConstraintsKt_offset_prog.drop 54)
        ⟨54, [.i32 (cstUnitCoerceAtLeast0 (minH + vertical)),
          .i32 (cstUnitAddMaxWithMinimum maxW horizontal),
          .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))], locs2b, {}, ()⟩ =
      Jvm.runJvmResFast cstUnitHooks (f' + 21) ConstraintsKt_offset_prog 63
        (ConstraintsKt_offset_prog.drop 63)
        ⟨63, [.i32 2147483647, .i32 maxH,
          .i32 (cstUnitCoerceAtLeast0 (minH + vertical)),
          .i32 (cstUnitAddMaxWithMinimum maxW horizontal),
          .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))], locs3b, {}, ()⟩ := by
    intro f'
    have h0 : l2 0 = .i64 c := by rw [hl2 0 (by omega)]; rfl
    have h3 : l2 3 = .i32 vertical := by rw [hl2 3 (by omega)]; rfl
    dsimp only [ConstraintsKt_offset_prog, List.drop]
    rw [cstUnit_s_lload (v := c) (by simp [locs2b, Jvm.setLocal, h0]),
      Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
      cstUnit_s_istore,
      cstUnit_s_iload (v := vertical) (by simp [locs2b, Jvm.setLocal, h3]), cstUnit_s_istore,
      cstUnit_s_iconst, cstUnit_s_istore,
      cstUnit_s_iload (v := maxH) rfl, cstUnit_s_iconst]
  -- pc 63: addMaxWithMinimum maxH vertical
  obtain ⟨l4, k4, hk4, _, hs4⟩ := cstUnit_addMax_block_step (f := (126 - k1 - k2 - k3 - 45) + 3) (pc := 63)
    (prog := ConstraintsKt_offset_prog) (rest := ConstraintsKt_offset_prog.drop 80)
    (m := maxH) (d := vertical)
    (srest := [.i32 (cstUnitCoerceAtLeast0 (minH + vertical)),
      .i32 (cstUnitAddMaxWithMinimum maxW horizontal),
      .i32 (cstUnitCoerceAtLeast0 (minW + horizontal))]) (locs := locs3b) (jh := {})
    rfl rfl rfl rfl rfl rfl
  obtain ⟨r', hr'⟩ : ∃ r', ((126 - k1 - k2 - k3 - 45) + 3 + (18 - k4)) = r' + 5 :=
    ⟨((126 - k1 - k2 - k3 - 45) + 3 + (18 - k4)) - 5, by omega⟩
  apply Exists.intro
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks 140 ConstraintsKt_offset_prog 0 ConstraintsKt_offset_prog
    ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hpre, hs1]
  rw [show 126 + (4 - k1) = (126 - k1 - 26) + 30 by omega, hmid1]
  rw [show (126 - k1 - 26) + 21 = ((126 - k1 - 26) + 3) + 18 by omega, hs2]
  rw [show (126 - k1 - 26) + 3 + (18 - k2) = (126 - k1 - k2 - 35) + 30 by omega, hmid2]
  rw [show (126 - k1 - k2 - 35) + 20 = ((126 - k1 - k2 - 35) + 16) + 4 by omega, hs3]
  rw [show (126 - k1 - k2 - 35) + 16 + (4 - k3) = (126 - k1 - k2 - k3 - 45) + 30 by omega, hmid3]
  rw [show (126 - k1 - k2 - k3 - 45) + 21 = ((126 - k1 - k2 - k3 - 45) + 3) + 18 by omega, hs4, hr']
  dsimp only [ConstraintsKt_offset_prog, List.drop]
  rw [cstUnit_s_invokestatic_Constraints hres, cstUnit_s_lreturn]

/-- 44/92: `ConstraintsKt.offset-NN6Ew-U$default` defaults `horizontal` / `vertical` to `0`
according to `mask` and delegates to `offset-NN6Ew-U`. -/
theorem constraintsKt_offset_default_equiv (c : UInt64) (horizontal vertical mask : UInt32)
    (effH effV : UInt32) (packed : UInt64)
    (heH : effH = if (mask &&& 1) == 0 then horizontal else 0)
    (heV : effV = if (mask &&& 2) == 0 then vertical else 0)
    (hres : cstUnitOffset? c effH effV = some packed) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 40 ConstraintsKt_offset_NN6Ew_U_default_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 horizontal), (3, .i32 vertical), (4, .i32 mask)]) =
        some (.i64 packed, endSt) := by
  let st0 := cstUnitInitState [(0, .i64 c), (2, .i32 horizontal), (3, .i32 vertical), (4, .i32 mask)]
  obtain ⟨l1, k1, hk1, hl1o, hl1s, hstep1⟩ := cstUnit_constDefault_step (f := 34) (pc := 0) (maskSlot := 4)
    (slot := 2) (prog := ConstraintsKt_offset_NN6Ew_U_default_prog)
    (rest := ConstraintsKt_offset_NN6Ew_U_default_prog.drop 6)
    (mask := mask) (bit := 1) (dflt := 0) (locs := st0.locals) (jh := {}) rfl rfl rfl
  obtain ⟨l2, k2, hk2, hl2o, hl2s, hstep2⟩ := cstUnit_constDefault_step (f := 34 - k1) (pc := 6) (maskSlot := 4)
    (slot := 3) (prog := ConstraintsKt_offset_NN6Ew_U_default_prog)
    (rest := ConstraintsKt_offset_NN6Ew_U_default_prog.drop 12)
    (mask := mask) (bit := 2) (dflt := 0) (locs := l1) (jh := {}) rfl rfl
    (by rw [hl1o 4 (by omega)]; rfl)
  have hv0 : l2 0 = .i64 c := by rw [hl2o 0 (by omega), hl1o 0 (by omega)]; rfl
  have hv2 : l2 2 = .i32 effH := by
    rw [hl2o 2 (by omega), hl1s, heH]
    cases ((mask &&& 1) == 0) <;> rfl
  have hv3 : l2 3 = .i32 effV := by
    rw [hl2s, hl1o 3 (by omega), heV]
    cases ((mask &&& 2) == 0) <;> rfl
  have hTail : ∀ rem, 5 ≤ rem →
      Jvm.runJvmResFast cstUnitHooks rem ConstraintsKt_offset_NN6Ew_U_default_prog 12
        (ConstraintsKt_offset_NN6Ew_U_default_prog.drop 12) ⟨12, [], l2, {}, ()⟩ =
      some (.i64 packed, ⟨16, [.i64 packed], l2, {}, ()⟩) := by
    intro rem hrem
    obtain ⟨r', rfl⟩ : ∃ r', rem = r' + 5 := ⟨rem - 5, by omega⟩
    dsimp only [ConstraintsKt_offset_NN6Ew_U_default_prog, List.drop]
    rw [cstUnit_s_lload hv0, cstUnit_s_iload hv2, cstUnit_s_iload hv3,
      cstUnit_s_invokestatic_offset hres]
    exact cstUnit_s_lreturn
  refine ⟨⟨16, [.i64 packed], l2, {}, ()⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
  change Jvm.runJvmResFast cstUnitHooks (34 + 6) ConstraintsKt_offset_NN6Ew_U_default_prog 0
    (ConstraintsKt_offset_NN6Ew_U_default_prog.drop 0) ⟨0, [], st0.locals, {}, ()⟩ = _
  rw [hstep1]
  rw [show 34 + (6 - k1) = (34 - k1) + 6 by omega, hstep2]
  exact hTail _ (by omega)

/-- 45/92: `ConstraintsKt.addMaxWithMinimum(II)I` preserves `Infinity` and otherwise returns
`max(0, max + value)`. -/
theorem constraintsKt_addMaxWithMinimum_equiv (maxVal delta : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 35 ConstraintsKt_addMaxWithMinimum_prog
        (cstUnitInitState [(0, .i32 maxVal), (1, .i32 delta)]) =
        some (.i32 (cstUnitAddMaxWithMinimum maxVal delta), endSt) := by
  let st0 := cstUnitInitState [(0, .i32 maxVal), (1, .i32 delta)]
  unfold cstUnitAddMaxWithMinimum cstUnitCoerceAtLeast0 cstUnitInfinity
  cases hinf : (maxVal == 2147483647) with
  | true =>
    simp only [↓reduceIte]
    apply Exists.intro
    apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
    change Jvm.runJvmResFast cstUnitHooks 35 ConstraintsKt_addMaxWithMinimum_prog 0
      ConstraintsKt_addMaxWithMinimum_prog ⟨0, [], st0.locals, {}, ()⟩ = _
    dsimp only [ConstraintsKt_addMaxWithMinimum_prog]
    rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload (v := maxVal) rfl, cstUnit_s_iconst,
      cstUnit_if_icmpne_fall hinf, cstUnit_s_iload (v := maxVal) rfl,
      Jvm.runJvmResFast_goto cstUnitHooks]
    dsimp only [ConstraintsKt_addMaxWithMinimum_prog, List.drop]
    exact cstUnit_s_ireturn
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hge : (0#32).sle (maxVal + delta).toBitVec with
    | true =>
      simp only [↓reduceIte]
      apply Exists.intro
      apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
      change Jvm.runJvmResFast cstUnitHooks 35 ConstraintsKt_addMaxWithMinimum_prog 0
        ConstraintsKt_addMaxWithMinimum_prog ⟨0, [], st0.locals, {}, ()⟩ = _
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog]
      rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload (v := maxVal) rfl, cstUnit_s_iconst,
        cstUnit_if_icmpne_branch hinf]
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog, List.drop]
      rw [cstUnit_s_iload (v := maxVal) rfl, cstUnit_s_iload (v := delta) rfl, cstUnit_s_iadd,
        cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
        cstUnit_s_iload (v := maxVal + delta) rfl, cstUnit_ifge_branch hge]
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog, List.drop]
      rw [cstUnit_s_iload (v := maxVal + delta) rfl]
      exact cstUnit_s_ireturn
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Exists.intro
      apply Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl
      change Jvm.runJvmResFast cstUnitHooks 35 ConstraintsKt_addMaxWithMinimum_prog 0
        ConstraintsKt_addMaxWithMinimum_prog ⟨0, [], st0.locals, {}, ()⟩ = _
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog]
      rw [cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iload (v := maxVal) rfl, cstUnit_s_iconst,
        cstUnit_if_icmpne_branch hinf]
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog, List.drop]
      rw [cstUnit_s_iload (v := maxVal) rfl, cstUnit_s_iload (v := delta) rfl, cstUnit_s_iadd,
        cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore, cstUnit_s_iconst, cstUnit_s_istore,
        cstUnit_s_iload (v := maxVal + delta) rfl, cstUnit_ifge_fall hge,
        cstUnit_s_iload (v := 0) rfl, Jvm.runJvmResFast_goto cstUnitHooks]
      dsimp only [ConstraintsKt_addMaxWithMinimum_prog, List.drop]
      exact cstUnit_s_ireturn

/-- 46/92: `ConstraintsKt.indexToBitOffset(I)I` maps focus indices `{0,1,2,3}` to `{0,2,3,5}`. -/
theorem constraintsKt_indexToBitOffset_equiv (index : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 ConstraintsKt_indexToBitOffset_prog
        (cstUnitInitState [(0, .i32 index)]) =
        some (.i32 (cstUnitIndexToBitOffset index), endSt) := by
  jvm_prove

/-- 47/92: `ConstraintsKt.bitOffsetToIndex(I)I` maps bit offsets `{0,2,3,5}` back to `{0,1,2,3}`. -/
theorem constraintsKt_bitOffsetToIndex_equiv (bitOffset : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 ConstraintsKt_bitOffsetToIndex_prog
        (cstUnitInitState [(0, .i32 bitOffset)]) =
        some (.i32 (cstUnitBitOffsetToIndex bitOffset), endSt) := by
  jvm_prove

/-- 48/92: `ConstraintsKt.minHeightOffsets(I)I` computes `15 + bitOffset`. -/
theorem constraintsKt_minHeightOffsets_equiv (bitOffset : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 ConstraintsKt_minHeightOffsets_prog
        (cstUnitInitState [(0, .i32 bitOffset)]) =
        some (.i32 (cstUnitMinHeightOffsets bitOffset), endSt) := by
  jvm_prove

/-- 49/92: `ConstraintsKt.widthMask(I)I` computes `(1 << (13 + bitOffset)) - 1`. -/
theorem constraintsKt_widthMask_equiv (bitOffset : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 ConstraintsKt_widthMask_prog
        (cstUnitInitState [(0, .i32 bitOffset)]) =
        some (.i32 (cstUnitWidthMask bitOffset), endSt) := by
  jvm_prove

/-- 50/92: `ConstraintsKt.heightMask(I)I` computes `(1 << (18 - bitOffset)) - 1`. -/
theorem constraintsKt_heightMask_equiv (bitOffset : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 ConstraintsKt_heightMask_prog
        (cstUnitInitState [(0, .i32 bitOffset)]) =
        some (.i32 (cstUnitHeightMask bitOffset), endSt) := by
  jvm_prove

/-! ### Semantic Equivalence with `ComposeJvm.Layout.Constraints` -/

private theorem cstUnit_testBit_of_lt {n k : Nat} (h : n < 2 ^ k) :
    Nat.testBit n k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]; rfl

private theorem cstUnit_i2l_nonneg (x : UInt32) (hx : x.toNat < 2 ^ 31) :
    cstUnitI2L x = x.toUInt64 := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (BitVec.signExtend 64 x.toBitVec).getLsbD i = (BitVec.setWidth 64 x.toBitVec).getLsbD i
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < 32
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    rw [BitVec.getLsbD_of_ge x.toBitVec i (by omega), BitVec.msb_eq_getLsbD_last,
      BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    exact cstUnit_testBit_of_lt hx

private theorem cstUnit_encodeMaxBound_inf :
    cstUnitEncodeMaxBound cstUnitInfinity = 0 := by decide

private theorem cstUnit_encodeMaxBound_finite (m : UInt32) (hm : m.toNat < 2147483647) :
    cstUnitEncodeMaxBound m = m + 1 := by
  unfold cstUnitEncodeMaxBound
  dsimp only
  have h1 : (m + 1).toNat = m.toNat + 1 := by
    change (m.toNat + 1) % 2 ^ 32 = m.toNat + 1; omega
  have hlt : (m + 1).toNat < 2 ^ 31 := by omega
  have hshift : UInt32.ofBitVec ((m + 1).toBitVec.sshiftRight 31) = 0 := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_sshiftRight]
    have hnot32 : ¬(32 ≤ i) := by omega
    change _ = (0#32).getLsbD i
    rw [BitVec.getLsbD_zero]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [show 31 + 0 < 32 by omega, ↓reduceIte, show 31 + 0 = 31 by omega,
        hnot32, decide_false, Bool.not_false, Bool.true_and]
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact cstUnit_testBit_of_lt hlt
    · have hge : ¬(31 + i < 32) := by omega
      simp only [hge, ↓reduceIte, BitVec.msb_eq_getLsbD_last,
        hnot32, decide_false, Bool.not_false, Bool.true_and]
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      exact cstUnit_testBit_of_lt hlt
  rw [hshift]
  have hxor : ((0 : UInt32) ^^^ 4294967295) = 4294967295 := rfl
  rw [hxor]
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmask : (4294967295#32).getLsbD i = true := by
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (2 ^ 32 - 1) i = true
    rw [Nat.testBit_two_pow_sub_one]; simp [hi]
  change ((m + 1).toBitVec &&& 4294967295#32).getLsbD i = _
  simp only [BitVec.getLsbD_and, hmask, Bool.and_true]

private theorem cstUnit_u32_toInt_eq_ofNat (x : UInt32) (hx : x.toNat < 2 ^ 31) :
    x.toBitVec.toInt = Int.ofNat x.toNat := by
  have htn : x.toBitVec.toNat = x.toNat := rfl
  change x.toBitVec.toInt = (x.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond, htn]
  split <;> omega

private theorem cstUnit_u32_toNat_lt_of_slt (a b : UInt32)
    (ha : a.toNat < 2 ^ 31) (hb : b.toNat < 2 ^ 31) :
    a.toBitVec.slt b.toBitVec = decide (a.toNat < b.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, cstUnit_u32_toInt_eq_ofNat a ha,
    cstUnit_u32_toInt_eq_ofNat b hb, decide_eq_true_eq]
  exact Int.ofNat_lt

private theorem cstUnit_pack_bit_extract (fIdx minW maxWVal minH maxHVal : UInt32)
    (wb hb : Nat) (hwb : wb + hb = 31) (hwbLt : wb < 31)
    (hf : fIdx.toNat < 4)
    (hminW : minW.toNat < 2 ^ wb) (hmaxW : maxWVal.toNat < 2 ^ wb)
    (hminH : minH.toNat < 2 ^ hb) (hmaxH : maxHVal.toNat < 2 ^ hb) :
    let packed : UInt64 :=
      fIdx.toUInt64 |||
      (minW.toUInt64 <<< 2) |||
      (maxWVal.toUInt64 <<< 33) |||
      (minH.toUInt64 <<< (2 + wb).toUInt64) |||
      (maxHVal.toUInt64 <<< (33 + wb).toUInt64)
    (packed &&& 3).toUInt32 = fIdx ∧
    ((packed >>> 2).toUInt32 &&& (((1 : UInt32) <<< wb.toUInt32) - 1)) = minW ∧
    ((packed >>> 33).toUInt32 &&& (((1 : UInt32) <<< wb.toUInt32) - 1)) = maxWVal ∧
    ((packed >>> (2 + wb).toUInt64).toUInt32 &&& (((1 : UInt32) <<< hb.toUInt32) - 1)) = minH ∧
    ((packed >>> (33 + wb).toUInt64).toUInt32 &&& (((1 : UInt32) <<< hb.toUInt32) - 1)) = maxHVal := by
  intro packed
  have hbit0 : ∀ (x : UInt32) (n i : Nat), x.toNat < 2 ^ n → n ≤ i →
      (x.toBitVec.setWidth 64).getLsbD i = false := by
    intro x n i hxn hni
    by_cases hi : i < 64
    · rw [BitVec.getLsbD_setWidth]
      by_cases hi32 : i < 32
      · rw [BitVec.getLsbD_eq_getElem hi32, BitVec.getElem_eq_testBit_toNat]
        have hlt : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le hxn (Nat.pow_le_pow_right (by omega) hni)
        have htn : x.toBitVec.toNat = x.toNat := rfl
        rw [htn, cstUnit_testBit_of_lt hlt]
        simp only [Bool.and_false]
      · rw [BitVec.getLsbD_of_ge x.toBitVec i (by omega)]; simp only [Bool.and_false]
    · rw [BitVec.getLsbD_of_ge _ i (by omega)]
  have hmaskBit : ∀ (m i : Nat), m ≤ 31 → i < 32 →
      ((((1 : UInt32) <<< m.toUInt32) - 1).toBitVec).getLsbD i = decide (i < m) := by
    intro m i hm hi
    have hpow : (((1 : UInt32) <<< m.toUInt32) - 1).toNat = 2 ^ m - 1 := by
      have hmLt32 : m < 2 ^ 32 := Nat.lt_of_le_of_lt hm (by decide)
      have hm32 : m % 32 = m := Nat.mod_eq_of_lt (by omega)
      have hlt2 : 2 ^ m < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hge1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have h1 : ((1 : UInt32) <<< m.toUInt32).toNat = 2 ^ m := by
        change (1 <<< (m % 2 ^ 32 % 32)) % 2 ^ 32 = 2 ^ m
        rw [Nat.mod_eq_of_lt hmLt32, hm32, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hlt2]
      have hle1 : (1 : UInt32) ≤ ((1 : UInt32) <<< m.toUInt32) := by
        change (1 : Nat) ≤ ((1 : UInt32) <<< m.toUInt32).toNat; omega
      rw [UInt32.toNat_sub_of_le _ _ hle1, h1]; rfl
    rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    change Nat.testBit (((1 : UInt32) <<< m.toUInt32) - 1).toNat i = decide (i < m)
    rw [hpow, Nat.testBit_two_pow_sub_one]
  have hshlMod : ∀ (k : Nat), k < 64 → (k.toUInt64.toNat % 64) = k := by
    intro k hk
    have hk64 : k < 2 ^ 64 := Nat.lt_of_lt_of_le hk (by decide)
    change (k % 2 ^ 64) % 64 = k
    rw [Nat.mod_eq_of_lt hk64, Nat.mod_eq_of_lt hk]
  have hshl2w : (2 + wb).toUInt64.toNat % 64 = 2 + wb := hshlMod (2 + wb) (by omega)
  have hshl33w : (33 + wb).toUInt64.toNat % 64 = 33 + wb := hshlMod (33 + wb) (by omega)
  have hpackedBit : ∀ i, i < 64 →
      packed.toBitVec.getLsbD i =
        ((fIdx.toBitVec.setWidth 64).getLsbD i ||
         ((minW.toBitVec.setWidth 64 <<< 2).getLsbD i ||
         ((maxWVal.toBitVec.setWidth 64 <<< 33).getLsbD i ||
         ((minH.toBitVec.setWidth 64 <<< (2 + wb)).getLsbD i ||
          (maxHVal.toBitVec.setWidth 64 <<< (33 + wb)).getLsbD i)))) := by
    intro i _
    change (((((fIdx.toBitVec.setWidth 64 ||| (minW.toBitVec.setWidth 64 <<< 2)) |||
      (maxWVal.toBitVec.setWidth 64 <<< 33)) |||
      (minH.toBitVec.setWidth 64 <<< ((2 + wb).toUInt64.toNat % 64))) |||
      (maxHVal.toBitVec.setWidth 64 <<< ((33 + wb).toUInt64.toNat % 64)))).getLsbD i = _
    rw [hshl2w, hshl33w]
    simp only [BitVec.getLsbD_or, Bool.or_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- focusIndex
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change ((packed.toBitVec &&& 3#64).setWidth 32).getLsbD i = fIdx.toBitVec.getLsbD i
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hpackedBit i (by omega)]
    by_cases hi2 : i < 2
    · have h3 : (3#64).getLsbD i = true := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        change Nat.testBit (2 ^ 2 - 1) i = true; rw [Nat.testBit_two_pow_sub_one]; simp [hi2]
      simp only [hi, h3, BitVec.getLsbD_shiftLeft, show i < 2 by omega, show i < 33 by omega,
        show i < 2 + wb by omega, show i < 33 + wb by omega, BitVec.getLsbD_setWidth,
        show i < 64 by omega, decide_true, Bool.not_true, Bool.false_and, Bool.or_false,
        Bool.true_and, Bool.and_true]
    · have h3 : (3#64).getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
        change Nat.testBit (2 ^ 2 - 1) i = false; rw [Nat.testBit_two_pow_sub_one]; simp [hi2]
      have h0 : fIdx.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        have hf2 : fIdx.toNat < 2 ^ 2 := hf
        exact cstUnit_testBit_of_lt (Nat.lt_of_lt_of_le hf2 (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [h3, h0, Bool.and_false]
  · -- minW
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (((packed.toBitVec >>> 2).setWidth 32) &&&
      (((1 : UInt32) <<< wb.toUInt32) - 1).toBitVec).getLsbD i = minW.toBitVec.getLsbD i
    rw [BitVec.getLsbD_and, hmaskBit wb i (by omega) hi]
    by_cases hiw : i < wb
    · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hpackedBit (2 + i) (by omega)]
      have h0f : (fIdx.toBitVec.setWidth 64).getLsbD (2 + i) = false := hbit0 fIdx 2 (2 + i) hf (by omega)
      simp only [hi, hiw, h0f, BitVec.getLsbD_shiftLeft, show 2 + i < 64 by omega,
        show ¬(2 + i < 2) by omega, show 2 + i < 33 by omega, show 2 + i < 2 + wb by omega,
        show 2 + i < 33 + wb by omega, show 2 + i - 2 = i by omega, BitVec.getLsbD_setWidth,
        show i < 64 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_true]
    · have h0 : minW.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact cstUnit_testBit_of_lt (Nat.lt_of_lt_of_le hminW (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [hiw, h0, decide_false, Bool.and_false]
  · -- maxWVal
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (((packed.toBitVec >>> 33).setWidth 32) &&&
      (((1 : UInt32) <<< wb.toUInt32) - 1).toBitVec).getLsbD i = maxWVal.toBitVec.getLsbD i
    rw [BitVec.getLsbD_and, hmaskBit wb i (by omega) hi]
    by_cases hiw : i < wb
    · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hpackedBit (33 + i) (by omega)]
      have h0f : (fIdx.toBitVec.setWidth 64).getLsbD (33 + i) = false := hbit0 fIdx 2 (33 + i) hf (by omega)
      have h0mw : (minW.toBitVec.setWidth 64).getLsbD (33 + i - 2) = false :=
        hbit0 minW wb (33 + i - 2) hminW (by omega)
      have h0mh : (minH.toBitVec.setWidth 64).getLsbD (33 + i - (2 + wb)) = false :=
        hbit0 minH hb (33 + i - (2 + wb)) hminH (by omega)
      simp only [hi, hiw, BitVec.getLsbD_shiftLeft, show 33 + i < 64 by omega,
        show ¬(33 + i < 2) by omega, show ¬(33 + i < 33) by omega, show ¬(33 + i < 2 + wb) by omega,
        show 33 + i < 33 + wb by omega, show 33 + i - 33 = i by omega, h0f, h0mw, h0mh,
        BitVec.getLsbD_setWidth, show i < 64 by omega, decide_true, decide_false,
        Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_or,
        Bool.or_false, Bool.and_true]
    · have h0 : maxWVal.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact cstUnit_testBit_of_lt (Nat.lt_of_lt_of_le hmaxW (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [hiw, h0, decide_false, Bool.and_false]
  · -- minH
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (((packed.toBitVec >>> ((2 + wb).toUInt64.toNat % 64)).setWidth 32) &&&
      (((1 : UInt32) <<< hb.toUInt32) - 1).toBitVec).getLsbD i = minH.toBitVec.getLsbD i
    rw [hshl2w, BitVec.getLsbD_and, hmaskBit hb i (by omega) hi]
    by_cases hih : i < hb
    · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hpackedBit (2 + wb + i) (by omega)]
      have h0f : (fIdx.toBitVec.setWidth 64).getLsbD (2 + wb + i) = false :=
        hbit0 fIdx 2 (2 + wb + i) hf (by omega)
      have h0mw : (minW.toBitVec.setWidth 64).getLsbD (2 + wb + i - 2) = false :=
        hbit0 minW wb (2 + wb + i - 2) hminW (by omega)
      simp only [hi, hih, BitVec.getLsbD_shiftLeft, show 2 + wb + i < 64 by omega,
        show ¬(2 + wb + i < 2) by omega, show 2 + wb + i < 33 by omega,
        show ¬(2 + wb + i < 2 + wb) by omega, show 2 + wb + i < 33 + wb by omega,
        show 2 + wb + i - (2 + wb) = i by omega, h0f, h0mw, BitVec.getLsbD_setWidth,
        show i < 64 by omega, decide_true, decide_false, Bool.not_true, Bool.not_false,
        Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false, Bool.and_true]
    · have h0 : minH.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact cstUnit_testBit_of_lt (Nat.lt_of_lt_of_le hminH (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [hih, h0, decide_false, Bool.and_false]
  · -- maxHVal
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro i hi
    change (((packed.toBitVec >>> ((33 + wb).toUInt64.toNat % 64)).setWidth 32) &&&
      (((1 : UInt32) <<< hb.toUInt32) - 1).toBitVec).getLsbD i = maxHVal.toBitVec.getLsbD i
    rw [hshl33w, BitVec.getLsbD_and, hmaskBit hb i (by omega) hi]
    by_cases hih : i < hb
    · rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hpackedBit (33 + wb + i) (by omega)]
      have h0f : (fIdx.toBitVec.setWidth 64).getLsbD (33 + wb + i) = false :=
        hbit0 fIdx 2 (33 + wb + i) hf (by omega)
      have h0mw : (minW.toBitVec.setWidth 64).getLsbD (33 + wb + i - 2) = false :=
        hbit0 minW wb (33 + wb + i - 2) hminW (by omega)
      have h0xw : (maxWVal.toBitVec.setWidth 64).getLsbD (33 + wb + i - 33) = false :=
        hbit0 maxWVal wb (33 + wb + i - 33) hmaxW (by omega)
      have h0mh : (minH.toBitVec.setWidth 64).getLsbD (33 + wb + i - (2 + wb)) = false :=
        hbit0 minH hb (33 + wb + i - (2 + wb)) hminH (by omega)
      simp only [hi, hih, BitVec.getLsbD_shiftLeft, show 33 + wb + i < 64 by omega,
        show ¬(33 + wb + i < 2) by omega, show ¬(33 + wb + i < 33) by omega,
        show ¬(33 + wb + i < 2 + wb) by omega, show ¬(33 + wb + i < 33 + wb) by omega,
        show 33 + wb + i - (33 + wb) = i by omega, h0f, h0mw, h0xw, h0mh,
        BitVec.getLsbD_setWidth, show i < 64 by omega, decide_true, decide_false,
        Bool.not_false, Bool.true_and, Bool.false_or, Bool.and_true]
    · have h0 : maxHVal.toBitVec.getLsbD i = false := by
        rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
        exact cstUnit_testBit_of_lt (Nat.lt_of_lt_of_le hmaxH (Nat.pow_le_pow_right (by omega) (by omega)))
      simp only [hih, h0, decide_false, Bool.and_false]

/-- Exact round-trip theorem for Jetpack Compose's 64-bit `Constraints` bit-packing:
for any valid non-negative bounds `(minW, maxW, minH, maxH)` within the 31-bit budget,
unpacking `cstUnitCreateConstraintsRaw minW maxW minH maxH` recovers all four bounds verbatim! -/
theorem cstUnit_createConstraints_roundtrip (minW maxW minH maxH : UInt32)
    (hValid : cstUnitValidBounds minW maxW minH maxH = true)
    (hFits : cstUnitConstraintsFitsBudget minW maxW minH maxH = true) :
    let packed := cstUnitCreateConstraintsRaw minW maxW minH maxH
    cstUnitGetMinWidth packed = minW ∧
    cstUnitGetMaxWidth packed = maxW ∧
    cstUnitGetMinHeight packed = minH ∧
    cstUnitGetMaxHeight packed = maxH := by
  intro packed
  unfold cstUnitValidBounds at hValid
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hValid
  rcases hValid with ⟨⟨⟨hWle, hHle⟩, hMinW0⟩, hMinH0⟩
  have hMinWNonneg : minW.toNat < 2 ^ 31 := by
    have hlt32 : minW.toNat < 2 ^ 32 := minW.toBitVec.isLt
    have hnot : ¬(minW.toBitVec.toInt < (0#32).toInt) := by
      intro hlt; exact Bool.false_ne_true (hMinW0.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
    rw [BitVec.toInt_eq_toNat_cond] at hnot
    change ¬((if 2 * minW.toNat < 2 ^ 32 then (minW.toNat : Int) else (minW.toNat : Int) - 2 ^ 32) < 0) at hnot
    split at hnot <;> omega
  have hMinHNonneg : minH.toNat < 2 ^ 31 := by
    have hlt32 : minH.toNat < 2 ^ 32 := minH.toBitVec.isLt
    have hnot : ¬(minH.toBitVec.toInt < (0#32).toInt) := by
      intro hlt; exact Bool.false_ne_true (hMinH0.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
    rw [BitVec.toInt_eq_toNat_cond] at hnot
    change ¬((if 2 * minH.toNat < 2 ^ 32 then (minH.toNat : Int) else (minH.toNat : Int) - 2 ^ 32) < 0) at hnot
    split at hnot <;> omega
  have hMaxWNonneg : maxW.toNat < 2 ^ 31 := by
    have hlt32 : maxW.toNat < 2 ^ 32 := maxW.toBitVec.isLt
    have hnot : ¬(maxW.toBitVec.toInt < minW.toBitVec.toInt) := by
      intro hlt; exact Bool.false_ne_true (hWle.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
    rw [cstUnit_u32_toInt_eq_ofNat minW hMinWNonneg, BitVec.toInt_eq_toNat_cond] at hnot
    change ¬((if 2 * maxW.toNat < 2 ^ 32 then (maxW.toNat : Int) else (maxW.toNat : Int) - 2 ^ 32) < (minW.toNat : Int)) at hnot
    split at hnot <;> omega
  have hMaxHNonneg : maxH.toNat < 2 ^ 31 := by
    have hlt32 : maxH.toNat < 2 ^ 32 := maxH.toBitVec.isLt
    have hnot : ¬(maxH.toBitVec.toInt < minH.toBitVec.toInt) := by
      intro hlt; exact Bool.false_ne_true (hHle.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
    rw [cstUnit_u32_toInt_eq_ofNat minH hMinHNonneg, BitVec.toInt_eq_toNat_cond] at hnot
    change ¬((if 2 * maxH.toNat < 2 ^ 32 then (maxH.toNat : Int) else (maxH.toNat : Int) - 2 ^ 32) < (minH.toNat : Int)) at hnot
    split at hnot <;> omega
  have hMinLeMaxW : minW.toNat ≤ maxW.toNat := by
    rw [cstUnit_u32_toNat_lt_of_slt maxW minW hMaxWNonneg hMinWNonneg] at hWle
    simp at hWle; omega
  have hMinLeMaxH : minH.toNat ≤ maxH.toNat := by
    rw [cstUnit_u32_toNat_lt_of_slt maxH minH hMaxHNonneg hMinHNonneg] at hHle
    simp at hHle; omega
  let widthVal := if maxW == cstUnitInfinity then minW else maxW
  let heightVal := if maxH == cstUnitInfinity then minH else maxH
  have hwValNonneg : widthVal.toNat < 2 ^ 31 := by
    by_cases h : (maxW == cstUnitInfinity) <;> simp [widthVal, h, hMinWNonneg, hMaxWNonneg]
  have hhValNonneg : heightVal.toNat < 2 ^ 31 := by
    by_cases h : (maxH == cstUnitInfinity) <;> simp [heightVal, h, hMinHNonneg, hMaxHNonneg]
  have hBitsVal : ∀ (x : UInt32), x.toNat < 2 ^ 31 →
      (cstUnitBitsNeedForSize x = 13 ∧ x.toNat < 8191) ∨
      (cstUnitBitsNeedForSize x = 15 ∧ x.toNat < 32767) ∨
      (cstUnitBitsNeedForSize x = 16 ∧ x.toNat < 65535) ∨
      (cstUnitBitsNeedForSize x = 18 ∧ x.toNat < 262143) ∨
      cstUnitBitsNeedForSize x = 255 := by
    intro x hx
    unfold cstUnitBitsNeedForSize
    rw [cstUnit_u32_toNat_lt_of_slt x 8191 hx (by decide),
      cstUnit_u32_toNat_lt_of_slt x 32767 hx (by decide),
      cstUnit_u32_toNat_lt_of_slt x 65535 hx (by decide),
      cstUnit_u32_toNat_lt_of_slt x 262143 hx (by decide)]
    by_cases c1 : x.toNat < 8191
    · left; simp [c1]
    · by_cases c2 : x.toNat < 32767
      · right; left; simp [c1, c2]
      · by_cases c3 : x.toNat < 65535
        · right; right; left; simp [c1, c2, c3]
        · by_cases c4 : x.toNat < 262143
          · right; right; right; left; simp [c1, c2, c3, c4]
          · right; right; right; right; simp [c1, c2, c3, c4]
  have hEncDecode : ∀ (m : UInt32) (b : Nat), m.toNat < 2 ^ 31 →
      ((m == cstUnitInfinity) = false → m.toNat < 2 ^ b - 1) →
      (cstUnitEncodeMaxBound m).toNat < 2 ^ b ∧
      (if cstUnitEncodeMaxBound m == 0 then cstUnitInfinity else cstUnitEncodeMaxBound m - 1) = m := by
    intro m b hm hfin
    cases hinf : (m == cstUnitInfinity) with
    | true =>
      have hmeq : m = cstUnitInfinity := eq_of_beq hinf
      subst hmeq
      rw [cstUnit_encodeMaxBound_inf]
      refine ⟨Nat.one_le_pow b 2 (by omega), by decide⟩
    | false =>
      have hmlt : m.toNat < 2147483647 := by
        have hne : m ≠ cstUnitInfinity := fun heq => by simp [heq] at hinf
        have hneNat : m.toNat ≠ 2147483647 := fun heq =>
          hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
        omega
      have hmb : m.toNat < 2 ^ b - 1 := hfin hinf
      rw [cstUnit_encodeMaxBound_finite m hmlt]
      have h1 : (m + 1).toNat = m.toNat + 1 := by
        rw [UInt32.toNat_add]; change (m.toNat + 1) % 2 ^ 32 = m.toNat + 1; omega
      have hne0 : (m + 1 == 0) = false := by
        cases hc : (m + 1 == 0) with
        | false => rfl
        | true =>
          have hz := eq_of_beq hc
          have : (m + 1).toNat = 0 := by rw [hz]; rfl
          omega
      refine ⟨by omega, ?_⟩
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have hsub : ((m + 1) - 1).toBitVec = (m + 1).toBitVec - 1#32 := rfl
      rw [hsub, BitVec.toNat_sub]
      have htn1 : (m + 1).toBitVec.toNat = (m + 1).toNat := rfl
      have htn2 : m.toBitVec.toNat = m.toNat := rfl
      simp only [htn1, htn2, h1, BitVec.toNat_ofNat]
      omega
  have hCase : ∀ (wb hb : Nat) (fIdx : UInt32),
      cstUnitBitsNeedForSize widthVal = wb.toUInt32 →
      wb + hb = 31 →
      wb < 31 →
      widthVal.toNat < 2 ^ wb - 1 →
      heightVal.toNat < 2 ^ hb - 1 →
      cstUnitBitOffsetToIndex (wb.toUInt32 - 13) = fIdx →
      cstUnitIndexToBitOffset fIdx = wb.toUInt32 - 13 →
      fIdx.toNat < 4 →
      (15 + (wb.toUInt32 - 13)) = (2 + wb).toUInt32 →
      ((15 + (wb.toUInt32 - 13)) + 31) = (33 + wb).toUInt32 →
      ((13 + (wb.toUInt32 - 13)) &&& 31) = wb.toUInt32 →
      ((18 - (wb.toUInt32 - 13)) &&& 31) = hb.toUInt32 →
      ((2 + wb).toUInt32 &&& 63).toUInt64 = (2 + wb).toUInt64 →
      ((33 + wb).toUInt32 &&& 63).toUInt64 = (33 + wb).toUInt64 →
      cstUnitGetMinWidth packed = minW ∧
      cstUnitGetMaxWidth packed = maxW ∧
      cstUnitGetMinHeight packed = minH ∧
      cstUnitGetMaxHeight packed = maxH := by
    intro wb hb fIdx hwbEq hsum hwbLt hwLt hhLt hfIdx hIdxBack hfLt
      hMinHO hMaxHO hWM hHM hSh1 hSh2
    have hMinWLt : minW.toNat < 2 ^ wb := by
      cases h : (maxW == cstUnitInfinity) <;> simp [widthVal, h] at hwLt <;> omega
    have hMinHLt : minH.toNat < 2 ^ hb := by
      cases h : (maxH == cstUnitInfinity) <;> simp [heightVal, h] at hhLt <;> omega
    have ⟨hMaxWLt, hMaxWDec⟩ := hEncDecode maxW wb hMaxWNonneg (fun h => by
      simp [widthVal, h] at hwLt; exact hwLt)
    have ⟨hMaxHLt, hMaxHDec⟩ := hEncDecode maxH hb hMaxHNonneg (fun h => by
      simp [heightVal, h] at hhLt; exact hhLt)
    have hMaxWValNonneg : (cstUnitEncodeMaxBound maxW).toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le hMaxWLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hMaxHValNonneg : (cstUnitEncodeMaxBound maxH).toNat < 2 ^ 31 :=
      Nat.lt_of_lt_of_le hMaxHLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hPackedEq : packed =
        fIdx.toUInt64 |||
        (minW.toUInt64 <<< 2) |||
        ((cstUnitEncodeMaxBound maxW).toUInt64 <<< 33) |||
        (minH.toUInt64 <<< (2 + wb).toUInt64) |||
        ((cstUnitEncodeMaxBound maxH).toUInt64 <<< (33 + wb).toUInt64) := by
      have hwbEq' : cstUnitBitsNeedForSize (if maxW == cstUnitInfinity then minW else maxW) = wb.toUInt32 :=
        hwbEq
      dsimp only [packed, cstUnitCreateConstraintsRaw, cstUnitMinHeightOffsets]
      rw [hwbEq', hfIdx, hMaxHO, hMinHO, hSh1, hSh2,
        cstUnit_i2l_nonneg fIdx (by omega),
        cstUnit_i2l_nonneg minW hMinWNonneg,
        cstUnit_i2l_nonneg (cstUnitEncodeMaxBound maxW) hMaxWValNonneg,
        cstUnit_i2l_nonneg minH hMinHNonneg,
        cstUnit_i2l_nonneg (cstUnitEncodeMaxBound maxH) hMaxHValNonneg]
      rfl
    have ⟨eF, eMinW, eMaxW, eMinH, eMaxH⟩ :=
      cstUnit_pack_bit_extract fIdx minW (cstUnitEncodeMaxBound maxW) minH
        (cstUnitEncodeMaxBound maxH) wb hb hsum hwbLt hfLt hMinWLt hMaxWLt hMinHLt hMaxHLt
    rw [← hPackedEq] at eF eMinW eMaxW eMinH eMaxH
    have hfi : cstUnitFocusIndex packed = fIdx := eF
    have hbo : cstUnitBitOffsetOf packed = wb.toUInt32 - 13 := by
      unfold cstUnitBitOffsetOf; rw [hfi, hIdxBack]
    have hwm : cstUnitWidthMaskOf packed = ((1 : UInt32) <<< wb.toUInt32) - 1 := by
      unfold cstUnitWidthMaskOf cstUnitWidthMask; rw [hbo, hWM]
    have hhm : cstUnitHeightMaskOf packed = ((1 : UInt32) <<< hb.toUInt32) - 1 := by
      unfold cstUnitHeightMaskOf cstUnitHeightMask; rw [hbo, hHM]
    have hmho : (cstUnitMinHeightOffsetOf packed &&& 63).toUInt64 = (2 + wb).toUInt64 := by
      unfold cstUnitMinHeightOffsetOf cstUnitMinHeightOffsets; rw [hbo, hMinHO, hSh1]
    have hxho : (cstUnitMaxHeightOffsetOf packed &&& 63).toUInt64 = (33 + wb).toUInt64 := by
      unfold cstUnitMaxHeightOffsetOf cstUnitMinHeightOffsetOf cstUnitMinHeightOffsets
      rw [hbo, hMaxHO, hSh2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold cstUnitGetMinWidth; rw [hwm]; exact eMinW
    · unfold cstUnitGetMaxWidth cstUnitGetMaxWidthEnc; rw [hwm, eMaxW]; exact hMaxWDec
    · unfold cstUnitGetMinHeight; rw [hmho, hhm]; exact eMinH
    · unfold cstUnitGetMaxHeight cstUnitGetMaxHeightEnc; rw [hxho, hhm, eMaxH]; exact hMaxHDec
  unfold cstUnitConstraintsFitsBudget at hFits
  change (cstUnitBitsNeedForSize widthVal + cstUnitBitsNeedForSize heightVal).toBitVec.sle
    (31 : UInt32).toBitVec = true at hFits
  rcases hBitsVal widthVal hwValNonneg with
    ⟨hwb, hwLt⟩ | ⟨hwb, hwLt⟩ | ⟨hwb, hwLt⟩ | ⟨hwb, hwLt⟩ | hwb <;>
  rcases hBitsVal heightVal hhValNonneg with
    ⟨hhb, hhLt⟩ | ⟨hhb, hhLt⟩ | ⟨hhb, hhLt⟩ | ⟨hhb, hhLt⟩ | hhb <;>
  rw [hwb, hhb] at hFits
  all_goals
    first
    | (exfalso; revert hFits; decide)
    | exact hCase 13 18 0 hwb rfl (by omega) (by omega) (by omega) rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    | exact hCase 15 16 1 hwb rfl (by omega) (by omega) (by omega) rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    | exact hCase 16 15 2 hwb rfl (by omega) (by omega) (by omega) rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
    | exact hCase 18 13 3 hwb rfl (by omega) (by omega) (by omega) rfl rfl (by decide) rfl rfl rfl rfl rfl rfl

/-- Direct semantic bridge: executing `ConstraintsKt_createConstraints_prog` produces a packed
`Constraints` whose lifted `ComposeJvm.Layout.Constraints` equals the exact mathematical bounds
`{ minWidth, maxWidth, minHeight, maxHeight }`! -/
theorem constraintsKt_createConstraints_layout_equiv (minW maxW minH maxH : UInt32)
    (hValid : cstUnitValidBounds minW maxW minH maxH = true)
    (hFits : cstUnitConstraintsFitsBudget minW maxW minH maxH = true) :
    ∃ packed endSt,
      Jvm.runJvmRes cstUnitHooks 110 ConstraintsKt_createConstraints_prog
        (cstUnitInitState [(0, .i32 minW), (1, .i32 maxW), (2, .i32 minH), (3, .i32 maxH)]) =
        some (.i64 packed, endSt) ∧
      cstUnitToLayoutConstraints packed =
        { minWidth := Int.ofNat minW.toNat
          maxWidth := Int.ofNat maxW.toNat
          minHeight := Int.ofNat minH.toNat
          maxHeight := Int.ofNat maxH.toNat } := by
  obtain ⟨endSt, hrun⟩ := constraintsKt_createConstraints_equiv minW maxW minH maxH hFits
  have ⟨h1, h2, h3, h4⟩ := cstUnit_createConstraints_roundtrip minW maxW minH maxH hValid hFits
  exact ⟨cstUnitCreateConstraintsRaw minW maxW minH maxH, endSt, hrun, by
    simp only [cstUnitToLayoutConstraints, h1, h2, h3, h4]⟩

private theorem cstUnit_minWidth_lt_2_31 (c : UInt64) : (cstUnitGetMinWidth c).toNat < 2 ^ 31 := by
  unfold cstUnitGetMinWidth cstUnitWidthMaskOf cstUnitWidthMask cstUnitBitOffsetOf
  have hle : ∀ (a b : UInt32), (a &&& b).toNat ≤ b.toNat := fun a b => Nat.and_le_right
  rcases cstUnit_focusIndex_cases c with h | h | h | h <;> rw [h]
  all_goals exact Nat.lt_of_le_of_lt (hle _ _) (by decide)

private theorem cstUnit_maxWidth_lt_2_31 (c : UInt64) : (cstUnitGetMaxWidth c).toNat < 2 ^ 31 := by
  unfold cstUnitGetMaxWidth
  dsimp only
  split
  · decide
  · rename_i hne
    have hne0 : (cstUnitGetMaxWidthEnc c).toNat ≠ 0 := by
      intro hz
      apply hne
      exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hbound : (cstUnitGetMaxWidthEnc c).toNat ≤ 262143 := by
      unfold cstUnitGetMaxWidthEnc cstUnitWidthMaskOf cstUnitWidthMask cstUnitBitOffsetOf
      have hle : ∀ (a b : UInt32), (a &&& b).toNat ≤ b.toNat := fun a b => Nat.and_le_right
      rcases cstUnit_focusIndex_cases c with h | h | h | h <;> rw [h]
      all_goals exact Nat.le_trans (hle _ _) (by decide)
    have hsub : (cstUnitGetMaxWidthEnc c - 1).toNat =
        ((2 ^ 32 - 1) + (cstUnitGetMaxWidthEnc c).toNat) % 2 ^ 32 := by
      have hs : (cstUnitGetMaxWidthEnc c - 1).toBitVec = (cstUnitGetMaxWidthEnc c).toBitVec - 1#32 := rfl
      rw [← UInt32.toNat_toBitVec, hs, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
    omega

private theorem cstUnit_minHeight_lt_2_31 (c : UInt64) : (cstUnitGetMinHeight c).toNat < 2 ^ 31 := by
  unfold cstUnitGetMinHeight cstUnitHeightMaskOf cstUnitHeightMask cstUnitBitOffsetOf
  have hle : ∀ (a b : UInt32), (a &&& b).toNat ≤ b.toNat := fun a b => Nat.and_le_right
  rcases cstUnit_focusIndex_cases c with h | h | h | h <;> rw [h]
  all_goals exact Nat.lt_of_le_of_lt (hle _ _) (by decide)

private theorem cstUnit_maxHeight_lt_2_31 (c : UInt64) : (cstUnitGetMaxHeight c).toNat < 2 ^ 31 := by
  unfold cstUnitGetMaxHeight
  dsimp only
  split
  · decide
  · rename_i hne
    have hne0 : (cstUnitGetMaxHeightEnc c).toNat ≠ 0 := by
      intro hz
      apply hne
      exact beq_iff_eq.mpr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
    have hbound : (cstUnitGetMaxHeightEnc c).toNat ≤ 262143 := by
      unfold cstUnitGetMaxHeightEnc cstUnitHeightMaskOf cstUnitHeightMask cstUnitBitOffsetOf
      have hle : ∀ (a b : UInt32), (a &&& b).toNat ≤ b.toNat := fun a b => Nat.and_le_right
      rcases cstUnit_focusIndex_cases c with h | h | h | h <;> rw [h]
      all_goals exact Nat.le_trans (hle _ _) (by decide)
    have hsub : (cstUnitGetMaxHeightEnc c - 1).toNat =
        ((2 ^ 32 - 1) + (cstUnitGetMaxHeightEnc c).toNat) % 2 ^ 32 := by
      have hs : (cstUnitGetMaxHeightEnc c - 1).toBitVec = (cstUnitGetMaxHeightEnc c).toBitVec - 1#32 := rfl
      rw [← UInt32.toNat_toBitVec, hs, BitVec.toNat_sub]
      simp only [BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
    omega

private theorem cstUnit_fastCoerceIn_toInt (v lo hi : UInt32)
    (hlo : lo.toBitVec.toInt ≤ hi.toBitVec.toInt) :
    (cstUnitFastCoerceIn v lo hi).toBitVec.toInt =
      max lo.toBitVec.toInt (min hi.toBitVec.toInt v.toBitVec.toInt) := by
  unfold cstUnitFastCoerceIn
  cases h1 : v.toBitVec.slt lo.toBitVec with
  | true =>
    have h1' : v.toBitVec.toInt < lo.toBitVec.toInt := BitVec.slt_iff_toInt_lt.mp h1
    simp only [↓reduceIte]
    cases h2 : hi.toBitVec.slt lo.toBitVec with
    | true =>
      have h2' : hi.toBitVec.toInt < lo.toBitVec.toInt := BitVec.slt_iff_toInt_lt.mp h2
      omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
  | false =>
    have h1' : ¬(v.toBitVec.toInt < lo.toBitVec.toInt) := fun hlt =>
      Bool.false_ne_true (h1.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h2 : hi.toBitVec.slt v.toBitVec with
    | true =>
      have h2' : hi.toBitVec.toInt < v.toBitVec.toInt := BitVec.slt_iff_toInt_lt.mp h2
      simp only [↓reduceIte]; omega
    | false =>
      have h2' : ¬(hi.toBitVec.toInt < v.toBitVec.toInt) := fun hlt =>
        Bool.false_ne_true (h2.symm.trans (BitVec.slt_iff_toInt_lt.mpr hlt))
      simp only [Bool.false_eq_true, ↓reduceIte]; omega

/-- Direct semantic bridge: executing `ConstraintsKt_constrainWidth_prog` on well-formed `c` computes
the exact `ComposeJvm.Layout.Constraints.constrainWidth` value! -/
theorem constraintsKt_constrainWidth_layout_equiv (c : UInt64) (w : UInt32)
    (hwf : (cstUnitToLayoutConstraints c).WellFormed) :
    ∃ res endSt,
      Jvm.runJvmRes cstUnitHooks 60 ConstraintsKt_constrainWidth_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 w)]) = some (.i32 res, endSt) ∧
      res.toBitVec.toInt = (cstUnitToLayoutConstraints c).constrainWidth w.toBitVec.toInt := by
  obtain ⟨endSt, hrun⟩ := constraintsKt_constrainWidth_equiv c w
  refine ⟨cstUnitConstrainWidth c w, endSt, hrun, ?_⟩
  rcases hwf with ⟨_, hW, _, _⟩
  have hlo : (cstUnitGetMinWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMinWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minWidth_lt_2_31 c)
  have hhi : (cstUnitGetMaxWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxWidth_lt_2_31 c)
  unfold cstUnitToLayoutConstraints at hW ⊢
  unfold cstUnitConstrainWidth ComposeJvm.Layout.Constraints.constrainWidth
  dsimp only at hW ⊢
  rw [cstUnit_fastCoerceIn_toInt w _ _ (by omega), hlo, hhi]

/-- Direct semantic bridge: executing `ConstraintsKt_constrainHeight_prog` on well-formed `c` computes
the exact `ComposeJvm.Layout.Constraints.constrainHeight` value! -/
theorem constraintsKt_constrainHeight_layout_equiv (c : UInt64) (h : UInt32)
    (hwf : (cstUnitToLayoutConstraints c).WellFormed) :
    ∃ res endSt,
      Jvm.runJvmRes cstUnitHooks 60 ConstraintsKt_constrainHeight_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 h)]) = some (.i32 res, endSt) ∧
      res.toBitVec.toInt = (cstUnitToLayoutConstraints c).constrainHeight h.toBitVec.toInt := by
  obtain ⟨endSt, hrun⟩ := constraintsKt_constrainHeight_equiv c h
  refine ⟨cstUnitConstrainHeight c h, endSt, hrun, ?_⟩
  rcases hwf with ⟨_, _, _, hH⟩
  have hlo : (cstUnitGetMinHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMinHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minHeight_lt_2_31 c)
  have hhi : (cstUnitGetMaxHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxHeight_lt_2_31 c)
  unfold cstUnitToLayoutConstraints at hH ⊢
  unfold cstUnitConstrainHeight ComposeJvm.Layout.Constraints.constrainHeight
  dsimp only at hH ⊢
  rw [cstUnit_fastCoerceIn_toInt h _ _ (by omega), hlo, hhi]

/-- Direct semantic bridge: executing `ConstraintsKt_constrain_1_prog` (`constrain(IntSize)`) on
well-formed `c` produces a packed `IntSize` equal to `(cstUnitToLayoutConstraints c).constrain`! -/
theorem constraintsKt_constrain_size_layout_equiv (c size : UInt64)
    (hwf : (cstUnitToLayoutConstraints c).WellFormed) :
    ∃ res endSt,
      Jvm.runJvmRes cstUnitHooks 160 ConstraintsKt_constrain_1_prog
        (cstUnitInitState [(0, .i64 c), (2, .i64 size)]) = some (.i64 res, endSt) ∧
      cstUnitToLayoutSize res =
        (cstUnitToLayoutConstraints c).constrain (cstUnitToLayoutSize size) := by
  obtain ⟨endSt, hrun⟩ := constraintsKt_constrain_size_equiv c size
  refine ⟨cstUnitConstrainSize c size, endSt, hrun, ?_⟩
  rcases hwf with ⟨_, hW, _, hH⟩
  unfold cstUnitToLayoutConstraints at hW hH ⊢
  unfold cstUnitToLayoutSize cstUnitConstrainSize
    ComposeJvm.Layout.Constraints.constrain
    ComposeJvm.Layout.Constraints.constrainWidth
    ComposeJvm.Layout.Constraints.constrainHeight
  rw [cstUnit_unpackHi_pack, cstUnit_unpackLo_pack]
  have hloW : (cstUnitGetMinWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMinWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minWidth_lt_2_31 c)
  have hhiW : (cstUnitGetMaxWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxWidth_lt_2_31 c)
  have hloH : (cstUnitGetMinHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMinHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minHeight_lt_2_31 c)
  have hhiH : (cstUnitGetMaxHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxHeight_lt_2_31 c)
  unfold cstUnitConstrainWidth cstUnitConstrainHeight
  dsimp only at hW hH ⊢
  rw [cstUnit_fastCoerceIn_toInt _ _ _ (by omega), cstUnit_fastCoerceIn_toInt _ _ _ (by omega),
    hloW, hhiW, hloH, hhiH]

/-- Direct semantic bridge: `ConstraintsKt_isSatisfiedBy_prog` returns `1` iff `size`'s width and
height lie within `[minWidth, maxWidth] × [minHeight, maxHeight]` of `cstUnitToLayoutConstraints c`! -/
theorem constraintsKt_isSatisfiedBy_layout_equiv (c size : UInt64) :
    ∃ res endSt,
      Jvm.runJvmRes cstUnitHooks 100 ConstraintsKt_isSatisfiedBy_prog
        (cstUnitInitState [(0, .i64 c), (2, .i64 size)]) = some (.i32 res, endSt) ∧
      (res = 1 ↔
        let lc := cstUnitToLayoutConstraints c
        let ls := cstUnitToLayoutSize size
        lc.minWidth ≤ ls.width ∧ ls.width ≤ lc.maxWidth ∧
        lc.minHeight ≤ ls.height ∧ ls.height ≤ lc.maxHeight) := by
  obtain ⟨endSt, hrun⟩ := constraintsKt_isSatisfiedBy_equiv c size
  refine ⟨if cstUnitIsSatisfiedBy c size then 1 else 0, endSt, hrun, ?_⟩
  have hloW : (cstUnitGetMinWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMinWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minWidth_lt_2_31 c)
  have hhiW : (cstUnitGetMaxWidth c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxWidth c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxWidth_lt_2_31 c)
  have hloH : (cstUnitGetMinHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMinHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_minHeight_lt_2_31 c)
  have hhiH : (cstUnitGetMaxHeight c).toBitVec.toInt = Int.ofNat (cstUnitGetMaxHeight c).toNat :=
    cstUnit_u32_toInt_eq_ofNat _ (cstUnit_maxHeight_lt_2_31 c)
  unfold cstUnitIsSatisfiedBy cstUnitToLayoutConstraints cstUnitToLayoutSize
  dsimp only
  cases h : ((cstUnitGetMinWidth c).toBitVec.sle (cstUnitUnpackHiI32 size).toBitVec &&
      (cstUnitUnpackHiI32 size).toBitVec.sle (cstUnitGetMaxWidth c).toBitVec &&
      (cstUnitGetMinHeight c).toBitVec.sle (cstUnitUnpackLoI32 size).toBitVec &&
      (cstUnitUnpackLoI32 size).toBitVec.sle (cstUnitGetMaxHeight c).toBitVec) with
  | true =>
    simp only [Bool.and_eq_true, BitVec.sle_iff_toInt_le, hloW, hhiW, hloH, hhiH] at h
    rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    simp only [↓reduceIte, true_iff]
    exact ⟨h1, h2, h3, h4⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h01; cases h01
    · intro ⟨h1, h2, h3, h4⟩
      have b1 : (cstUnitGetMinWidth c).toBitVec.sle (cstUnitUnpackHiI32 size).toBitVec = true :=
        BitVec.sle_iff_toInt_le.mpr (by omega)
      have b2 : (cstUnitUnpackHiI32 size).toBitVec.sle (cstUnitGetMaxWidth c).toBitVec = true :=
        BitVec.sle_iff_toInt_le.mpr (by omega)
      have b3 : (cstUnitGetMinHeight c).toBitVec.sle (cstUnitUnpackLoI32 size).toBitVec = true :=
        BitVec.sle_iff_toInt_le.mpr (by omega)
      have b4 : (cstUnitUnpackLoI32 size).toBitVec.sle (cstUnitGetMaxHeight c).toBitVec = true :=
        BitVec.sle_iff_toInt_le.mpr (by omega)
      simp [b1, b2, b3, b4] at h

private theorem cstUnit_add_nonneg_coerce0_toNat (a d : UInt32)
    (ha : a.toNat < 2 ^ 31)
    (hNoOvLo : -(2 ^ 31 : Int) ≤ Int.ofNat a.toNat + d.toBitVec.toInt)
    (hNoOvHi : Int.ofNat a.toNat + d.toBitVec.toInt < 2 ^ 31) :
    Int.ofNat (cstUnitCoerceAtLeast0 (a + d)).toNat = max 0 (Int.ofNat a.toNat + d.toBitVec.toInt) := by
  have had : (a + d).toBitVec.toInt = Int.ofNat a.toNat + d.toBitVec.toInt := by
    have haInt : a.toBitVec.toInt = Int.ofNat a.toNat := cstUnit_u32_toInt_eq_ofNat a ha
    have hsum : (a + d).toBitVec.toInt = (a.toBitVec.toInt + d.toBitVec.toInt).bmod (2 ^ 32) := by
      change (a.toBitVec + d.toBitVec).toInt = _
      exact BitVec.toInt_add a.toBitVec d.toBitVec
    rw [hsum, haInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold cstUnitCoerceAtLeast0
  cases hge : (0#32).sle (a + d).toBitVec with
  | true =>
    have hge' : (0#32).toInt ≤ (a + d).toBitVec.toInt := BitVec.sle_iff_toInt_le.mp hge
    have h0 : (0#32).toInt = 0 := rfl
    rw [h0, had] at hge'
    simp only [↓reduceIte]
    have hlt : (a + d).toNat < 2 ^ 31 := by
      have htn : (a + d).toBitVec.toNat = (a + d).toNat := rfl
      rw [BitVec.toInt_eq_toNat_cond, htn] at had
      split at had <;> omega
    have hEq := cstUnit_u32_toInt_eq_ofNat (a + d) hlt
    omega
  | false =>
    have hlt : ¬((0#32).toInt ≤ (a + d).toBitVec.toInt) := fun hle =>
      Bool.false_ne_true (hge.symm.trans (BitVec.sle_iff_toInt_le.mpr hle))
    have h0 : (0#32).toInt = 0 := rfl
    rw [h0, had] at hlt
    simp only [Bool.false_eq_true, ↓reduceIte]
    change (0 : Int) = _
    omega

/-- Direct semantic bridge: for bounded constraints `c` and non-overflowing `(horizontal, vertical)`
whose offset bounds fit in Compose's 31-bit budget, executing `ConstraintsKt_offset_prog` computes
the exact `ComposeJvm.Layout.Constraints.offset` value! -/
theorem constraintsKt_offset_layout_equiv (c : UInt64) (horizontal vertical : UInt32)
    (hBoundedW : cstUnitGetMaxWidth c ≠ cstUnitInfinity)
    (hBoundedH : cstUnitGetMaxHeight c ≠ cstUnitInfinity)
    (hNoOvMinWLo : -(2 ^ 31 : Int) ≤ Int.ofNat (cstUnitGetMinWidth c).toNat + horizontal.toBitVec.toInt)
    (hNoOvMinWHi : Int.ofNat (cstUnitGetMinWidth c).toNat + horizontal.toBitVec.toInt < 2 ^ 31)
    (hNoOvMaxWLo : -(2 ^ 31 : Int) ≤ Int.ofNat (cstUnitGetMaxWidth c).toNat + horizontal.toBitVec.toInt)
    (hNoOvMaxWHi : Int.ofNat (cstUnitGetMaxWidth c).toNat + horizontal.toBitVec.toInt < 2 ^ 31)
    (hNoOvMinHLo : -(2 ^ 31 : Int) ≤ Int.ofNat (cstUnitGetMinHeight c).toNat + vertical.toBitVec.toInt)
    (hNoOvMinHHi : Int.ofNat (cstUnitGetMinHeight c).toNat + vertical.toBitVec.toInt < 2 ^ 31)
    (hNoOvMaxHLo : -(2 ^ 31 : Int) ≤ Int.ofNat (cstUnitGetMaxHeight c).toNat + vertical.toBitVec.toInt)
    (hNoOvMaxHHi : Int.ofNat (cstUnitGetMaxHeight c).toNat + vertical.toBitVec.toInt < 2 ^ 31)
    (hValid : cstUnitValidBounds
      (cstUnitCoerceAtLeast0 (cstUnitGetMinWidth c + horizontal))
      (cstUnitAddMaxWithMinimum (cstUnitGetMaxWidth c) horizontal)
      (cstUnitCoerceAtLeast0 (cstUnitGetMinHeight c + vertical))
      (cstUnitAddMaxWithMinimum (cstUnitGetMaxHeight c) vertical) = true)
    (hFits : cstUnitConstraintsFitsBudget
      (cstUnitCoerceAtLeast0 (cstUnitGetMinWidth c + horizontal))
      (cstUnitAddMaxWithMinimum (cstUnitGetMaxWidth c) horizontal)
      (cstUnitCoerceAtLeast0 (cstUnitGetMinHeight c + vertical))
      (cstUnitAddMaxWithMinimum (cstUnitGetMaxHeight c) vertical) = true) :
    ∃ res endSt,
      Jvm.runJvmRes cstUnitHooks 140 ConstraintsKt_offset_prog
        (cstUnitInitState [(0, .i64 c), (2, .i32 horizontal), (3, .i32 vertical)]) =
        some (.i64 res, endSt) ∧
      cstUnitToLayoutConstraints res =
        (cstUnitToLayoutConstraints c).offset horizontal.toBitVec.toInt vertical.toBitVec.toInt := by
  let minW' := cstUnitCoerceAtLeast0 (cstUnitGetMinWidth c + horizontal)
  let maxW' := cstUnitAddMaxWithMinimum (cstUnitGetMaxWidth c) horizontal
  let minH' := cstUnitCoerceAtLeast0 (cstUnitGetMinHeight c + vertical)
  let maxH' := cstUnitAddMaxWithMinimum (cstUnitGetMaxHeight c) vertical
  have hoff : cstUnitOffset? c horizontal vertical =
      some (cstUnitCreateConstraintsRaw minW' maxW' minH' maxH') := by
    simp [cstUnitOffset?, cstUnitConstraints?, cstUnitCreateConstraints?, hValid, hFits,
      minW', maxW', minH', maxH']
  obtain ⟨endSt, hrun⟩ := constraintsKt_offset_equiv c horizontal vertical
    (cstUnitCreateConstraintsRaw minW' maxW' minH' maxH') hoff
  have ⟨r1, r2, r3, r4⟩ := cstUnit_createConstraints_roundtrip minW' maxW' minH' maxH' hValid hFits
  have hbw : (cstUnitGetMaxWidth c == cstUnitInfinity) = false := beq_false_of_ne hBoundedW
  have hbh : (cstUnitGetMaxHeight c == cstUnitInfinity) = false := beq_false_of_ne hBoundedH
  have hmaxW' : maxW' = cstUnitCoerceAtLeast0 (cstUnitGetMaxWidth c + horizontal) := by
    simp [maxW', cstUnitAddMaxWithMinimum, hbw]
  have hmaxH' : maxH' = cstUnitCoerceAtLeast0 (cstUnitGetMaxHeight c + vertical) := by
    simp [maxH', cstUnitAddMaxWithMinimum, hbh]
  refine ⟨cstUnitCreateConstraintsRaw minW' maxW' minH' maxH', endSt, hrun, ?_⟩
  unfold cstUnitToLayoutConstraints ComposeJvm.Layout.Constraints.offset
  rw [r1, r2, r3, r4, hmaxW', hmaxH']
  dsimp only [minW', minH']
  rw [cstUnit_add_nonneg_coerce0_toNat _ horizontal (cstUnit_minWidth_lt_2_31 c) hNoOvMinWLo hNoOvMinWHi,
      cstUnit_add_nonneg_coerce0_toNat _ horizontal (cstUnit_maxWidth_lt_2_31 c) hNoOvMaxWLo hNoOvMaxWHi,
      cstUnit_add_nonneg_coerce0_toNat _ vertical (cstUnit_minHeight_lt_2_31 c) hNoOvMinHLo hNoOvMinHHi,
      cstUnit_add_nonneg_coerce0_toNat _ vertical (cstUnit_maxHeight_lt_2_31 c) hNoOvMaxHLo hNoOvMaxHHi]

/-! ## Part 3: `androidx/compose/ui/unit/IntOffsetKt` (8 methods) -/

/-- 51/92: `IntOffsetKt.IntOffset(II)J` packs `(x, y)` into a 64-bit `IntOffset`. -/
theorem intOffsetKt_IntOffset_equiv (x y : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 IntOffsetKt_IntOffset_prog
        (cstUnitInitState [(0, .i32 x), (1, .i32 y)]) =
        some (.i64 (cstUnitPackI32Pair x y), endSt) := by
  rw [← cstUnit_pack_fused x y]
  jvm_prove

/-- 52/92: `IntOffsetKt.lerp-81ZRxRo(JJF)J` linearly interpolates `(x, y)` via `MathHelpersKt.lerp`
and packs the result as `IntOffset`. -/
theorem intOffsetKt_lerp_equiv (start stop : UInt64) (fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 40 IntOffsetKt_lerp_prog
        (cstUnitInitState [(0, .i64 start), (2, .i64 stop), (4, .f32 fraction)]) =
        some (.i64 (cstUnitPackI32Pair
          (cstUnitLerpI32 (cstUnitUnpackHiI32 start) (cstUnitUnpackHiI32 stop) fraction)
          (cstUnitLerpI32 (cstUnitUnpackLoI32 start) (cstUnitUnpackLoI32 stop) fraction)), endSt) := by
  rw [← cstUnit_pack_fused]
  jvm_prove

/-- 53/92: `IntOffsetKt.toOffset--gyyYBs(J)J` converts `(x, y)` to `Float32` and packs as `Offset`. -/
theorem intOffsetKt_toOffset_equiv (off : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 45 IntOffsetKt_toOffset_prog
        (cstUnitInitState [(0, .i64 off)]) =
        some (.i64 (cstUnitPackF32Pair
          (Jvm.i32ToFloat32 (cstUnitUnpackHiI32 off))
          (Jvm.i32ToFloat32 (cstUnitUnpackLoI32 off))), endSt) := by
  unfold cstUnitPackF32Pair
  rw [← cstUnit_pack_raw]
  jvm_prove

/-- 54/92: `IntOffsetKt.plus-Nv-tHpc(JJ)J` adds `IntOffset` to `Offset` component-wise. -/
theorem intOffsetKt_plus_equiv (offset intOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntOffsetKt_plus_prog
        (cstUnitInitState [(0, .i64 offset), (2, .i64 intOff)]) =
        some (.i64 (cstUnitPackF32Pair
          (cstUnitUnpackHiF32 offset + Jvm.i32ToFloat32 (cstUnitUnpackHiI32 intOff))
          (cstUnitUnpackLoF32 offset + Jvm.i32ToFloat32 (cstUnitUnpackLoI32 intOff))), endSt) := by
  unfold cstUnitPackF32Pair cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_raw, ← cstUnit_lshr32_toUInt32 offset, ← cstUnit_and_low32_toUInt32 offset]
  jvm_prove

/-- 55/92: `IntOffsetKt.minus-Nv-tHpc(JJ)J` subtracts `IntOffset` from `Offset` component-wise. -/
theorem intOffsetKt_minus_equiv (offset intOff : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntOffsetKt_minus_prog
        (cstUnitInitState [(0, .i64 offset), (2, .i64 intOff)]) =
        some (.i64 (cstUnitPackF32Pair
          (cstUnitUnpackHiF32 offset - Jvm.i32ToFloat32 (cstUnitUnpackHiI32 intOff))
          (cstUnitUnpackLoF32 offset - Jvm.i32ToFloat32 (cstUnitUnpackLoI32 intOff))), endSt) := by
  unfold cstUnitPackF32Pair cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_raw, ← cstUnit_lshr32_toUInt32 offset, ← cstUnit_and_low32_toUInt32 offset]
  jvm_prove

/-- 56/92: `IntOffsetKt.plus-oDtBgBI(JJ)J` adds `Offset` to `IntOffset` component-wise. -/
theorem intOffsetKt_plus_1_equiv (intOff offset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntOffsetKt_plus_1_prog
        (cstUnitInitState [(0, .i64 intOff), (2, .i64 offset)]) =
        some (.i64 (cstUnitPackF32Pair
          (Jvm.i32ToFloat32 (cstUnitUnpackHiI32 intOff) + cstUnitUnpackHiF32 offset)
          (Jvm.i32ToFloat32 (cstUnitUnpackLoI32 intOff) + cstUnitUnpackLoF32 offset)), endSt) := by
  unfold cstUnitPackF32Pair cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_raw, ← cstUnit_lshr32_toUInt32 offset, ← cstUnit_and_low32_toUInt32 offset]
  jvm_prove

/-- 57/92: `IntOffsetKt.minus-oDtBgBI(JJ)J` subtracts `Offset` from `IntOffset` component-wise. -/
theorem intOffsetKt_minus_1_equiv (intOff offset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntOffsetKt_minus_1_prog
        (cstUnitInitState [(0, .i64 intOff), (2, .i64 offset)]) =
        some (.i64 (cstUnitPackF32Pair
          (Jvm.i32ToFloat32 (cstUnitUnpackHiI32 intOff) - cstUnitUnpackHiF32 offset)
          (Jvm.i32ToFloat32 (cstUnitUnpackLoI32 intOff) - cstUnitUnpackLoF32 offset)), endSt) := by
  unfold cstUnitPackF32Pair cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_raw, ← cstUnit_lshr32_toUInt32 offset, ← cstUnit_and_low32_toUInt32 offset]
  jvm_prove

/-- 58/92: `IntOffsetKt.round-k-4lQ0M(J)J` rounds `Offset`'s `(x, y)` via `Math.round(F)I` and packs
as `IntOffset`. -/
theorem intOffsetKt_round_equiv (offset : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntOffsetKt_round_prog
        (cstUnitInitState [(0, .i64 offset)]) =
        some (.i64 (cstUnitPackI32Pair
          (cstUnitMathRoundF32 (cstUnitUnpackHiF32 offset))
          (cstUnitMathRoundF32 (cstUnitUnpackLoF32 offset))), endSt) := by
  unfold cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_fused, ← cstUnit_lshr32_toUInt32 offset, ← cstUnit_and_low32_toUInt32 offset]
  jvm_prove

/-! ## Part 4: `androidx/compose/ui/unit/IntSizeKt` (8 methods) -/

/-- 59/92: `IntSizeKt.IntSize(II)J` packs `(width, height)` into a 64-bit `IntSize`. -/
theorem intSizeKt_IntSize_equiv (width height : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 IntSizeKt_IntSize_prog
        (cstUnitInitState [(0, .i32 width), (1, .i32 height)]) =
        some (.i64 (cstUnitPackI32Pair width height), endSt) := by
  rw [← cstUnit_pack_fused width height]
  jvm_prove

/-- 60/92: `IntSizeKt.times-O0kMr_c(IJ)J` delegates `factor * size` to `IntSize.times-YEO4UFw`. -/
theorem intSizeKt_times_equiv (factor : UInt32) (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 IntSizeKt_times_prog
        (cstUnitInitState [(0, .i32 factor), (1, .i64 size)]) =
        some (.i64 (cstUnitIntSizeTimes size factor), endSt) := by
  jvm_prove

/-- 61/92: `IntSizeKt.toIntRect-ozmzZPI(J)Landroidx/compose/ui/unit/IntRect;` constructs
`IntRect(0, 0, size.width, size.height)`. -/
theorem intSizeKt_toIntRect_equiv (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 IntSizeKt_toIntRect_prog
        (cstUnitInitState [(0, .i64 size)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "left" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "top" = some (.i32 0) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "right" = some (.i32 (0 + cstUnitUnpackHiI32 size)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "bottom" = some (.i32 (0 + cstUnitUnpackLoI32 size)) := by
  jvm_prove

/-- 62/92: `IntSizeKt.getCenter-ozmzZPI(J)J` packs `(width >> 1, height >> 1)` as `IntOffset`. -/
theorem intSizeKt_getCenter_equiv (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 IntSizeKt_getCenter_prog
        (cstUnitInitState [(0, .i64 size)]) =
        some (.i64 (cstUnitPackI32Pair
          (UInt32.ofBitVec ((cstUnitUnpackHiI32 size).toBitVec.sshiftRight 1))
          (UInt32.ofBitVec ((cstUnitUnpackLoI32 size).toBitVec.sshiftRight 1))), endSt) := by
  rw [← cstUnit_getCenter_eq size]
  jvm_prove

/-- 63/92: `IntSizeKt.getCenter-ozmzZPI$annotations(J)V` is a no-op returning `Unit`. -/
theorem intSizeKt_getCenter_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 IntSizeKt_getCenter_ozmzZPI_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 64/92: `IntSizeKt.toSize-ozmzZPI(J)J` converts `(width, height)` to `Float32` and packs as `Size`. -/
theorem intSizeKt_toSize_equiv (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 70 IntSizeKt_toSize_prog
        (cstUnitInitState [(0, .i64 size)]) =
        some (.i64 (cstUnitPackF32Pair
          (Jvm.i32ToFloat32 (cstUnitUnpackHiI32 size))
          (Jvm.i32ToFloat32 (cstUnitUnpackLoI32 size))), endSt) := by
  unfold cstUnitPackF32Pair
  rw [← cstUnit_pack_raw, ← cstUnit_lshr32_toUInt32 size, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-- 65/92: `IntSizeKt.toIntSize-uvyYCjk(J)J` truncates `Size`'s `(width, height)` via `f2i` and packs
as `IntSize`. -/
theorem intSizeKt_toIntSize_equiv (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 70 IntSizeKt_toIntSize_prog
        (cstUnitInitState [(0, .i64 size)]) =
        some (.i64 (cstUnitPackI32Pair
          (Jvm.float32ToI32 (cstUnitUnpackHiF32 size))
          (Jvm.float32ToI32 (cstUnitUnpackLoF32 size))), endSt) := by
  unfold cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_fused, ← cstUnit_lshr32_toUInt32 size, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-- 66/92: `IntSizeKt.roundToIntSize-uvyYCjk(J)J` rounds `Size`'s `(width, height)` via `Math.round`
and packs as `IntSize`. -/
theorem intSizeKt_roundToIntSize_equiv (size : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 80 IntSizeKt_roundToIntSize_prog
        (cstUnitInitState [(0, .i64 size)]) =
        some (.i64 (cstUnitPackI32Pair
          (cstUnitMathRoundF32 (cstUnitUnpackHiF32 size))
          (cstUnitMathRoundF32 (cstUnitUnpackLoF32 size))), endSt) := by
  unfold cstUnitUnpackHiF32 cstUnitUnpackLoF32
  rw [← cstUnit_pack_fused, ← cstUnit_lshr32_toUInt32 size, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-! ## Part 5: `androidx/compose/ui/unit/IntRectKt` (6 methods) -/

/-- 67/92: `IntRectKt.IntRect-VbeCjmY(JJ)Landroidx/compose/ui/unit/IntRect;` allocates
`IntRect(off.x, off.y, off.x + sz.width, off.y + sz.height)`. -/
theorem intRectKt_IntRect_offsetSize_equiv (offset size : UInt64) :
    let x := cstUnitUnpackHiI32 offset
    let y := cstUnitUnpackLoI32 offset
    let w := cstUnitUnpackHiI32 size
    let h := cstUnitUnpackLoI32 size
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 55 IntRectKt_IntRect_prog
        (cstUnitInitState [(0, .i64 offset), (2, .i64 size)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "left" = some (.i32 x) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "top" = some (.i32 y) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "right" = some (.i32 (x + w)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "bottom" = some (.i32 (y + h)) := by
  intro x y w h
  dsimp only [w, h]
  rw [← cstUnit_lshr32_toUInt32 size, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-- 68/92: `IntRectKt.IntRect-E1MhUcY(JJ)Landroidx/compose/ui/unit/IntRect;` allocates
`IntRect(topLeft.x, topLeft.y, bottomRight.x, bottomRight.y)`. -/
theorem intRectKt_IntRect_corners_equiv (topLeft bottomRight : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 IntRectKt_IntRect_1_prog
        (cstUnitInitState [(0, .i64 topLeft), (2, .i64 bottomRight)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "left" = some (.i32 (cstUnitUnpackHiI32 topLeft)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "top" = some (.i32 (cstUnitUnpackLoI32 topLeft)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "right" = some (.i32 (cstUnitUnpackHiI32 bottomRight)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "bottom" = some (.i32 (cstUnitUnpackLoI32 bottomRight)) := by
  jvm_prove

/-- 69/92: `IntRectKt.IntRect-tnb0r5Q(JI)Landroidx/compose/ui/unit/IntRect;` allocates
`IntRect(center.x - radius, center.y - radius, center.x + radius, center.y + radius)`. -/
theorem intRectKt_IntRect_centerRadius_equiv (center : UInt64) (radius : UInt32) :
    let cx := cstUnitUnpackHiI32 center
    let cy := cstUnitUnpackLoI32 center
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 IntRectKt_IntRect_2_prog
        (cstUnitInitState [(0, .i64 center), (2, .i32 radius)]) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "left" = some (.i32 (cx - radius)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "top" = some (.i32 (cy - radius)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "right" = some (.i32 (cx + radius)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "bottom" = some (.i32 (cy + radius)) := by
  intro cx cy
  jvm_prove

/-- 70/92: `IntRectKt.lerp(IntRect, IntRect, Float)` interpolates all four edges component-wise. -/
theorem intRectKt_lerp_equiv (l1 t1 r1 b1 l2 t2 r2 b2 : UInt32) (fraction : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 40 IntRectKt_lerp_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .f32 fraction)]
          (cstUnitIntRectTwoHeap l1 t1 r1 b1 l2 t2 r2 b2)) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "left" = some (.i32 (cstUnitLerpI32 l1 l2 fraction)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "top" = some (.i32 (cstUnitLerpI32 t1 t2 fraction)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "right" = some (.i32 (cstUnitLerpI32 r1 r2 fraction)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "bottom" = some (.i32 (cstUnitLerpI32 b1 b2 fraction)) := by
  jvm_prove

/-- 71/92: `IntRectKt.toRect(IntRect)` converts all four integer edges to `Float32` `Rect`. -/
theorem intRectKt_toRect_equiv (l t r b : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 30 IntRectKt_toRect_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitIntRectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.f32 (Jvm.i32ToFloat32 l)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.f32 (Jvm.i32ToFloat32 t)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.f32 (Jvm.i32ToFloat32 r)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.f32 (Jvm.i32ToFloat32 b)) := by
  jvm_prove

/-- 72/92: `IntRectKt.roundToIntRect(Rect)` rounds all four `Float32` edges via `Math.round(F)I`
and allocates an `IntRect`. -/
theorem intRectKt_roundToIntRect_equiv (l t r b : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 45 IntRectKt_roundToIntRect_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitRectHeap l t r b)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "left" = some (.i32 (cstUnitMathRoundF32 l)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "top" = some (.i32 (cstUnitMathRoundF32 t)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "right" = some (.i32 (cstUnitMathRoundF32 r)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "bottom" = some (.i32 (cstUnitMathRoundF32 b)) := by
  jvm_prove

/-! ## Part 6: `androidx/compose/ui/geometry/Offset$Companion` (8 methods) -/

/-- 73/92: `Offset$Companion.<init>()V` initializes `Object` and returns `Unit`. -/
theorem offsetCompanion_init_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Offset_Companion_init_prog
        (cstUnitInitState [(0, .heapRef 0)] cstUnitOffsetCompanionHeap) = some (.unit, endSt) := by
  jvm_prove

/-- 74/92: `Offset$Companion.getZero-F1C5BW0()J` returns packed `0L` (`(0.0f, 0.0f)`). -/
theorem offsetCompanion_getZero_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Offset_Companion_getZero_prog
        (cstUnitInitState [(0, .heapRef 0)] cstUnitOffsetCompanionHeap) = some (.i64 0, endSt) := by
  jvm_prove

/-- 75/92: `Offset$Companion.getZero-F1C5BW0$annotations()V` is a no-op returning `Unit`. -/
theorem offsetCompanion_getZero_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Offset_Companion_getZero_F1C5BW0_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 76/92: `Offset$Companion.getInfinite-F1C5BW0()J` returns `0x7F8000007F800000` (`(+Inf, +Inf)`). -/
theorem offsetCompanion_getInfinite_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Offset_Companion_getInfinite_prog
        (cstUnitInitState [(0, .heapRef 0)] cstUnitOffsetCompanionHeap) =
        some (.i64 9187343241974906880, endSt) := by
  jvm_prove

/-- 77/92: `Offset$Companion.getInfinite-F1C5BW0$annotations()V` is a no-op returning `Unit`. -/
theorem offsetCompanion_getInfinite_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Offset_Companion_getInfinite_F1C5BW0_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 78/92: `Offset$Companion.getUnspecified-F1C5BW0()J` returns `0x7FC000007FC00000` (`(NaN, NaN)`). -/
theorem offsetCompanion_getUnspecified_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Offset_Companion_getUnspecified_prog
        (cstUnitInitState [(0, .heapRef 0)] cstUnitOffsetCompanionHeap) =
        some (.i64 9205357640488583168, endSt) := by
  jvm_prove

/-- 79/92: `Offset$Companion.getUnspecified-F1C5BW0$annotations()V` is a no-op returning `Unit`. -/
theorem offsetCompanion_getUnspecified_annotations_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 Offset_Companion_getUnspecified_F1C5BW0_annotations_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

/-- 80/92: `Offset$Companion.<init>(DefaultConstructorMarker)V` delegates to `<init>()V`. -/
theorem offsetCompanion_init_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 Offset_Companion_init_1_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .null)] cstUnitOffsetCompanionHeap) =
        some (.unit, endSt) := by
  jvm_prove

/-! ## Part 7: `androidx/compose/ui/BiasAlignment` (12 methods) -/

/-- 81/92: `BiasAlignment.<init>(FF)V` initializes `Object` and writes `horizontalBias`/`verticalBias`. -/
theorem biasAlignment_init_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 BiasAlignment_init_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .f32 hb), (2, .f32 vb)]
          (cstUnitBiasHeap (Float32.ofBits 0) (Float32.ofBits 0))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "horizontalBias" = some (.f32 hb) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "verticalBias" = some (.f32 vb) := by
  jvm_prove

/-- 82/92: `BiasAlignment.getHorizontalBias()F` reads `horizontalBias`. -/
theorem biasAlignment_getHorizontalBias_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 BiasAlignment_getHorizontalBias_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.f32 hb, endSt) := by
  jvm_prove

/-- 83/92: `BiasAlignment.getVerticalBias()F` reads `verticalBias`. -/
theorem biasAlignment_getVerticalBias_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 BiasAlignment_getVerticalBias_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.f32 vb, endSt) := by
  jvm_prove

/-- 84/92 (`Ltr`): `BiasAlignment.align-KFBX0sM` with `LayoutDirection.Ltr` keeps `horizontalBias`
unnegated, keeps all `Float32` arithmetic symbolic, rounds via `Math.round`, and bit-packs into `IntOffset`. -/
theorem biasAlignment_align_ltr_equiv (hb vb : Float32) (size space : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 140 BiasAlignment_align_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .i64 size), (3, .i64 space),
          (5, .ext .layoutDirLtr)] (cstUnitBiasHeap hb vb)) =
        some (.i64 (cstUnitBiasAlign hb vb size space true), endSt) := by
  unfold cstUnitBiasAlign
  simp only [↓reduceIte]
  rw [← cstUnit_pack_fused, ← cstUnit_lshr32_toUInt32 space, ← cstUnit_lshr32_toUInt32 size,
      ← cstUnit_and_low32_toUInt32 space, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-- 84/92 (`Rtl`): `BiasAlignment.align-KFBX0sM` with `LayoutDirection.Rtl` negates `horizontalBias`
via `(-1.0f) * horizontalBias`, keeps all `Float32` arithmetic symbolic, and bit-packs into `IntOffset`. -/
theorem biasAlignment_align_rtl_equiv (hb vb : Float32) (size space : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 140 BiasAlignment_align_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .i64 size), (3, .i64 space),
          (5, .ext .layoutDirRtl)] (cstUnitBiasHeap hb vb)) =
        some (.i64 (cstUnitBiasAlign hb vb size space false), endSt) := by
  unfold cstUnitBiasAlign
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← cstUnit_pack_fused, ← cstUnit_lshr32_toUInt32 space, ← cstUnit_lshr32_toUInt32 size,
      ← cstUnit_and_low32_toUInt32 space, ← cstUnit_and_low32_toUInt32 size]
  jvm_prove

/-- 84/92 (unified `Ltr`/`Rtl`): `BiasAlignment.align-KFBX0sM` matches `cstUnitBiasAlign` for both
layout directions `ComposeJvm.Layout.LayoutDir.ltr` and `.rtl`. -/
theorem biasAlignment_align_equiv (hb vb : Float32) (size space : UInt64)
    (dir : ComposeJvm.Layout.LayoutDir) :
    let dirVal : CstUnitVal := match dir with
      | .ltr => .ext .layoutDirLtr
      | .rtl => .ext .layoutDirRtl
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 140 BiasAlignment_align_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .i64 size), (3, .i64 space), (5, dirVal)]
          (cstUnitBiasHeap hb vb)) =
        some (.i64 (cstUnitBiasAlign hb vb size space (dir == .ltr)), endSt) := by
  cases dir with
  | ltr => exact biasAlignment_align_ltr_equiv hb vb size space
  | rtl => exact biasAlignment_align_rtl_equiv hb vb size space

/-- 85/92: `BiasAlignment.component1()F` reads `horizontalBias`. -/
theorem biasAlignment_component1_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 BiasAlignment_component1_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.f32 hb, endSt) := by
  jvm_prove

/-- 86/92: `BiasAlignment.component2()F` reads `verticalBias`. -/
theorem biasAlignment_component2_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 10 BiasAlignment_component2_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.f32 vb, endSt) := by
  jvm_prove

/-- 87/92: `BiasAlignment.copy(FF)Landroidx/compose/ui/BiasAlignment;` allocates a new `BiasAlignment`. -/
theorem biasAlignment_copy_equiv (hb vb hb' vb' : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 BiasAlignment_copy_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .f32 hb'), (2, .f32 vb')]
          (cstUnitBiasHeap hb vb)) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "horizontalBias" = some (.f32 hb') ∧
      endSt.jvmHeap.readField? (.heapRef 1) "verticalBias" = some (.f32 vb') := by
  jvm_prove

/-- 88/92: `BiasAlignment.copy$default` fills defaulted biases from `this` according to `mask`
and delegates to `copy`. -/
theorem biasAlignment_copy_default_equiv (hb vb hbArg vbArg : Float32) (mask : UInt32) :
    let effH := if (mask &&& 1) == 0 then hbArg else hb
    let effV := if (mask &&& 2) == 0 then vbArg else vb
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 35 BiasAlignment_copy_default_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .f32 hbArg), (2, .f32 vbArg),
          (3, .i32 mask), (4, .null)] (cstUnitBiasHeap hb vb)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "horizontalBias" = some (.f32 effH) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "verticalBias" = some (.f32 effV) := by
  intro effH effV
  let st0 := cstUnitInitState [(0, .heapRef 0), (1, .f32 hbArg), (2, .f32 vbArg),
    (3, .i32 mask), (4, .null)] (cstUnitBiasHeap hb vb)
  let h0 := cstUnitBiasHeap hb vb
  cases hm1 : ((mask &&& 1) == 0) <;>
  cases hm2 : ((mask &&& 2) == 0) <;>
  (dsimp only [effH, effV]
   simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]
   let l1 := if (mask &&& 1) == 0 then st0.locals else Jvm.setLocal st0.locals 1 (.f32 hb)
   let l2 := if (mask &&& 2) == 0 then l1 else Jvm.setLocal l1 2 (.f32 vb)
   let endHeap : Jvm.JvmHeap CstUnitExt :=
     { objects := #[cstUnitBiasObj hb vb,
         cstUnitBiasObj (if (mask &&& 1) == 0 then hbArg else hb)
           (if (mask &&& 2) == 0 then vbArg else vb)] }
   refine ⟨⟨18, [.heapRef 1], l2, endHeap, ()⟩,
     Jvm.runJvmRes_of_runJvmResFast0 cstUnitHooks _ _ _ _ rfl ?_,
     by dsimp only [endHeap]; simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]; rfl,
     by dsimp only [endHeap]; simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]; rfl⟩
   dsimp only [l2, l1, endHeap]
   simp only [hm1, hm2, ↓reduceIte, Bool.false_eq_true]
   change Jvm.runJvmResFast cstUnitHooks 35 BiasAlignment_copy_default_prog 0
     BiasAlignment_copy_default_prog ⟨0, [], st0.locals, h0, ()⟩ = _
   dsimp only [BiasAlignment_copy_default_prog]
   rw [cstUnit_s_iload (v := mask) rfl, cstUnit_s_iconst, cstUnit_s_iand]
   first
   | (rw [cstUnit_ifeq_branch hm1]; dsimp only [BiasAlignment_copy_default_prog, List.drop])
   | (rw [cstUnit_ifeq_fall hm1]
      rw [Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
        Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl,
        Jvm.runJvmResFast_step_of_stepInstr cstUnitHooks rfl (by simp) rfl rfl]
      change Jvm.runJvmResFast cstUnitHooks 28 BiasAlignment_copy_default_prog 7
        (BiasAlignment_copy_default_prog.drop 7)
        ⟨7, [], Jvm.setLocal st0.locals 1 (.f32 hb), h0, ()⟩ = _
      dsimp only [BiasAlignment_copy_default_prog, List.drop])
   rw [cstUnit_s_iload (v := mask) rfl, cstUnit_s_iconst, cstUnit_s_iand]
   first
   | (rw [cstUnit_ifeq_branch hm2]; rfl)
   | (rw [cstUnit_ifeq_fall hm2]; rfl))

/-- 89/92: `BiasAlignment.toString()Ljava/lang/String;` formats both biases via `makeConcatWithConstants`. -/
theorem biasAlignment_toString_equiv (formatF32 : Float32 → String) (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes (mkCstUnitHooks formatF32) 15 BiasAlignment_toString_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.str (cstUnitBiasToString formatF32 hb vb), endSt) := by
  let st0 := cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)
  let h0 := cstUnitBiasHeap hb vb
  refine ⟨⟨5, [.str (cstUnitBiasToString formatF32 hb vb)], st0.locals, h0, ()⟩,
    Jvm.runJvmRes_of_runJvmResFast0 (mkCstUnitHooks formatF32) _ _ _ _ rfl ?_⟩
  change Jvm.runJvmResFast (mkCstUnitHooks formatF32) 15 BiasAlignment_toString_prog 0
    BiasAlignment_toString_prog ⟨0, [], st0.locals, h0, ()⟩ = _
  dsimp only [BiasAlignment_toString_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkCstUnitHooks formatF32) rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr (mkCstUnitHooks formatF32) rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr (mkCstUnitHooks formatF32) rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr (mkCstUnitHooks formatF32) rfl (by simp) rfl rfl]
  change Jvm.runJvmResFast (mkCstUnitHooks formatF32) 11 BiasAlignment_toString_prog 4
    (BiasAlignment_toString_prog.drop 4) ⟨4, [.f32 vb, .f32 hb], st0.locals, h0, ()⟩ = _
  dsimp only [BiasAlignment_toString_prog, List.drop]
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkCstUnitHooks formatF32) rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := CstUnitExt)
          "BiasAlignment(horizontalBias=\x01, verticalBias=\x01)"
          "(FF)Ljava/lang/String;"
          [.f32 vb, .f32 hb]
          (fun v => match v with | .f32 f => some (formatF32 f) | _ => none) with
        | some (s, stk') => Sum.inl (some (Jvm.JvmState.mk 5 (.str s :: stk') st0.locals h0 ()))
        | none => Sum.inr none) = _
      rw [cstUnit_evalConcat_biasAlignment]) rfl]
  rfl

/-- 90/92: `BiasAlignment.hashCode()I` computes `Float.hashCode(horizontalBias) * 31 + Float.hashCode(verticalBias)`. -/
theorem biasAlignment_hashCode_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 25 BiasAlignment_hashCode_prog
        (cstUnitInitState [(0, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.i32 (cstUnitBiasHashCode hb vb), endSt) := by
  jvm_prove

/-- 91/92 (same reference): `BiasAlignment.equals(this)` returns `1`. -/
theorem biasAlignment_equals_self_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 15 BiasAlignment_equals_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .heapRef 0)] (cstUnitBiasHeap hb vb)) =
        some (.i32 1, endSt) := by
  jvm_prove

/-- 91/92 (null): `BiasAlignment.equals(null)` returns `0`. -/
theorem biasAlignment_equals_null_equiv (hb vb : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 20 BiasAlignment_equals_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .null)] (cstUnitBiasHeap hb vb)) =
        some (.i32 0, endSt) := by
  jvm_prove

/-- 91/92 (two instances): `BiasAlignment.equals(other)` compares `horizontalBias` and
`verticalBias` via `java.lang.Float.compare`. -/
theorem biasAlignment_equals_equiv (hb1 vb1 hb2 vb2 : Float32) :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 40 BiasAlignment_equals_prog
        (cstUnitInitState [(0, .heapRef 0), (1, .heapRef 1)]
          (cstUnitBiasTwoHeap hb1 vb1 hb2 vb2)) =
        some (.i32 (if cstUnitBiasEqualsFields hb1 vb1 hb2 vb2 then 1 else 0), endSt) := by
  unfold cstUnitBiasEqualsFields
  cases hh : (cstUnitFloatCompare hb1 hb2 == 0) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [cstUnitInitState, initJvmState, cstUnitBiasTwoHeap, cstUnitBiasObj]
    jvm_auto_step
    rw [cstUnit_ifeq_fall hh]
    dsimp only [BiasAlignment_equals_prog, List.drop]; jvm_auto_step
  | true =>
    cases hv : (cstUnitFloatCompare vb1 vb2 == 0) with
    | false =>
      simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [cstUnitInitState, initJvmState, cstUnitBiasTwoHeap, cstUnitBiasObj]
      jvm_auto_step
      rw [cstUnit_ifeq_branch hh]
      dsimp only [BiasAlignment_equals_prog, List.drop]; jvm_auto_step
      rw [cstUnit_ifeq_fall hv]
      dsimp only [BiasAlignment_equals_prog, List.drop]; jvm_auto_step
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      jvm_to_fast
      dsimp only [cstUnitInitState, initJvmState, cstUnitBiasTwoHeap, cstUnitBiasObj]
      jvm_auto_step
      rw [cstUnit_ifeq_branch hh]
      dsimp only [BiasAlignment_equals_prog, List.drop]; jvm_auto_step
      rw [cstUnit_ifeq_branch hv]
      dsimp only [BiasAlignment_equals_prog, List.drop]; jvm_auto_step

/-- 92/92: `BiasAlignment.<clinit>()V` is a no-op returning `Unit`. -/
theorem biasAlignment_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cstUnitHooks 5 BiasAlignment_clinit_prog
        (cstUnitInitState []) = some (.unit, endSt) := by
  jvm_prove

end ExternalDeps.KotlinJvmVerification

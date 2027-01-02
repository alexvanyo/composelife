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

namespace UiCells.Model

/-- Model of a closed range `[lo, hi]` over an ordered domain (`ClosedRange<Float>`). -/
structure FloatRangeModel where
  lo : Float32
  hi : Float32
  deriving DecidableEq, Repr

/-- `ClosedRange.isEmpty()` returns `true` iff `lo > hi` (or `!(lo ≤ hi)`). -/
def FloatRangeModel.isEmpty (r : FloatRangeModel) : Bool :=
  !(r.lo <= r.hi)

/-- Clamp `x` into `[r.lo, r.hi]` (`coerceIn` on a non-empty range). -/
def coerceInFloatRange (x : Float32) (r : FloatRangeModel) : Float32 :=
  if x < r.lo then r.lo
  else if r.hi < x then r.hi
  else x

/-- Exact integer affine grid anchor map `anchor ↦ (anchor - origin) * scale` (`GridDraggableAnchors2d.positionOf`). -/
def gridAnchorPos (origin scale anchor : Int) : Int :=
  (anchor - origin) * scale

/-- Exact floor-division pixel-to-cell tile lookup `pos ↦ floor(pos / scale) + origin`
    used by `LineSegmentPath.cellIntersections()` / `InteractableCells` / `LeanDisplay.skslCellPixel`. -/
def cellTileAtPixel (origin scale pos : Int) : Int :=
  pos / scale + origin

/-- Backward-compatible alias for `cellTileAtPixel` (floor-division cell tile lookup).
    Note: `GridDraggableAnchors2d.closestAnchor` uses round-to-nearest (`gridHandleClosest` /
    `float32RoundToInt?`), NOT floor division! -/
abbrev gridAnchorClosest (origin scale pos : Int) : Int :=
  cellTileAtPixel origin scale pos

/-- Exact integer round-to-nearest-anchor specification `pos ↦ ⌊pos / scale + 1/2⌋ + origin`
    for `scale > 0`, matching `GridDraggableAnchors2d.closestAnchor` (`(position / scaledCellPixelSize).round() + topLeft`
    via Kotlin `Float.roundToInt()` / Java `Math.round(float)` with half-up ties toward `+∞`). -/
def gridHandleClosest (origin scale pos : Int) : Int :=
  (2 * pos + scale) / (2 * scale) + origin

/-- Exact bit-level IEEE-754 binary32 implementation of Kotlin `Float.roundToInt()` /
    Java `Math.round(float)` (returning `none` on `NaN`, saturating to `Int32.minValue` /
    `Int32.maxValue` outside `[-2^31, 2^31)`, and rounding half toward `+∞`).
    Fully kernel-reducible in Lean 4 without opaque `@[extern]` `Float.floor` calls. -/
def f32RoundToIntBits? (bits : UInt32) : Option UInt32 :=
  let sign := (bits >>> 31) != 0
  let exp := ((bits >>> 23) &&& 0xFF).toNat
  let frac := (bits &&& 0x7FFFFF).toNat
  if exp == 255 then
    if frac != 0 then none
    else some (if sign then 0x80000000 else 0x7FFFFFFF)
  else if exp < 126 then
    some 0
  else if exp == 126 then
    if !sign then some 1
    else if frac == 0 then some 0
    else some 0xFFFFFFFF
  else
    let e := exp - 127
    let sig := 0x800000 + frac
    if e >= 31 then
      some (if sign then 0x80000000 else 0x7FFFFFFF)
    else if e >= 23 then
      let mag := sig <<< (e - 23)
      some (if sign then UInt32.ofNat (0x100000000 - mag) else UInt32.ofNat mag)
    else
      let shift := 23 - e
      let intPart := sig >>> shift
      let rem := sig &&& ((1 <<< shift) - 1)
      let half := 1 <<< (shift - 1)
      if !sign then
        some (UInt32.ofNat (if rem >= half then intPart + 1 else intPart))
      else
        let mag := if rem > half then intPart + 1 else intPart
        some (if mag == 0 then 0 else UInt32.ofNat (0x100000000 - mag))

/-- Exact `Float32.roundToInt()` matching Kotlin `kotlin.math.MathKt.roundToInt(Float)`
    (fails closed with `none` on `NaN`, otherwise returns exact signed 32-bit `UInt32`). -/
def float32RoundToInt? (x : Float32) : Option UInt32 :=
  f32RoundToIntBits? x.toBits

/-- Exact `androidx.compose.ui.unit.IntOffsetKt.round-k-4lQ0M(Offset)` rounding both packed
    IEEE-754 `Float32` lanes via `float32RoundToInt?` into a packed `IntOffset` `UInt64`. -/
def offsetRoundToIntOffset? (packedOffset : UInt64) : Option UInt64 :=
  let xBits := (packedOffset >>> 32).toUInt32
  let yBits := packedOffset.toUInt32
  match f32RoundToIntBits? xBits, f32RoundToIntBits? yBits with
  | some rx, some ry => some ((rx.toUInt64 <<< 32) ||| ry.toUInt64)
  | _, _ => none

/-- Model of `MutableCellWindowViewportStateImpl.setScaleRange(value)`: rejects empty `value`. -/
def setScaleRangeModel (curScale : Float32) (newRange : FloatRangeModel) : Option (FloatRangeModel × Float32) :=
  if newRange.isEmpty then none
  else some (newRange, coerceInFloatRange curScale newRange)

end UiCells.Model

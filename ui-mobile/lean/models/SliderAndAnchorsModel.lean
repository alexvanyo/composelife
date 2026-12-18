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
import ComposeJvmSemantics

namespace UiMobile.SliderAndAnchorsModel
open ComposeJvm

/-! ### IEEE-754 `Float32` Helpers Matching JVM / Kotlin / Compose Semantics -/

/-- JDK `Float.floatToIntBits`: canonicalizes any NaN payload to `0x7fc00000`. -/
def floatToIntBits (x : Float32) : UInt32 :=
  if x.isNaN then 0x7fc00000 else x.toBits

/-- JDK `Float.hashCode(float)` (`Float.floatToIntBits(value)`). -/
def floatHashCode (x : Float32) : UInt32 :=
  floatToIntBits x

/-- JDK `Float.compare(float, float)` total ordering (matching `-0.0f < +0.0f` and `NaN > +Infinity`). -/
def floatCompare (a b : Float32) : UInt32 :=
  if a < b then 0xFFFFFFFF
  else if a > b then 1
  else
    let ba := floatToIntBits a
    let bb := floatToIntBits b
    if ba == bb then 0
    else if ba.toBitVec.slt bb.toBitVec then 0xFFFFFFFF
    else 1

/-- JDK `Math.abs(float)`: clears the IEEE-754 sign bit. -/
def absFloat32 (x : Float32) : Float32 :=
  Float32.ofBits (x.toBits &&& 0x7FFFFFFF)

/-- Kotlin `Float.coerceIn(minimumValue, maximumValue)` for valid bounds `!(lo > hi)`. -/
def coerceInFloat32 (v lo hi : Float32) : Float32 :=
  if v < lo then lo
  else if v > hi then hi
  else v

/-- Compose `androidx.compose.ui.util.lerp(start, stop, fraction)`. -/
def lerpFloat32 (start stop fraction : Float32) : Float32 :=
  (Float32.ofBits 0x3f800000 - fraction) * start + fraction * stop

/-- IEEE-754 `a ≤ b` as evaluated by JVM `fcmpg` followed by `ifgt` (false if `a > b` or either is NaN). -/
def fcmpgLe (a b : Float32) : Bool :=
  decide (a < b) || (a == b)

/-- IEEE-754 `a ≥ b` as evaluated by JVM `fcmpl` followed by `iflt` (false if `a < b` or either is NaN). -/
def fcmplGe (a b : Float32) : Bool :=
  decide (b < a) || (a == b)

/-- Exact decimal/canonical formatting hook tag for `Float32` used in `toString` specifications. -/
def formatFloatBits (x : Float32) : String :=
  s!"f32#{x.toBits.toNat}"

/-! ### `ContinuousDraggableAnchors` Pure Model -/

/-- Pure specification of `com.alexvanyo.composelife.ui.mobile.component.ContinuousDraggableAnchors`. -/
structure ContinuousDraggableAnchorsModel where
  minPos : Float32
  maxPos : Float32
  deriving Repr, Inhabited

def ContinuousDraggableAnchorsModel.size (_ : ContinuousDraggableAnchorsModel) : UInt32 :=
  1

def ContinuousDraggableAnchorsModel.minPosition (a : ContinuousDraggableAnchorsModel) : Float32 :=
  a.minPos

def ContinuousDraggableAnchorsModel.maxPosition (a : ContinuousDraggableAnchorsModel) : Float32 :=
  a.maxPos

def ContinuousDraggableAnchorsModel.closestAnchor
    (a : ContinuousDraggableAnchorsModel) (position : Float32) : Float32 :=
  (coerceInFloat32 position a.minPos a.maxPos - a.minPos) / (a.maxPos - a.minPos)

def ContinuousDraggableAnchorsModel.closestAnchorDirectional
    (a : ContinuousDraggableAnchorsModel) (position : Float32) (searchUpwards : Bool) : Option Float32 :=
  if searchUpwards then
    if fcmpgLe position a.maxPos then some (a.closestAnchor position) else none
  else
    if fcmplGe position a.minPos then some (a.closestAnchor position) else none

def ContinuousDraggableAnchorsModel.anchorAt
    (_ : ContinuousDraggableAnchorsModel) (_index : UInt32) : Option Float32 :=
  none

def ContinuousDraggableAnchorsModel.positionAt
    (_ : ContinuousDraggableAnchorsModel) (_index : UInt32) : Float32 :=
  Float32.ofBits 0x7fc00000

def ContinuousDraggableAnchorsModel.positionOf
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) : Float32 :=
  anchor * (a.maxPos - a.minPos) + a.minPos

/-- Exact model of compiled `ContinuousDraggableAnchors.hasPositionFor(anchor)`.
    Observation: in production Kotlin (`anchor in minAnchoredDraggablePosition..maxAnchoredDraggablePosition`),
    `hasPositionFor` checks membership in `[minPos, maxPos]` (position space) rather than normalized
    anchor space `[0f, 1f]` produced by `closestAnchor` / consumed by `positionOf`. -/
def ContinuousDraggableAnchorsModel.hasPositionFor
    (a : ContinuousDraggableAnchorsModel) (anchor : Float32) : Bool :=
  fcmpgLe anchor a.maxPos && fcmpgLe a.minPos anchor

def ContinuousDraggableAnchorsModel.component1 (a : ContinuousDraggableAnchorsModel) : Float32 :=
  a.minPos

def ContinuousDraggableAnchorsModel.component2 (a : ContinuousDraggableAnchorsModel) : Float32 :=
  a.maxPos

def ContinuousDraggableAnchorsModel.copy
    (_ : ContinuousDraggableAnchorsModel) (minPos maxPos : Float32) : ContinuousDraggableAnchorsModel :=
  ⟨minPos, maxPos⟩

def ContinuousDraggableAnchorsModel.copyDefault
    (a : ContinuousDraggableAnchorsModel) (minPos maxPos : Float32) (mask : UInt32) :
    ContinuousDraggableAnchorsModel :=
  ⟨if (mask &&& 1) != 0 then a.minPos else minPos,
   if (mask &&& 2) != 0 then a.maxPos else maxPos⟩

def ContinuousDraggableAnchorsModel.hashCode (a : ContinuousDraggableAnchorsModel) : UInt32 :=
  floatHashCode a.minPos * 31 + floatHashCode a.maxPos

def ContinuousDraggableAnchorsModel.equals
    (a b : ContinuousDraggableAnchorsModel) : Bool :=
  floatCompare a.minPos b.minPos == 0 && floatCompare a.maxPos b.maxPos == 0

def ContinuousDraggableAnchorsModel.toStringWith
    (a : ContinuousDraggableAnchorsModel) (fmt : Float32 → String) : String :=
  s!"ContinuousDraggableAnchors(minAnchoredDraggablePosition={fmt a.minPos}, " ++
    s!"maxAnchoredDraggablePosition={fmt a.maxPos})"

/-! ### `SliderBijection` & `stepsToTickFractions` Pure Models -/

/-- Pure specification of `SliderBijection<T>`. -/
structure SliderBijectionModel (T : Type) where
  valueToSlider : T → Float32
  sliderToValue : Float32 → T

/-- Pure specification of `Float.Companion.IdentitySliderBijection`. -/
def identitySliderBijection : SliderBijectionModel Float32 where
  valueToSlider := id
  sliderToValue := id

def SliderBijectionModel.toSlider {T : Type} (b : SliderBijectionModel T) (value : T) : Float32 :=
  b.valueToSlider value

def SliderBijectionModel.toValue {T : Type} (b : SliderBijectionModel T) (sliderValue : Float32) : T :=
  b.sliderToValue sliderValue

def SliderBijectionModel.rangeToSlider {T : Type} (b : SliderBijectionModel T) (lo hi : T) :
    Float32 × Float32 :=
  (b.valueToSlider lo, b.valueToSlider hi)

def SliderBijectionModel.rangeToValue {T : Type} (b : SliderBijectionModel T) (lo hi : Float32) :
    T × T :=
  (b.sliderToValue lo, b.sliderToValue hi)

/-- Exact rational numerator/denominator pairs `(i, steps + 1)` for `stepsToTickFractions`. -/
def stepsToTickFractionsRat (steps : Nat) : List (Nat × Nat) :=
  if steps == 0 then []
  else (List.range (steps + 2)).map fun i => (i, steps + 1)

/-- Pure `Float32` model of `LabeledSliderKt.stepsToTickFractions(steps)` matching JVM `i2f` + `fdiv`. -/
def stepsToTickFractions (steps : Nat) : List Float32 :=
  (stepsToTickFractionsRat steps).map fun (num, den) =>
    Jvm.i32ToFloat32 (UInt32.ofNat num) / Jvm.i32ToFloat32 (UInt32.ofNat den)

/-! ### `LabeledSlider` Semantics (`setProgress`) & UI Tree Model -/

/-- Inner loop of Kotlin `Iterable<Float>.minByOrNull { abs(it - target) }` using `Float.compare`. -/
def minByAbsDistLoop (target best bestDist : Float32) : List Float32 → Float32
  | [] => best
  | x :: xs =>
    let d := absFloat32 (x - target)
    if !(floatCompare bestDist d).toBitVec.sle 0#32 then
      minByAbsDistLoop target x d xs
    else
      minByAbsDistLoop target best bestDist xs

/-- Exact model of `Iterable<Float>.minByOrNull { abs(it - target) }`. -/
def minByAbsDist (target : Float32) : List Float32 → Option Float32
  | [] => none
  | [x] => some x
  | x :: xs => some (minByAbsDistLoop target x (absFloat32 (x - target)) xs)

/-- Pure model of `resolvedValue` computation in `LabeledSlider`'s `setProgress` semantics action. -/
def resolveSliderProgressValue (rStart rEnd : Float32) (steps : UInt32)
    (tickFractions : List Float32) (targetValue : Float32) : Float32 :=
  let newValue := coerceInFloat32 targetValue rStart rEnd
  if (0#32).slt steps.toBitVec then
    let ticks := tickFractions.map fun frac => lerpFloat32 rStart rEnd frac
    (minByAbsDist newValue ticks).getD newValue
  else
    newValue

/-- Observable outcome of invoking `LabeledSlider`'s `setProgress` semantics action. -/
structure SetProgressResult (T : Type) where
  changed : Bool
  emittedValue : Option T
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `LabeledSlider`'s `setProgress` callback (`LabeledSlider$lambda$8$0$0$0`). -/
def runSetProgress {T : Type} (bijection : SliderBijectionModel T)
    (rStart rEnd : Float32) (steps : UInt32) (tickFractions : List Float32)
    (sliderValue targetValue : Float32) : SetProgressResult T :=
  let resolved := resolveSliderProgressValue rStart rEnd steps tickFractions targetValue
  if resolved == sliderValue then
    { changed := false, emittedValue := none }
  else
    { changed := true, emittedValue := some (bijection.sliderToValue resolved) }

/-- Canonical string summary of a `Float32` range for `UiNode` / `ModAttr` properties. -/
def formatSliderFloatRange (rStart rEnd : Float32) : String :=
  s!"{rStart.toBits.toNat}..{rEnd.toBits.toNat}"

/-- Pure UI-tree specification of `LabeledSlider`:
    `Column(mods)` containing `labelSlotNodes` and a centered `Box` with `progressSemantics` +
    `clearAndSetSemantics(semTarget)`, which contains `PlatformSlider` and the padded `24.dp`-tall
    overlay `Box` containing `overlayNodes`. -/
def labeledSliderUi
    (mods : List ModAttr) (labelSlotNodes overlayNodes : List UiNode)
    (sliderValue rStart rEnd : Float32) (steps : UInt32) (enabled hasOnFinished : Bool)
    (onValueChangeTarget semTarget colorsTag : String) : List UiNode :=
  [ .layout "Column" mods
      (labelSlotNodes ++
        [ .layout "Box"
            [ .custom "progressSemantics"
                [Nat.repr sliderValue.toBits.toNat,
                 formatSliderFloatRange rStart rEnd,
                 Nat.repr steps.toNat],
              .clearAndSetSemantics semTarget ]
            [ .custom "PlatformSlider"
                [ ("valueBits", Nat.repr sliderValue.toBits.toNat),
                  ("onValueChange", onValueChangeTarget),
                  ("valueRange", formatSliderFloatRange rStart rEnd),
                  ("steps", Nat.repr steps.toNat),
                  ("hasOnFinished", if hasOnFinished then "true" else "false"),
                  ("interactionSource", "provided"),
                  ("colors", colorsTag),
                  ("enabled", if enabled then "true" else "false") ]
                [] [],
              .layout "Box"
                [ .paddingHorizontalDp (Jvm.i32ToFloat32 10).toBits (Jvm.i32ToFloat32 0).toBits,
                  .fillMaxWidth none,
                  .custom "heightDp" [Nat.repr (Jvm.i32ToFloat32 24).toBits.toNat] ]
                overlayNodes ] ]) ]

end UiMobile.SliderAndAnchorsModel

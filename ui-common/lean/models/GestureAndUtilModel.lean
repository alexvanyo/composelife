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

namespace UiCommon.GestureAndUtilModel

/-! ### Packed Compose `Offset` Helpers -/

/-- Canonical bit pattern of `Offset.Zero`. -/
def offsetZero : UInt64 := 0

/-- Canonical bit pattern of `Offset.Unspecified` (`Float.NaN` packed in both lanes). -/
def offsetUnspecified : UInt64 := 0x7FC000007FC00000

/-- Pack `(x, y)` `Float32` coordinates into Compose's 64-bit `Offset` layout. -/
def packOffset (x y : Float32) : UInt64 :=
  (x.toBits.toUInt64 <<< 32) ||| (y.toBits.toUInt64 &&& 0xFFFFFFFF)

/-- Unpack the `x` (`Float32`) coordinate from a packed 64-bit `Offset`. -/
def unpackOffsetX (o : UInt64) : Float32 :=
  Float32.ofBits (o >>> 32).toUInt32

/-- Unpack the `y` (`Float32`) coordinate from a packed 64-bit `Offset`. -/
def unpackOffsetY (o : UInt64) : Float32 :=
  Float32.ofBits (o &&& 0xFFFFFFFF).toUInt32

/-- Exact IEEE-754 `Float32` absolute value matching `java.lang.Math.abs(float)`. -/
def float32Abs (f : Float32) : Float32 :=
  Float32.ofBits (f.toBits &&& 0x7FFFFFFF)

/-- Exact IEEE-754 `Float32` signum matching `java.lang.Math.signum(float)`. -/
def float32Signum (f : Float32) : Float32 :=
  if f.isNaN || f == 0.0 then f
  else if f < 0.0 then (-1.0 : Float32)
  else (1.0 : Float32)

/-- IEEE-754 `>=` predicate matching JVM `fcmpl` followed by `iflt` (returns `false` on `NaN`). -/
def float32Ge (a b : Float32) : Bool :=
  b < a || a == b

/-- Algebraic operations on packed Compose `Offset` values supplied by the platform geometry layer. -/
structure OffsetOps where
  zero : UInt64 := offsetZero
  unspecified : UInt64 := offsetUnspecified
  plus : UInt64 → UInt64 → UInt64 := fun a b => a + b
  minus : UInt64 → UInt64 → UInt64 := fun a b => a - b
  div : UInt64 → Float32 → UInt64 := fun a _ => a
  times : UInt64 → Float32 → UInt64 := fun a _ => a
  distance : UInt64 → Float32 := fun _ => Float32.ofBits 0
  deriving Inhabited

/-! ### `TouchSlopDetector` & `CustomDragGestureDetector` Model -/

/-- Pure model of `androidx.compose.foundation.gestures.Orientation`. -/
inductive GestureOrientation where
  | vertical
  | horizontal
  deriving DecidableEq, Repr, Inhabited

/-- Pure state of `TouchSlopDetector`. -/
structure TouchSlopState where
  orientation : Option GestureOrientation
  totalPositionChange : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `TouchSlopDetector.mainAxis`. -/
def TouchSlopState.mainAxis (orient : Option GestureOrientation) (o : UInt64) : Float32 :=
  if orient == some .horizontal then unpackOffsetX o else unpackOffsetY o

/-- Pure model of `TouchSlopDetector.crossAxis`. -/
def TouchSlopState.crossAxis (orient : Option GestureOrientation) (o : UInt64) : Float32 :=
  if orient == some .horizontal then unpackOffsetY o else unpackOffsetX o

/-- Pure model of `TouchSlopDetector.reset`. -/
def TouchSlopState.reset (zero : UInt64 := offsetZero) (s : TouchSlopState) : TouchSlopState :=
  { s with totalPositionChange := zero }

/-- Pure model of `TouchSlopDetector.calculatePostSlopOffset`. -/
def TouchSlopState.calculatePostSlopOffset (ops : OffsetOps) (s : TouchSlopState) (touchSlop : Float32) : UInt64 :=
  match s.orientation with
  | none =>
    let touchSlopOffset := ops.times (ops.div s.totalPositionChange (ops.distance s.totalPositionChange)) touchSlop
    ops.minus s.totalPositionChange touchSlopOffset
  | some orient =>
    let main := TouchSlopState.mainAxis (some orient) s.totalPositionChange
    let cross := TouchSlopState.crossAxis (some orient) s.totalPositionChange
    let finalMain := main - (float32Signum main * touchSlop)
    match orient with
    | .horizontal => packOffset finalMain cross
    | .vertical => packOffset cross finalMain

/-- Pure model of `TouchSlopDetector.addPointerInputChange`. -/
def TouchSlopState.addPointerInputChange (ops : OffsetOps) (s : TouchSlopState)
    (pos prevPos : UInt64) (touchSlop : Float32) : TouchSlopState × Option UInt64 :=
  let positionChange := ops.minus pos prevPos
  let newTotal := ops.plus s.totalPositionChange positionChange
  let s' : TouchSlopState := { s with totalPositionChange := newTotal }
  let inDirection : Float32 :=
    match s.orientation with
    | none => ops.distance newTotal
    | some orient => float32Abs (TouchSlopState.mainAxis (some orient) newTotal)
  if float32Ge inDirection touchSlop then
    (s', some (s'.calculatePostSlopOffset ops touchSlop))
  else
    (s', none)

/-- Pure model of a `PointerInputChange` snapshot relevant to gesture math. -/
structure PointerChange where
  id : UInt64
  pointerType : UInt32
  pressed : Bool
  previousPressed : Bool
  position : UInt64
  previousPosition : UInt64
  consumed : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `PointerEvent.isPointerUp(pointerId)`. -/
def isPointerUp (changes : List PointerChange) (pointerId : UInt64) : Bool :=
  match changes.find? (fun c => c.id == pointerId) with
  | some c => !c.pressed
  | none => true

/-- Exact `mouseToTouchSlopRatio` computed by `CustomDragGestureDetectorKt.<clinit>`. -/
def mouseSlopRatio : Float32 :=
  ((Float.ofBits 4593671619917905920).toFloat32 + Float32.ofBits 0) /
    (18 : UInt32).toInt32.toFloat.toFloat32

/-- Pure model of `ViewConfiguration.pointerSlop(pointerType)`. -/
def pointerSlop (touchSlop ratio : Float32) (mouseType pointerType : UInt32) : Float32 :=
  if pointerType == mouseType then touchSlop * ratio else touchSlop

/-! ### `CustomTransformGestureDetector` Math Model -/

/-- Filter out pointer changes whose type is in `excluded`. -/
def filterPointerChanges (excluded : List UInt32) (changes : List PointerChange) : List PointerChange :=
  changes.filter (fun c => !excluded.contains c.pointerType)

/-- Active pointers: non-excluded changes that are pressed in both previous and current states. -/
def activePointerChanges (excluded : List UInt32) (changes : List PointerChange) : List PointerChange :=
  (filterPointerChanges excluded changes).filter (fun c => c.pressed && c.previousPressed)

/-- Pure model of `Offset.angle()` in `CustomTransformGestureDetectorKt`. -/
def offsetAngle (atan2Fn : Float → Float → Float) (o : UInt64) : Float32 :=
  let x := unpackOffsetX o
  let y := unpackOffsetY o
  if x == Float32.ofBits 0 && y == Float32.ofBits 0 then
    Float32.ofBits 0
  else
    (-(atan2Fn x.toFloat y.toFloat).toFloat32 * Float32.ofBits 1127481344) / Float32.ofBits 1078530011

/-- Centroid accumulation loop over filtered changes. -/
def centroidAccum (ops : OffsetOps) (useCurrent : Bool) :
    UInt64 → UInt32 → List PointerChange → UInt64 × UInt32
  | acc, cnt, [] => (acc, cnt)
  | acc, cnt, c :: rest =>
    if c.pressed && c.previousPressed then
      let pos := if useCurrent then c.position else c.previousPosition
      centroidAccum ops useCurrent (ops.plus acc pos) (cnt + 1) rest
    else
      centroidAccum ops useCurrent acc cnt rest

/-- Pure model of `PointerEvent.calculateCentroid(excludedPointerTypes, useCurrent)`. -/
def calculateCentroid (ops : OffsetOps) (excluded : List UInt32) (useCurrent : Bool)
    (changes : List PointerChange) : UInt64 :=
  let (sum, count) := centroidAccum ops useCurrent ops.zero 0 (filterPointerChanges excluded changes)
  if count == 0 then
    ops.unspecified
  else
    ops.div sum count.toInt32.toFloat.toFloat32

/-- Centroid-size distance accumulation loop over filtered changes. -/
def centroidSizeAccum (ops : OffsetOps) (useCurrent : Bool) (centroid : UInt64) :
    Float32 → UInt32 → List PointerChange → Float32 × UInt32
  | dist, cnt, [] => (dist, cnt)
  | dist, cnt, c :: rest =>
    if c.pressed && c.previousPressed then
      let pos := if useCurrent then c.position else c.previousPosition
      centroidSizeAccum ops useCurrent centroid (dist + ops.distance (ops.minus pos centroid)) (cnt + 1) rest
    else
      centroidSizeAccum ops useCurrent centroid dist cnt rest

/-- Pure model of `PointerEvent.calculateCentroidSize(excludedPointerTypes, useCurrent)`. -/
def calculateCentroidSize (ops : OffsetOps) (excluded : List UInt32) (useCurrent : Bool)
    (changes : List PointerChange) : Float32 :=
  let centroid := calculateCentroid ops excluded useCurrent changes
  if centroid == ops.unspecified then
    Float32.ofBits 0
  else
    let (dist, count) := centroidSizeAccum ops useCurrent centroid (Float32.ofBits 0) 0
      (filterPointerChanges excluded changes)
    dist / count.toInt32.toFloat.toFloat32

/-- Pure model of `PointerEvent.calculatePan(excludedPointerTypes)`. -/
def calculatePan (ops : OffsetOps) (excluded : List UInt32) (changes : List PointerChange) : UInt64 :=
  let currentCentroid := calculateCentroid ops excluded true changes
  if currentCentroid == ops.unspecified then
    ops.zero
  else
    let previousCentroid := calculateCentroid ops excluded false changes
    ops.minus currentCentroid previousCentroid

/-- Pure model of `PointerEvent.calculateZoom(excludedPointerTypes)`. -/
def calculateZoom (ops : OffsetOps) (excluded : List UInt32) (changes : List PointerChange) : Float32 :=
  let currentSize := calculateCentroidSize ops excluded true changes
  let previousSize := calculateCentroidSize ops excluded false changes
  if currentSize == Float32.ofBits 0 || previousSize == Float32.ofBits 0 then
    Float32.ofBits 1065353216
  else
    currentSize / previousSize

/-- Wrap an angle difference into `[-180, 180]` matching `calculateRotation`'s `when` expression. -/
def wrapAngleDiff (angleDiff : Float32) : Float32 :=
  if Float32.ofBits 1127481344 < angleDiff then
    angleDiff - Float32.ofBits 1135869952
  else if angleDiff < Float32.ofBits 3274964992 then
    angleDiff + Float32.ofBits 1135869952
  else
    angleDiff

/-- Weighted rotation accumulation loop over filtered changes. -/
def rotationAccum (ops : OffsetOps) (atan2Fn : Float → Float → Float)
    (currCentroid prevCentroid : UInt64) :
    Float32 → Float32 → List PointerChange → Float32 × Float32
  | rot, wt, [] => (rot, wt)
  | rot, wt, c :: rest =>
    if c.pressed && c.previousPressed then
      let prevOff := ops.minus c.previousPosition prevCentroid
      let currOff := ops.minus c.position currCentroid
      let angleDiff := offsetAngle atan2Fn currOff - offsetAngle atan2Fn prevOff
      let w := ops.distance (ops.plus currOff prevOff) / Float32.ofBits 1073741824
      rotationAccum ops atan2Fn currCentroid prevCentroid (rot + wrapAngleDiff angleDiff * w) (wt + w) rest
    else
      rotationAccum ops atan2Fn currCentroid prevCentroid rot wt rest

/-- Count pointers pressed in both previous and current states (32-bit saturating/wrapping `Int` sum). -/
def countActivePointers : UInt32 → List PointerChange → UInt32
  | acc, [] => acc
  | acc, c :: rest =>
    countActivePointers (acc + if c.previousPressed && c.pressed then 1 else 0) rest

/-- Pure model of `PointerEvent.calculateRotation(excludedPointerTypes)`.
    Matches Kotlin faithfully, including calling `calculateCentroid` with default `excludedPointerTypes = []`. -/
def calculateRotation (ops : OffsetOps) (atan2Fn : Float → Float → Float)
    (excluded : List UInt32) (changes : List PointerChange) : Float32 :=
  let filtered := filterPointerChanges excluded changes
  let pointerCount := countActivePointers 0 filtered
  if pointerCount.toBitVec.slt 2#32 then
    Float32.ofBits 0
  else
    let currentCentroid := calculateCentroid ops [] true changes
    let previousCentroid := calculateCentroid ops [] false changes
    let (rot, wt) := rotationAccum ops atan2Fn currentCentroid previousCentroid
      (Float32.ofBits 0) (Float32.ofBits 0) filtered
    if wt == Float32.ofBits 0 then
      Float32.ofBits 0
    else
      rot / wt

/-! ### `TrimWhitespace` Model -/

/-- Pure model of a single `TextFieldBuffer.ChangeList` entry. -/
structure TextChangeEntry where
  rangeMin : UInt32
  rangeMax : UInt32
  collapsed : Bool
  substring : String
  deriving DecidableEq, Repr, Inhabited

/-- Filter out all characters satisfying `isWs`. -/
def filterNonWhitespace (isWs : Char → Bool) (s : String) : String :=
  String.ofList (s.toList.filter (fun c => !isWs c))

/-- Pure model of `TrimWhitespace.transformInput`: produces the ordered list of `(min, max, replacement)` calls
    applied to the `TextFieldBuffer`, skipping collapsed ranges. -/
def trimWhitespaceReplacements (isWs : Char → Bool) :
    List TextChangeEntry → List (UInt32 × UInt32 × String)
  | [] => []
  | c :: rest =>
    if c.collapsed then
      trimWhitespaceReplacements isWs rest
    else
      (c.rangeMin, c.rangeMax, filterNonWhitespace isWs c.substring) ::
        trimWhitespaceReplacements isWs rest

/-! ### `CompositionLocalSharedTransitionScope` Model -/

/-- Pure model of `Modifier.trySharedElement`: composes `identityMod` when either scope is `none`,
    otherwise forwards to `mkShared`. -/
def trySharedElementModel {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkShared : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S) : M :=
  match animScope, sharedScope with
  | some a, some s => composeThen base (mkShared s a)
  | _, _ => composeThen base identityMod

/-- Pure model of `Modifier.trySharedBounds`: composes `identityMod` when either scope is `none`,
    otherwise forwards to `mkSharedBounds`. -/
def trySharedBoundsModel {M A S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkSharedBounds : S → A → M)
    (base : M) (animScope : Option A) (sharedScope : Option S) : M :=
  match animScope, sharedScope with
  | some a, some s => composeThen base (mkSharedBounds s a)
  | _, _ => composeThen base identityMod

/-- Pure model of `Modifier.trySharedElementWithCallerManagedVisibility`: composes `identityMod` when
    `sharedScope` is `none`, otherwise forwards to `mkSharedCallerManaged`. -/
def trySharedElementWithCallerManagedVisibilityModel {M S : Type}
    (composeThen : M → M → M) (identityMod : M) (mkSharedCallerManaged : S → M)
    (base : M) (sharedScope : Option S) : M :=
  match sharedScope with
  | some s => composeThen base (mkSharedCallerManaged s)
  | none => composeThen base identityMod

/-- Pure model of `ParentClip.getClipPath`: returns `parentSharedContentState?.clipPathInOverlay`. -/
def parentClipPathModel {P : Type} (parentClip : Option (Option P)) : Option P :=
  match parentClip with
  | none => none
  | some clip => clip

/-! ### `LayoutDirectionAwareScope` Model -/

/-- Pure model of `LayoutDirectionAwareScope`. -/
structure LayoutDirectionAwareScopeModel (D : Type) where
  layoutDirection : D
  deriving DecidableEq, Repr, Inhabited

/-- Pure model of `MeasureScope.asLayoutDirectionAwareScope()`. -/
def asLayoutDirectionAwareScopeModel {D : Type} (dir : D) : LayoutDirectionAwareScopeModel D :=
  ⟨dir⟩

end UiCommon.GestureAndUtilModel

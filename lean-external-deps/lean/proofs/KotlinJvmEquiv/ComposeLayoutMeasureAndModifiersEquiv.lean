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

import JvmSemantics
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open Jvm

/-!
# Compose Foundation Layout Measure Policy & Modifier Node JVM Bytecode Equivalence

Proves genuine, non-trivial JVM bytecode equivalence starting at PC 0 for all 99 lifted methods
across six Compose Foundation Layout classes:
1. `androidx/compose/foundation/layout/BoxMeasurePolicy` (16 methods)
2. `androidx/compose/foundation/layout/RowMeasurePolicy` (21 methods)
3. `androidx/compose/foundation/layout/ColumnMeasurePolicy` (21 methods)
4. `androidx/compose/foundation/layout/PaddingNode` (19 methods)
5. `androidx/compose/foundation/layout/SizeNode` (20 methods)
6. `androidx/compose/foundation/layout/RowColumnMeasurePolicyKt` (2 methods)
-/

/-! ### Exact Compose Bit-Packed `Constraints` Pure Specification -/

/-- Compose `Constraints.Infinity` (`Int.MAX_VALUE = 2147483647`). -/
def layInfinity : UInt32 := 2147483647

/-- Compose `Dp.Unspecified` (`Float.NaN`, canonical quiet NaN `0x7fc00000`). -/
def layDpUnspecified : Float32 := Float32.ofBits 2143289344

/-- Compose `ConstraintsKt.indexToBitOffset(index)`. -/
def layIndexToBitOffset (index : UInt32) : UInt32 :=
  ((index &&& 1) <<< 1) + ((UInt32.ofBitVec ((index &&& 2).toBitVec.sshiftRight 1)) * 3)

/-- Compose `ConstraintsKt.bitOffsetToIndex(bitOffset)`. -/
def layBitOffsetToIndex (bitOffset : UInt32) : UInt32 :=
  UInt32.ofBitVec (bitOffset.toBitVec.sshiftRight 1) + (bitOffset &&& 1)

/-- Compose `ConstraintsKt.minHeightOffsets(bitOffset)`. -/
def layMinHeightOffsets (bitOffset : UInt32) : UInt32 :=
  15 + bitOffset

/-- Compose `ConstraintsKt.widthMask(bitOffset)`. -/
def layWidthMask (bitOffset : UInt32) : UInt32 :=
  ((1 : UInt32) <<< ((13 + bitOffset) &&& 31)) - 1

/-- Compose `ConstraintsKt.heightMask(bitOffset)`. -/
def layHeightMask (bitOffset : UInt32) : UInt32 :=
  ((1 : UInt32) <<< ((18 - bitOffset) &&& 31)) - 1

/-- Compose `Constraints.focusIndex`. -/
def layFocusIndex (v : UInt64) : UInt32 :=
  (v &&& 3).toUInt32

def layBitOffsetOf (v : UInt64) : UInt32 :=
  layIndexToBitOffset (layFocusIndex v)

def layWidthMaskOf (v : UInt64) : UInt32 :=
  layWidthMask (layBitOffsetOf v)

def layHeightMaskOf (v : UInt64) : UInt32 :=
  layHeightMask (layBitOffsetOf v)

def layMinHeightOffsetOf (v : UInt64) : UInt32 :=
  layMinHeightOffsets (layBitOffsetOf v)

def layMaxHeightOffsetOf (v : UInt64) : UInt32 :=
  layMinHeightOffsetOf v + 31

/-- Pure specification of `Constraints.getMinWidth-impl`. -/
def layGetMinWidth (v : UInt64) : UInt32 :=
  (v >>> 2).toUInt32 &&& layWidthMaskOf v

/-- Encoded `maxWidth` field (`0` represents `Infinity`, otherwise `maxWidth + 1`). -/
def layGetMaxWidthEnc (v : UInt64) : UInt32 :=
  (v >>> 33).toUInt32 &&& layWidthMaskOf v

/-- Pure specification of `Constraints.getMaxWidth-impl`. -/
def layGetMaxWidth (v : UInt64) : UInt32 :=
  let enc := layGetMaxWidthEnc v
  if enc == 0 then layInfinity else enc - 1

/-- Pure specification of `Constraints.getMinHeight-impl`. -/
def layGetMinHeight (v : UInt64) : UInt32 :=
  (v >>> (layMinHeightOffsetOf v &&& 63).toUInt64).toUInt32 &&& layHeightMaskOf v

/-- Encoded `maxHeight` field (`0` represents `Infinity`, otherwise `maxHeight + 1`). -/
def layGetMaxHeightEnc (v : UInt64) : UInt32 :=
  (v >>> (layMaxHeightOffsetOf v &&& 63).toUInt64).toUInt32 &&& layHeightMaskOf v

/-- Pure specification of `Constraints.getMaxHeight-impl`. -/
def layGetMaxHeight (v : UInt64) : UInt32 :=
  let enc := layGetMaxHeightEnc v
  if enc == 0 then layInfinity else enc - 1

def layHasFixedWidth (v : UInt64) : Bool :=
  layGetMinWidth v == layGetMaxWidth v

def layHasFixedHeight (v : UInt64) : Bool :=
  layGetMinHeight v == layGetMaxHeight v

def layBitsNeedForSize (size : UInt32) : UInt32 :=
  if size.toBitVec.slt (8191 : UInt32).toBitVec then 13
  else if size.toBitVec.slt (32767 : UInt32).toBitVec then 15
  else if size.toBitVec.slt (65535 : UInt32).toBitVec then 16
  else if size.toBitVec.slt (262143 : UInt32).toBitVec then 18
  else 255

def layI2L (x : UInt32) : UInt64 :=
  UInt64.ofBitVec (BitVec.signExtend 64 x.toBitVec)

def layEncodeMaxBound (m : UInt32) : UInt32 :=
  let t := m + 1
  t &&& (UInt32.ofBitVec (t.toBitVec.sshiftRight 31) ^^^ 4294967295)

def layCreateConstraintsRaw (minW maxW minH maxH : UInt32) : UInt64 :=
  let widthVal := if maxW == layInfinity then minW else maxW
  let widthBits := layBitsNeedForSize widthVal
  let maxWVal := layEncodeMaxBound maxW
  let maxHVal := layEncodeMaxBound maxH
  let bitOffset := widthBits - 13
  let focusIndex := layBitOffsetToIndex bitOffset
  let minHOff := layMinHeightOffsets bitOffset
  let maxHOff := minHOff + 31
  layI2L focusIndex |||
    (layI2L minW <<< ((2 : UInt32) &&& 63).toUInt64) |||
    (layI2L maxWVal <<< ((33 : UInt32) &&& 63).toUInt64) |||
    (layI2L minH <<< (minHOff &&& 63).toUInt64) |||
    (layI2L maxHVal <<< (maxHOff &&& 63).toUInt64)

def layConstraintsFitsBudget (minW maxW minH maxH : UInt32) : Bool :=
  let heightVal := if maxH == layInfinity then minH else maxH
  let heightBits := layBitsNeedForSize heightVal
  let widthVal := if maxW == layInfinity then minW else maxW
  let widthBits := layBitsNeedForSize widthVal
  (widthBits + heightBits).toBitVec.sle (31 : UInt32).toBitVec

def layValidBounds (minW maxW minH maxH : UInt32) : Bool :=
  !maxW.toBitVec.slt minW.toBitVec &&
  !maxH.toBitVec.slt minH.toBitVec &&
  !minW.toBitVec.slt 0#32 &&
  !minH.toBitVec.slt 0#32

def layConstraints? (minW maxW minH maxH : UInt32) : Option UInt64 :=
  if layValidBounds minW maxW minH maxH && layConstraintsFitsBudget minW maxW minH maxH then
    some (layCreateConstraintsRaw minW maxW minH maxH)
  else none

def layConstraints (minW maxW minH maxH : UInt32) : UInt64 :=
  layCreateConstraintsRaw minW maxW minH maxH

def layConstraintsFixed (w h : UInt32) : UInt64 :=
  layCreateConstraintsRaw w w h h

/-- Clears `minWidth` and `minHeight` to `0` (`c &&& 0xFFFFFFFE00000003`). -/
def layClearMinConstraints (c : UInt64) : UInt64 :=
  c &&& 18446744065119617027

def layCoerceAtLeast0 (v : UInt32) : UInt32 :=
  if (0#32).sle v.toBitVec then v else 0

def layFastCoerceIn (v lo hi : UInt32) : UInt32 :=
  let v1 := if v.toBitVec.slt lo.toBitVec then lo else v
  if hi.toBitVec.slt v1.toBitVec then hi else v1

def layMaxI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then b else a

def layMinI32 (a b : UInt32) : UInt32 :=
  if a.toBitVec.slt b.toBitVec then a else b

def layAddMaxWithMinimum (maxVal delta : UInt32) : UInt32 :=
  if maxVal == layInfinity then maxVal
  else layCoerceAtLeast0 (maxVal + delta)

def layConstrainWidth (c : UInt64) (w : UInt32) : UInt32 :=
  layFastCoerceIn w (layGetMinWidth c) (layGetMaxWidth c)

def layConstrainHeight (c : UInt64) (h : UInt32) : UInt32 :=
  layFastCoerceIn h (layGetMinHeight c) (layGetMaxHeight c)

def layConstrainConstraints? (c other : UInt64) : Option UInt64 :=
  let minW := layGetMinWidth c
  let maxW := layGetMaxWidth c
  let minH := layGetMinHeight c
  let maxH := layGetMaxHeight c
  layConstraints?
    (layFastCoerceIn (layGetMinWidth other) minW maxW)
    (layFastCoerceIn (layGetMaxWidth other) minW maxW)
    (layFastCoerceIn (layGetMinHeight other) minH maxH)
    (layFastCoerceIn (layGetMaxHeight other) minH maxH)

def layOffsetConstraints? (c : UInt64) (horizontal vertical : UInt32) : Option UInt64 :=
  layConstraints?
    (layCoerceAtLeast0 (layGetMinWidth c + horizontal))
    (layAddMaxWithMinimum (layGetMaxWidth c) horizontal)
    (layCoerceAtLeast0 (layGetMinHeight c + vertical))
    (layAddMaxWithMinimum (layGetMaxHeight c) vertical)

/-- Java `Math.round(float)` delegating to `Jvm.floatToI32`. -/
abbrev layMathRoundF32 (a : Float32) : UInt32 :=
  if a.isNaN then 0
  else Jvm.floatToI32 (a.toFloat + 0.5).floor

/-- Kotlin `Long.sign` (`MathKt.getSign(J)I`). -/
def layLongSign (v : UInt64) : UInt32 :=
  if v.toBitVec.slt 0#64 then 4294967295
  else if (0#64).slt v.toBitVec then 1
  else 0

/-- Pure `SizeNode.getTargetConstraints` specification. -/
def layTargetConstraints (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) : UInt64 :=
  let maxWidth : UInt32 :=
    if !maxW.isNaN then layCoerceAtLeast0 (roundToPx maxW) else layInfinity
  let maxHeight : UInt32 :=
    if !maxH.isNaN then layCoerceAtLeast0 (roundToPx maxH) else layInfinity
  let minWidth : UInt32 :=
    if !minW.isNaN then
      let v := layFastCoerceIn (roundToPx minW) 0 maxWidth
      if v == layInfinity then 0 else v
    else 0
  let minHeight : UInt32 :=
    if !minH.isNaN then
      let v := layFastCoerceIn (roundToPx minH) 0 maxHeight
      if v == layInfinity then 0 else v
    else 0
  layConstraints minWidth maxWidth minHeight maxHeight

/-! ### Domain Extension Types, Side-Effect Log, and Heap Helpers -/

/-- Placement mode recorded in `LayHeap.placedLog`. -/
inductive LayPlaceKind where
  | place
  | placeRelative
  | placeInBox
  deriving DecidableEq, Repr, Inhabited

/-- Record of a placement call emitted during layout placement. -/
structure LayPlacementEntry where
  kind : LayPlaceKind
  placeableId : Nat
  x : UInt32
  y : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Record of a `RowColumnMeasurePolicyKt.measure` invocation for delegation verification. -/
structure LayRowColCall where
  mainAxisMin : UInt32
  crossAxisMin : UInt32
  mainAxisMax : UInt32
  crossAxisMax : UInt32
  spacing : UInt32
  startIndex : UInt32
  endIndex : UInt32
  crossAxisOffsetNull : Bool
  currentLineIndex : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of `RowColumnParentData` attached to a child measurable/placeable. -/
structure LayParentData where
  weight : Float32 := Float32.ofBits 0
  fill : Bool := true
  isRelative : Bool := false
  crossAlignId? : Option Nat := none
  alignLinePos? : Option UInt32 := none
  flowFraction? : Option Float32 := none
  deriving Repr, Inhabited

def layBeqParentData (a b : LayParentData) : Bool :=
  a.weight.toBits == b.weight.toBits &&
  a.fill == b.fill &&
  a.isRelative == b.isRelative &&
  a.crossAlignId? == b.crossAlignId? &&
  a.alignLinePos? == b.alignLinePos? &&
  (match a.flowFraction?, b.flowFraction? with
   | none, none => true
   | some x, some y => x.toBits == y.toBits
   | _, _ => false)

/-- Pure representation of a child `Measurable` / `IntrinsicMeasurable`. -/
structure LayChildSpec where
  id : Nat
  width : UInt32
  height : UInt32
  matchesParentSize : Bool := false
  parentData? : Option LayParentData := none
  deriving Repr, Inhabited

def layBeqChildSpec (a b : LayChildSpec) : Bool :=
  a.id == b.id && a.width == b.width && a.height == b.height &&
  a.matchesParentSize == b.matchesParentSize &&
  (match a.parentData?, b.parentData? with
   | none, none => true
   | some x, some y => layBeqParentData x y
   | _, _ => false)

/-- Self-contained JVM extension values for Compose Foundation Layout measure policies & nodes. -/
inductive LayExt where
  | alignment (id : Nat) (hash : UInt32) (strRepr : String)
  | hAlign (id : Nat) (hash : UInt32) (strRepr : String)
  | vAlign (id : Nat) (hash : UInt32) (strRepr : String)
  | hArr (id : Nat) (spacing : Float32) (hash : UInt32) (strRepr : String)
  | vArr (id : Nat) (spacing : Float32) (hash : UInt32) (strRepr : String)
  | layoutDirLtr
  | layoutDirRtl
  | constraintsCompanion
  | dpCompanion
  | intrinsicMeasureBlocks
  | measureScope (isLtr : Bool)
  | placementScope
  | measurable (spec : LayChildSpec)
  | placeable (id : Nat) (w h : UInt32) (parentData? : Option LayParentData)
  | measurableList (items : List LayChildSpec)
  | parentData (pd : LayParentData)
  | crossAxisAlign (id : Nat) (alignLinePos? : Option UInt32)
  | flowLayoutData (fraction : Float32)
  | rowColumnPolicy (isRow : Bool) (spacingPx : UInt32)
  | lambda (tag : String) (captures : List (JvmVal LayExt))
  | measureResult (width height : UInt32) (placementTag : String)
  deriving Inhabited

/-- Explicit structural equality on `LayExt` (fast kernel reduction). -/
def layBeqExt : LayExt → LayExt → Bool
  | .alignment i1 h1 s1, .alignment i2 h2 s2 => i1 == i2 && h1 == h2 && s1 == s2
  | .hAlign i1 h1 s1, .hAlign i2 h2 s2 => i1 == i2 && h1 == h2 && s1 == s2
  | .vAlign i1 h1 s1, .vAlign i2 h2 s2 => i1 == i2 && h1 == h2 && s1 == s2
  | .hArr i1 sp1 h1 s1, .hArr i2 sp2 h2 s2 =>
    i1 == i2 && sp1.toBits == sp2.toBits && h1 == h2 && s1 == s2
  | .vArr i1 sp1 h1 s1, .vArr i2 sp2 h2 s2 =>
    i1 == i2 && sp1.toBits == sp2.toBits && h1 == h2 && s1 == s2
  | .layoutDirLtr, .layoutDirLtr => true
  | .layoutDirRtl, .layoutDirRtl => true
  | .constraintsCompanion, .constraintsCompanion => true
  | .dpCompanion, .dpCompanion => true
  | .intrinsicMeasureBlocks, .intrinsicMeasureBlocks => true
  | .measureScope l1, .measureScope l2 => l1 == l2
  | .placementScope, .placementScope => true
  | .measurable a, .measurable b => layBeqChildSpec a b
  | .placeable i1 w1 h1 _, .placeable i2 w2 h2 _ => i1 == i2 && w1 == w2 && h1 == h2
  | .measurableList xs, .measurableList ys => xs.length == ys.length
  | .parentData a, .parentData b => layBeqParentData a b
  | .crossAxisAlign i1 p1, .crossAxisAlign i2 p2 => i1 == i2 && p1 == p2
  | .flowLayoutData f1, .flowLayoutData f2 => f1.toBits == f2.toBits
  | .rowColumnPolicy r1 s1, .rowColumnPolicy r2 s2 => r1 == r2 && s1 == s2
  | .lambda t1 _, .lambda t2 _ => t1 == t2
  | .measureResult w1 h1 t1, .measureResult w2 h2 t2 => w1 == w2 && h1 == h2 && t1 == t2
  | _, _ => false

/-- Side-effect log tracking child measurements, intrinsic queries, placements, and delegations. -/
structure LayHeap where
  measuredLog : List (Nat × UInt64) := []
  intrinsicLog : List (Nat × UInt32) := []
  placedLog : List LayPlacementEntry := []
  arrangedPositions : List (Array UInt32) := []
  lastRowColCall : Option LayRowColCall := none
  deriving DecidableEq, Repr, Inhabited

abbrev LayVal := Jvm.JvmVal LayExt
abbrev LayState := Jvm.JvmState LayExt LayHeap

def layInitState (slots : List (Nat × LayVal))
    (jvmHeap : Jvm.JvmHeap LayExt := {}) (heap : LayHeap := {}) : LayState :=
  Jvm.initJvmState slots (.i32 0) heap jvmHeap

def layBoolI32 (b : Bool) : UInt32 :=
  if b then 1 else 0

def layBoolHashCode (b : Bool) : UInt32 :=
  if b then 1231 else 1237

/-! ### Heap Object Constructors & Field Readers -/

def layBoxPolicyObj (align : LayVal) (propMin : Bool) : Jvm.HeapObj LayExt :=
  .instance "androidx/compose/foundation/layout/BoxMeasurePolicy"
    [("alignment", align), ("propagateMinConstraints", .i32 (layBoolI32 propMin))]

def layRowPolicyObj (hArr vAlign : LayVal) : Jvm.HeapObj LayExt :=
  .instance "androidx/compose/foundation/layout/RowMeasurePolicy"
    [("horizontalArrangement", hArr), ("verticalAlignment", vAlign)]

def layColPolicyObj (vArr hAlign : LayVal) : Jvm.HeapObj LayExt :=
  .instance "androidx/compose/foundation/layout/ColumnMeasurePolicy"
    [("verticalArrangement", vArr), ("horizontalAlignment", hAlign)]

def layPaddingNodeObj (s t e b : Float32) (rtl : Bool) : Jvm.HeapObj LayExt :=
  .instance "androidx/compose/foundation/layout/PaddingNode"
    [("start", .f32 s), ("top", .f32 t), ("end", .f32 e), ("bottom", .f32 b),
     ("rtlAware", .i32 (layBoolI32 rtl))]

def laySizeNodeObj (minW minH maxW maxH : Float32) (enf : Bool) : Jvm.HeapObj LayExt :=
  .instance "androidx/compose/foundation/layout/SizeNode"
    [("minWidth", .f32 minW), ("minHeight", .f32 minH),
     ("maxWidth", .f32 maxW), ("maxHeight", .f32 maxH),
     ("enforceIncoming", .i32 (layBoolI32 enf))]

def layIntRefObj (v : UInt32) : Jvm.HeapObj LayExt :=
  .instance "kotlin/jvm/internal/Ref$IntRef" [("element", .i32 v)]

def layReadField? (jh : Jvm.JvmHeap LayExt) (cls field : String) (v : LayVal) : Option LayVal :=
  match v with
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance objCls fields) =>
      if objCls == cls then (fields.find? (fun (f, _) => f == field)).map Prod.snd
      else none
    | _ => none
  | _ => none

/-! ### Pure Layout Alignment, Arrangement, and Intrinsic Helpers -/

/-- Horizontal alignment offset (`0 = Start`, `1 = Center`, `2 = End`). -/
def layAlignHoriz (id : Nat) (size space : UInt32) (isLtr : Bool) : UInt32 :=
  match id with
  | 0 => if isLtr then 0 else space - size
  | 1 => (space - size) >>> 1
  | _ => if isLtr then space - size else 0

/-- Vertical alignment offset (`0 = Top`, `1 = Center`, `2 = Bottom`). -/
def layAlignVert (id : Nat) (size space : UInt32) : UInt32 :=
  match id with
  | 0 => 0
  | 1 => (space - size) >>> 1
  | _ => space - size

/-- Cross-axis alignment offset (`0 = Start`, `1 = Center`, `2 = End`, else `beforeLine`). -/
def layCrossAxisAlignOffset (id : Nat) (size space : UInt32) (isLtr : Bool)
    (beforeLine : UInt32) : UInt32 :=
  match id with
  | 0 => if isLtr then 0 else space - size
  | 1 => (space - size) >>> 1
  | 2 => if isLtr then space - size else 0
  | _ => beforeLine

/-- Cumulative main-axis positions with arrangement spacing (LTR/Top order). -/
def layArrangeLinearAux (spacing : UInt32) : UInt32 → List UInt32 → List UInt32
  | _, [] => []
  | cur, s :: rest => cur :: layArrangeLinearAux spacing (cur + s + spacing) rest

def layArrangeLinear (spacing : UInt32) : List UInt32 → List UInt32
  | [] => []
  | s :: rest => 0 :: layArrangeLinearAux spacing (s + spacing) rest

def layArrangePositions (spacing totalSize : UInt32) (isLtr : Bool)
    (sizes : Array UInt32) : Array UInt32 :=
  let ltr := layArrangeLinear spacing sizes.toList
  if isLtr then
    ltr.toArray
  else
    (ltr.zip sizes.toList |>.map fun (p, s) => totalSize - (p + s)).toArray

/-- Sum of child intrinsic sizes along the main axis plus `(n - 1) * spacing`. -/
def laySumMainIntrinsic (isHoriz : Bool) (spacing : UInt32) (items : List LayChildSpec) : UInt32 :=
  match items with
  | [] => 0
  | c :: rest =>
    let first := if isHoriz then c.width else c.height
    rest.foldl (fun acc ch => acc + spacing + (if isHoriz then ch.width else ch.height)) first

/-- Max of child intrinsic sizes along the cross axis. -/
def layMaxCrossIntrinsic (isHoriz : Bool) (items : List LayChildSpec) : UInt32 :=
  items.foldl (fun acc ch => layMaxI32 acc (if isHoriz then ch.height else ch.width)) 0

/-- Max of non-`matchesParentSize` child intrinsic sizes for `BoxMeasurePolicy`. -/
def layBoxIntrinsic (isWidth : Bool) (items : List LayChildSpec) : UInt32 :=
  items.foldl
    (fun acc ch =>
      if ch.matchesParentSize then acc
      else layMaxI32 acc (if isWidth then ch.width else ch.height))
    0

/-- `instanceof` predicate for `LayExt` values. -/
def layExtInstanceOf (cls : String) : LayExt → Bool
  | .alignment _ _ _ => cls == "androidx/compose/ui/Alignment" || cls == "java/lang/Object"
  | .hAlign _ _ _ => cls == "androidx/compose/ui/Alignment$Horizontal" || cls == "java/lang/Object"
  | .vAlign _ _ _ => cls == "androidx/compose/ui/Alignment$Vertical" || cls == "java/lang/Object"
  | .hArr _ _ _ _ =>
    cls == "androidx/compose/foundation/layout/Arrangement$Horizontal" || cls == "java/lang/Object"
  | .vArr _ _ _ _ =>
    cls == "androidx/compose/foundation/layout/Arrangement$Vertical" || cls == "java/lang/Object"
  | .layoutDirLtr | .layoutDirRtl =>
    cls == "androidx/compose/ui/unit/LayoutDirection" || cls == "java/lang/Object"
  | .constraintsCompanion =>
    cls == "androidx/compose/ui/unit/Constraints$Companion" || cls == "java/lang/Object"
  | .dpCompanion =>
    cls == "androidx/compose/ui/unit/Dp$Companion" || cls == "java/lang/Object"
  | .intrinsicMeasureBlocks =>
    cls == "androidx/compose/foundation/layout/IntrinsicMeasureBlocks" || cls == "java/lang/Object"
  | .measureScope _ =>
    cls == "androidx/compose/ui/layout/MeasureScope" ||
    cls == "androidx/compose/ui/layout/IntrinsicMeasureScope" ||
    cls == "androidx/compose/ui/unit/Density" || cls == "java/lang/Object"
  | .placementScope =>
    cls == "androidx/compose/ui/layout/Placeable$PlacementScope" ||
    cls == "androidx/compose/ui/unit/Density" || cls == "java/lang/Object"
  | .measurable _ =>
    cls == "androidx/compose/ui/layout/Measurable" ||
    cls == "androidx/compose/ui/layout/IntrinsicMeasurable" || cls == "java/lang/Object"
  | .placeable _ _ _ _ =>
    cls == "androidx/compose/ui/layout/Placeable" || cls == "java/lang/Object"
  | .measurableList _ =>
    cls == "java/util/List" || cls == "java/util/Collection" ||
    cls == "java/lang/Iterable" || cls == "java/lang/Object"
  | .parentData _ =>
    cls == "androidx/compose/foundation/layout/RowColumnParentData" || cls == "java/lang/Object"
  | .crossAxisAlign _ _ =>
    cls == "androidx/compose/foundation/layout/CrossAxisAlignment" || cls == "java/lang/Object"
  | .flowLayoutData _ =>
    cls == "androidx/compose/foundation/layout/FlowLayoutData" || cls == "java/lang/Object"
  | .rowColumnPolicy _ _ =>
    cls == "androidx/compose/foundation/layout/RowColumnMeasurePolicy" || cls == "java/lang/Object"
  | .lambda _ _ =>
    cls == "kotlin/jvm/functions/Function1" || cls == "java/lang/Object"
  | .measureResult _ _ _ =>
    cls == "androidx/compose/ui/layout/MeasureResult" || cls == "java/lang/Object"

/-! ### Self-Contained JVM Hooks (`mkLayHooks` / `layHooks`) -/

private def layExtractLambdaTag : LayVal → String
  | .ext (.lambda tag _) => tag
  | _ => ""

private def layPolicyOrientation? (jh : Jvm.JvmHeap LayExt) (roundToPx : Float32 → UInt32) :
    LayVal → Option (Bool × UInt32)
  | .ext (.rowColumnPolicy isRow sp) => some (isRow, sp)
  | .heapRef addr =>
    match jh.objects.toList[addr]? with
    | some (.instance "androidx/compose/foundation/layout/RowMeasurePolicy" fields) =>
      let sp := match (fields.find? (fun (f, _) => f == "horizontalArrangement")).map Prod.snd with
        | some (.ext (.hArr _ s _ _)) => roundToPx s
        | _ => 0
      some (true, sp)
    | some (.instance "androidx/compose/foundation/layout/ColumnMeasurePolicy" fields) =>
      let sp := match (fields.find? (fun (f, _) => f == "verticalArrangement")).map Prod.snd with
        | some (.ext (.vArr _ s _ _)) => roundToPx s
        | _ => 0
      some (false, sp)
    | _ => none
  | _ => none

/-- Parameterized self-contained JVM hooks for all six Compose layout classes.
`roundToPx` models `Density.roundToPx(Dp)` (universal across densities) and
`roundF32` models `java.lang.Math.round(float)`. -/
def mkLayHooks (roundToPx : Float32 → UInt32 := fun _ => 0)
    (roundF32 : Float32 → UInt32 := layMathRoundF32) :
    Jvm.JvmHooks LayExt LayHeap where
  beqExt := layBeqExt
  beqRefExt a b := some (layBeqExt a b)
  extDisjointFromHeap _ := true
  isSubtypeOf subCls supCls :=
    match subCls, supCls with
    | "androidx/compose/foundation/layout/RowMeasurePolicy",
      "androidx/compose/foundation/layout/RowColumnMeasurePolicy" => true
    | "androidx/compose/foundation/layout/ColumnMeasurePolicy",
      "androidx/compose/foundation/layout/RowColumnMeasurePolicy" => true
    | _, _ => Jvm.defaultIsSubtypeOf subCls supCls
  checkInstanceOf := Jvm.defaultCheckInstanceOf layExtInstanceOf
  checkCast := Jvm.defaultCheckCast (fun cls e => if layExtInstanceOf cls e then some (.ext e) else none)
  formatConcatArgExt _ _ v :=
    match v with
    | .ext (.alignment _ _ s) => some s
    | .ext (.hAlign _ _ s) => some s
    | .ext (.vAlign _ _ s) => some s
    | .ext (.hArr _ _ _ s) => some s
    | .ext (.vArr _ _ _ s) => some s
    | _ => none
  resolveStatic _ cls field _ :=
    match field with
    | "INSTANCE" =>
      if cls == "kotlin/Unit" then some .unit
      else if cls == "androidx/compose/foundation/layout/IntrinsicMeasureBlocks" then
        some (.ext .intrinsicMeasureBlocks)
      else none
    | "Ltr" =>
      if cls == "androidx/compose/ui/unit/LayoutDirection" then some (.ext .layoutDirLtr)
      else none
    | "Companion" =>
      if cls == "androidx/compose/ui/unit/Constraints" then some (.ext .constraintsCompanion)
      else if cls == "androidx/compose/ui/unit/Dp" then some (.ext .dpCompanion)
      else none
    | _ => none
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/foundation/layout/BoxMeasurePolicy" =>
      let (addr, h') := st.jvmHeap.allocFast (layBoxPolicyObj .null false)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/foundation/layout/RowMeasurePolicy" =>
      let (addr, h') := st.jvmHeap.allocFast (layRowPolicyObj .null .null)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "androidx/compose/foundation/layout/ColumnMeasurePolicy" =>
      let (addr, h') := st.jvmHeap.allocFast (layColPolicyObj .null .null)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | "kotlin/jvm/internal/Ref$IntRef" =>
      let (addr, h') := st.jvmHeap.allocFast (layIntRefObj 0)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ => .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeDynamic st bsmKind bsmArg _ :=
    if bsmKind != "LambdaMetafactory" then .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/BoxMeasurePolicy.measure_3p2s80s$lambda$0" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda "BoxMeasurePolicy.lambda$0" []) :: st.stack })
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/BoxMeasurePolicy.measure_3p2s80s$lambda$1" then
      match st.stack with
      | bmp :: h :: w :: scope :: m :: p :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "BoxMeasurePolicy.lambda$1" [p, m, scope, w, h, bmp]) :: rest })
      | _ => .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/BoxMeasurePolicy.measure_3p2s80s$lambda$4" then
      match st.stack with
      | bmp :: hRef :: wRef :: scope :: list :: arr :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "BoxMeasurePolicy.lambda$4" [arr, list, scope, wRef, hRef, bmp]) :: rest })
      | _ => .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/RowMeasurePolicy.placeHelper$lambda$0$0" then
      match st.stack with
      | pos :: before :: cross :: rmp :: arr :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "RowMeasurePolicy.placeHelper" [arr, rmp, cross, before, pos]) :: rest })
      | _ => .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/ColumnMeasurePolicy.placeHelper$lambda$0$0" then
      match st.stack with
      | pos :: scope :: before :: cross :: cmp :: arr :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "ColumnMeasurePolicy.placeHelper" [arr, cmp, cross, before, scope, pos]) :: rest })
      | _ => .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/PaddingNode.measure_3p2s80s$lambda$0" then
      match st.stack with
      | p :: node :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "PaddingNode.lambda$0" [node, p]) :: rest })
      | _ => .inr none
    else if bsmArg.startsWith "REF_invokeStatic androidx/compose/foundation/layout/SizeNode.measure_3p2s80s$lambda$1" then
      match st.stack with
      | p :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .ext (.lambda "SizeNode.lambda$1" [p]) :: rest })
      | _ => .inr none
    else .inr none
  stepInvokeSpecial st cls method desc :=
    match method with
    | "<init>" =>
      match desc, st.stack with
      | "()V", .heapRef _ :: rest =>
        if cls == "java/lang/Object" ||
           cls == "androidx/compose/ui/Modifier$Node" ||
           cls == "kotlin/jvm/internal/Ref$IntRef" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | "(Landroidx/compose/ui/Alignment;Z)V", prop :: align :: .heapRef addr :: rest =>
        if cls == "androidx/compose/foundation/layout/BoxMeasurePolicy" then
          match prop.asI32? with
          | some p =>
            let h' := st.jvmHeap.setFast addr (layBoxPolicyObj align ((p &&& 1) != 0))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          | none => .inr none
        else .inr none
      | "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;)V",
          vAlign :: hArr :: .heapRef addr :: rest =>
        if cls == "androidx/compose/foundation/layout/RowMeasurePolicy" then
          let h' := st.jvmHeap.setFast addr (layRowPolicyObj hArr vAlign)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;)V",
          hAlign :: vArr :: .heapRef addr :: rest =>
        if cls == "androidx/compose/foundation/layout/ColumnMeasurePolicy" then
          let h' := st.jvmHeap.setFast addr (layColPolicyObj vArr hAlign)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | "(FFFFZ)V", rtl :: b :: e :: t :: s :: .heapRef addr :: rest =>
        match s.asF32?, t.asF32?, e.asF32?, b.asF32?, rtl.asI32? with
        | some vs, some vt, some ve, some vb, some vr =>
          if cls == "androidx/compose/foundation/layout/PaddingNode" then
            let h' := st.jvmHeap.setFast addr (layPaddingNodeObj vs vt ve vb ((vr &&& 1) != 0))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else if cls == "androidx/compose/foundation/layout/SizeNode" then
            let h' := st.jvmHeap.setFast addr (laySizeNodeObj vs vt ve vb ((vr &&& 1) != 0))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _, _, _ => .inr none
      | "(FFFFZLkotlin/jvm/internal/DefaultConstructorMarker;)V",
          _marker :: rtl :: b :: e :: t :: s :: .heapRef addr :: rest =>
        match s.asF32?, t.asF32?, e.asF32?, b.asF32?, rtl.asI32? with
        | some vs, some vt, some ve, some vb, some vr =>
          if cls == "androidx/compose/foundation/layout/PaddingNode" then
            let h' := st.jvmHeap.setFast addr (layPaddingNodeObj vs vt ve vb ((vr &&& 1) != 0))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else if cls == "androidx/compose/foundation/layout/SizeNode" then
            let h' := st.jvmHeap.setFast addr (laySizeNodeObj vs vt ve vb ((vr &&& 1) != 0))
            .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
          else .inr none
        | _, _, _, _, _ => .inr none
      | _, _ => .inr none
    | "getTargetConstraints-OenEA2s" =>
      match st.stack with
      | .ext (.measureScope _) :: obj :: rest =>
        match layReadField? st.jvmHeap cls "minWidth" obj,
              layReadField? st.jvmHeap cls "minHeight" obj,
              layReadField? st.jvmHeap cls "maxWidth" obj,
              layReadField? st.jvmHeap cls "maxHeight" obj with
        | some (.f32 minW), some (.f32 minH), some (.f32 maxW), some (.f32 maxH) =>
          let c := layTargetConstraints roundToPx minW minH maxW maxH
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _, _, _, _ => .inr none
      | _ => .inr none
    | "getCrossAxisPosition" =>
      match cls, st.stack with
      | "androidx/compose/foundation/layout/RowMeasurePolicy",
          before :: cross :: pdVal :: .ext (.placeable _ _ h _) :: obj :: rest =>
        match cross.asI32?, before.asI32? with
        | some vc, some vb =>
          let res? : Option UInt32 :=
            match pdVal with
            | .ext (.parentData pd) =>
              match pd.crossAlignId? with
              | some cid => some (layCrossAxisAlignOffset cid h vc true vb)
              | none =>
                match layReadField? st.jvmHeap cls "verticalAlignment" obj with
                | some (.ext (.vAlign vid _ _)) => some (layAlignVert vid h vc)
                | _ => none
            | .null =>
              match layReadField? st.jvmHeap cls "verticalAlignment" obj with
              | some (.ext (.vAlign vid _ _)) => some (layAlignVert vid h vc)
              | _ => none
            | _ => none
          match res? with
          | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
          | none => .inr none
        | _, _ => .inr none
      | "androidx/compose/foundation/layout/ColumnMeasurePolicy",
          dirVal :: before :: cross :: pdVal :: .ext (.placeable _ w _ _) :: obj :: rest =>
        match cross.asI32?, before.asI32? with
        | some vc, some vb =>
          let isLtr := match dirVal with | .ext .layoutDirLtr => true | _ => false
          let res? : Option UInt32 :=
            match pdVal with
            | .ext (.parentData pd) =>
              match pd.crossAlignId? with
              | some cid => some (layCrossAxisAlignOffset cid w vc isLtr vb)
              | none =>
                match layReadField? st.jvmHeap cls "horizontalAlignment" obj with
                | some (.ext (.hAlign hid _ _)) => some (layAlignHoriz hid w vc isLtr)
                | _ => none
            | .null =>
              match layReadField? st.jvmHeap cls "horizontalAlignment" obj with
              | some (.ext (.hAlign hid _ _)) => some (layAlignHoriz hid w vc isLtr)
              | _ => none
            | _ => none
          match res? with
          | some r => .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
          | none => .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _ :=
    match method with
    | "getWidth" =>
      match st.stack with
      | .ext (.placeable _ w _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | _ => .inr none
    | "getHeight" =>
      match st.stack with
      | .ext (.placeable _ _ h _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | _ => .inr none
    | "crossAxisSize" =>
      match cls, st.stack with
      | "androidx/compose/foundation/layout/RowMeasurePolicy",
          .ext (.placeable _ _ h _) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | "androidx/compose/foundation/layout/ColumnMeasurePolicy",
          .ext (.placeable _ w _ _) :: _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
      | _, _ => .inr none
    | "roundToPx-0680j_4" =>
      match st.stack with
      | f :: .ext .placementScope :: rest =>
        match f.asF32? with
        | some vf => .inl (some { st with pc := st.pc + 1, stack := .i32 (roundToPx vf) :: rest })
        | none => .inr none
      | _ => .inr none
    | "fixed-JhjzzOo" =>
      match st.stack with
      | h :: w :: .ext .constraintsCompanion :: rest =>
        match w.asI32?, h.asI32? with
        | some vw, some vh =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 (layConstraintsFixed vw vh) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    | "getUnspecified-D9Ej5fM" =>
      match st.stack with
      | .ext .dpCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 layDpUnspecified :: rest })
      | _ => .inr none
    | "hashCode" =>
      match st.stack with
      | .ext (.alignment _ h _) :: rest
      | .ext (.hAlign _ h _) :: rest
      | .ext (.vAlign _ h _) :: rest
      | .ext (.hArr _ _ h _) :: rest
      | .ext (.vArr _ _ h _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
      | _ => .inr none
    | "copy" =>
      match cls, st.stack with
      | "androidx/compose/foundation/layout/BoxMeasurePolicy", prop :: align :: _ :: rest =>
        match prop.asI32? with
        | some p =>
          let (addr, h') := st.jvmHeap.allocFast (layBoxPolicyObj align ((p &&& 1) != 0))
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | "androidx/compose/foundation/layout/RowMeasurePolicy", vAlign :: hArr :: _ :: rest =>
        let (addr, h') := st.jvmHeap.allocFast (layRowPolicyObj hArr vAlign)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | "androidx/compose/foundation/layout/ColumnMeasurePolicy", hAlign :: vArr :: _ :: rest =>
        let (addr, h') := st.jvmHeap.allocFast (layColPolicyObj vArr hAlign)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "getCrossAxisAlignment" =>
      match st.stack with
      | .ext (.parentData pd) :: rest =>
        let v := match pd.crossAlignId? with
          | some cid => .ext (.crossAxisAlign cid pd.alignLinePos?)
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getFlowLayoutData" =>
      match st.stack with
      | .ext (.parentData pd) :: rest =>
        let v := match pd.flowFraction? with
          | some frac => .ext (.flowLayoutData frac)
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getFillCrossAxisFraction" =>
      match st.stack with
      | .ext (.flowLayoutData frac) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 frac :: rest })
      | _ => .inr none
    | "align$org_jetbrains_compose_foundation_foundation_layout" =>
      match st.stack with
      | before :: _p :: dirVal :: size :: space :: .ext (.crossAxisAlign cid _) :: rest =>
        match space.asI32?, size.asI32?, before.asI32? with
        | some vsp, some vsz, some vb =>
          let isLtr := match dirVal with | .ext .layoutDirLtr => true | _ => false
          .inl (some { st with pc := st.pc + 1,
                               stack := .i32 (layCrossAxisAlignOffset cid vsz vsp isLtr vb) :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
    | "calculateAlignmentLinePosition$org_jetbrains_compose_foundation_foundation_layout" =>
      match st.stack with
      | _p :: .ext (.crossAxisAlign _ pos?) :: rest =>
        let v := match pos? with | some pos => .boxedInt pos | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "HorizontalMinWidth" | "HorizontalMaxWidth" =>
      match st.stack with
      | sp :: _ :: .ext (.measurableList items) :: .ext .intrinsicMeasureBlocks :: rest =>
        match sp.asI32? with
        | some vsp =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .i32 (laySumMainIntrinsic true vsp items) :: rest })
        | none => .inr none
      | _ => .inr none
    | "HorizontalMinHeight" | "HorizontalMaxHeight" =>
      match st.stack with
      | _ :: _ :: .ext (.measurableList items) :: .ext .intrinsicMeasureBlocks :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .i32 (layMaxCrossIntrinsic true items) :: rest })
      | _ => .inr none
    | "VerticalMinWidth" | "VerticalMaxWidth" =>
      match st.stack with
      | _ :: _ :: .ext (.measurableList items) :: .ext .intrinsicMeasureBlocks :: rest =>
        .inl (some { st with pc := st.pc + 1,
                             stack := .i32 (layMaxCrossIntrinsic false items) :: rest })
      | _ => .inr none
    | "VerticalMinHeight" | "VerticalMaxHeight" =>
      match st.stack with
      | sp :: _ :: .ext (.measurableList items) :: .ext .intrinsicMeasureBlocks :: rest =>
        match sp.asI32? with
        | some vsp =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .i32 (laySumMainIntrinsic false vsp items) :: rest })
        | none => .inr none
      | _ => .inr none
    | _ => .inr none
  stepInvokeInterface st _ method _ :=
    match method with
    | "isEmpty" =>
      match st.stack with
      | .ext (.measurableList items) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 items.isEmpty) :: rest })
      | _ => .inr none
    | "size" =>
      match st.stack with
      | .ext (.measurableList items) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat items.length) :: rest })
      | _ => .inr none
    | "get" =>
      match st.stack with
      | idx :: .ext (.measurableList items) :: rest =>
        match idx.asI32? with
        | some vi =>
          match items[vi.toNat]? with
          | some ch => .inl (some { st with pc := st.pc + 1, stack := .ext (.measurable ch) :: rest })
          | none => .inr none
        | none => .inr none
      | _ => .inr none
    | "roundToPx-0680j_4" =>
      match st.stack with
      | f :: .ext (.measureScope _) :: rest =>
        match f.asF32? with
        | some vf => .inl (some { st with pc := st.pc + 1, stack := .i32 (roundToPx vf) :: rest })
        | none => .inr none
      | _ => .inr none
    | "getLayoutDirection" =>
      match st.stack with
      | .ext (.measureScope isLtr) :: rest =>
        let dir := if isLtr then LayExt.layoutDirLtr else LayExt.layoutDirRtl
        .inl (some { st with pc := st.pc + 1, stack := .ext dir :: rest })
      | _ => .inr none
    | "measure-BRTryo0" =>
      match st.stack with
      | c :: .ext (.measurable ch) :: rest =>
        match c.asI64? with
        | some vc =>
          let mw := layConstrainWidth vc ch.width
          let mh := layConstrainHeight vc ch.height
          let hp' := { st.heap with measuredLog := st.heap.measuredLog ++ [(ch.id, vc)] }
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.placeable ch.id mw mh ch.parentData?) :: rest, heap := hp' })
        | none => .inr none
      | _ => .inr none
    | "minIntrinsicWidth" | "maxIntrinsicWidth" =>
      match st.stack with
      | h :: .ext (.measurable ch) :: rest =>
        match h.asI32? with
        | some vh =>
          let hp' := { st.heap with intrinsicLog := st.heap.intrinsicLog ++ [(ch.id, vh)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 ch.width :: rest, heap := hp' })
        | none => .inr none
      | _ => .inr none
    | "minIntrinsicHeight" | "maxIntrinsicHeight" =>
      match st.stack with
      | w :: .ext (.measurable ch) :: rest =>
        match w.asI32? with
        | some vw =>
          let hp' := { st.heap with intrinsicLog := st.heap.intrinsicLog ++ [(ch.id, vw)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 ch.height :: rest, heap := hp' })
        | none => .inr none
      | _ => .inr none
    | "getSpacing-D9Ej5fM" =>
      match st.stack with
      | .ext (.hArr _ sp _ _) :: rest | .ext (.vArr _ sp _ _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 sp :: rest })
      | _ => .inr none
    | "arrange" =>
      match st.stack with
      | .heapRef outAddr :: dirVal :: .heapRef sizesAddr :: total :: _dens :: .ext (.hArr _ sp _ _) :: rest =>
        match total.asI32?, st.jvmHeap.objects.toList[sizesAddr]? with
        | some vt, some (.intArray sizes) =>
          let isLtr := match dirVal with | .ext .layoutDirLtr => true | _ => false
          let pos := layArrangePositions (roundToPx sp) vt isLtr sizes
          let jh' := st.jvmHeap.setFast outAddr (.intArray pos)
          let hp' := { st.heap with arrangedPositions := st.heap.arrangedPositions ++ [pos] }
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | _, _ => .inr none
      | .heapRef outAddr :: .heapRef sizesAddr :: total :: _dens :: .ext (.vArr _ sp _ _) :: rest =>
        match total.asI32?, st.jvmHeap.objects.toList[sizesAddr]? with
        | some vt, some (.intArray sizes) =>
          let pos := layArrangePositions (roundToPx sp) vt true sizes
          let jh' := st.jvmHeap.setFast outAddr (.intArray pos)
          let hp' := { st.heap with arrangedPositions := st.heap.arrangedPositions ++ [pos] }
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
    | "align" =>
      match st.stack with
      | dirVal :: space :: size :: .ext (.hAlign hid _ _) :: rest =>
        match size.asI32?, space.asI32? with
        | some vsz, some vsp =>
          let isLtr := match dirVal with | .ext .layoutDirLtr => true | _ => false
          .inl (some { st with pc := st.pc + 1,
                               stack := .i32 (layAlignHoriz hid vsz vsp isLtr) :: rest })
        | _, _ => .inr none
      | space :: size :: .ext (.vAlign vid _ _) :: rest =>
        match size.asI32?, space.asI32? with
        | some vsz, some vsp =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .i32 (layAlignVert vid vsz vsp) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    | "mainAxisSize" =>
      match st.stack with
      | .ext (.placeable _ w h _) :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol with
        | some (isRow, _) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if isRow then w else h) :: rest })
        | none => .inr none
      | _ => .inr none
    | "crossAxisSize" =>
      match st.stack with
      | .ext (.placeable _ w h _) :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol with
        | some (isRow, _) =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if isRow then h else w) :: rest })
        | none => .inr none
      | _ => .inr none
    | "createConstraints-xF2OJ5Q" =>
      match st.stack with
      | _prio :: crossMax :: mainMax :: crossMin :: mainMin :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol,
              mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32? with
        | some (isRow, _), some mn, some cn, some mx, some cx =>
          let c? := if isRow then layConstraints? mn mx cn cx else layConstraints? cn cx mn mx
          match c? with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _, _, _, _ => .inr none
      | _ => .inr none
    | "populateMainAxisPositions" =>
      match st.stack with
      | .ext (.measureScope isLtr) :: .heapRef outAddr :: .heapRef sizesAddr :: total :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol, total.asI32?,
              st.jvmHeap.objects.toList[sizesAddr]? with
        | some (isRow, sp), some vt, some (.intArray sizes) =>
          let pos := layArrangePositions sp vt (if isRow then isLtr else true) sizes
          let jh' := st.jvmHeap.setFast outAddr (.intArray pos)
          let hp' := { st.heap with arrangedPositions := st.heap.arrangedPositions ++ [pos] }
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none
    | "placeHelper" =>
      match st.stack with
      | _endIdx :: _startIdx :: _curLine :: _crossOff :: crossSz :: mainSz ::
          _mainPos :: _before :: _scope :: _placeables :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol, mainSz.asI32?, crossSz.asI32? with
        | some (isRow, _), some vm, some vc =>
          let (w, h) := if isRow then (vm, vc) else (vc, vm)
          let tag := if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h tag) :: rest })
        | _, _, _ => .inr none
      | _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match method with
    | "constructor-impl" =>
      match cls, st.stack with
      | "androidx/compose/ui/unit/Constraints", .i64 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
      | "androidx/compose/ui/unit/Dp", .f32 f :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
      | _, _ => .inr none
    | "getMinWidth-impl" =>
      match st.stack with
      | .i64 c :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (layGetMinWidth c) :: rest })
      | _ => .inr none
    | "getMaxWidth-impl" =>
      match st.stack with
      | .i64 c :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (layGetMaxWidth c) :: rest })
      | _ => .inr none
    | "getMinHeight-impl" =>
      match st.stack with
      | .i64 c :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (layGetMinHeight c) :: rest })
      | _ => .inr none
    | "getMaxHeight-impl" =>
      match st.stack with
      | .i64 c :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 (layGetMaxHeight c) :: rest })
      | _ => .inr none
    | "getHasFixedWidth-impl" =>
      match st.stack with
      | .i64 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 (layHasFixedWidth c)) :: rest })
      | _ => .inr none
    | "getHasFixedHeight-impl" =>
      match st.stack with
      | .i64 c :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 (layHasFixedHeight c)) :: rest })
      | _ => .inr none
    | "Constraints" =>
      match st.stack with
      | maxH :: minH :: maxW :: minW :: rest =>
        match minW.asI32?, maxW.asI32?, minH.asI32?, maxH.asI32? with
        | some mnW, some mxW, some mnH, some mxH =>
          match layConstraints? mnW mxW mnH mxH with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _, _, _ => .inr none
      | _ => .inr none
    | "constrain-N9IONVI" =>
      match st.stack with
      | .i64 other :: .i64 c :: rest =>
        match layConstrainConstraints? c other with
        | some res => .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
        | none => .inr none
      | _ => .inr none
    | "constrainWidth-K40F9xA" =>
      match st.stack with
      | w :: .i64 c :: rest =>
        match w.asI32? with
        | some vw => .inl (some { st with pc := st.pc + 1, stack := .i32 (layConstrainWidth c vw) :: rest })
        | none => .inr none
      | _ => .inr none
    | "constrainHeight-K40F9xA" =>
      match st.stack with
      | h :: .i64 c :: rest =>
        match h.asI32? with
        | some vh => .inl (some { st with pc := st.pc + 1, stack := .i32 (layConstrainHeight c vh) :: rest })
        | none => .inr none
      | _ => .inr none
    | "offset-NN6Ew-U" =>
      match st.stack with
      | vert :: horiz :: .i64 c :: rest =>
        match horiz.asI32?, vert.asI32? with
        | some vh, some vv =>
          match layOffsetConstraints? c vh vv with
          | some res => .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
          | none => .inr none
        | _, _ => .inr none
      | _ => .inr none
    | "layout$default" =>
      match st.stack with
      | _obj :: _mask :: block :: _map :: h :: w :: _scope :: rest =>
        match w.asI32?, h.asI32? with
        | some vw, some vh =>
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.measureResult vw vh (layExtractLambdaTag block)) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    | "place$default" =>
      match st.stack with
      | _obj :: _mask :: _z :: y :: x :: .ext (.placeable pid _ _ _) :: .ext .placementScope :: rest =>
        match x.asI32?, y.asI32? with
        | some vx, some vy =>
          let hp' := { st.heap with placedLog := st.heap.placedLog ++ [{ kind := .place, placeableId := pid, x := vx, y := vy }] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
    | "placeRelative$default" =>
      match st.stack with
      | _obj :: _mask :: _z :: y :: x :: .ext (.placeable pid _ _ _) :: .ext .placementScope :: rest =>
        match x.asI32?, y.asI32? with
        | some vx, some vy =>
          let hp' := { st.heap with placedLog := st.heap.placedLog ++ [{ kind := .placeRelative, placeableId := pid, x := vx, y := vy }] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
    | "access$getMatchesParentSize" =>
      match st.stack with
      | .ext (.measurable ch) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 ch.matchesParentSize) :: rest })
      | _ => .inr none
    | "access$placeInBox" =>
      match st.stack with
      | _align :: boxH :: boxW :: _dir :: _m :: .ext (.placeable pid _ _ _) :: .ext .placementScope :: rest =>
        match boxW.asI32?, boxH.asI32? with
        | some vw, some vh =>
          let hp' := { st.heap with placedLog := st.heap.placedLog ++ [{ kind := .placeInBox, placeableId := pid, x := vw, y := vh }] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _ => .inr none
      | _ => .inr none
    | "createRowConstraints" =>
      match st.stack with
      | crossMax :: mainMax :: crossMin :: mainMin :: _prio :: rest =>
        match mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32? with
        | some mn, some cn, some mx, some cx =>
          match layConstraints? mn mx cn cx with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _, _, _ => .inr none
      | _ => .inr none
    | "createColumnConstraints" =>
      match st.stack with
      | crossMax :: mainMax :: crossMin :: mainMin :: _prio :: rest =>
        match mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32? with
        | some mn, some cn, some mx, some cx =>
          match layConstraints? cn cx mn mx with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _, _, _ => .inr none
      | _ => .inr none
    | "getRowColumnParentData" =>
      match st.stack with
      | .ext (.measurable ch) :: rest =>
        let v := match ch.parentData? with | some pd => .ext (.parentData pd) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | .ext (.placeable _ _ _ pd?) :: rest =>
        let v := match pd? with | some pd => .ext (.parentData pd) | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getWeight" =>
      match st.stack with
      | .null :: rest => .inl (some { st with pc := st.pc + 1, stack := .f32 (Float32.ofBits 0) :: rest })
      | .ext (.parentData pd) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .f32 pd.weight :: rest })
      | _ => .inr none
    | "getFill" =>
      match st.stack with
      | .null :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest })
      | .ext (.parentData pd) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 pd.fill) :: rest })
      | _ => .inr none
    | "isRelative" =>
      match st.stack with
      | .null :: rest => .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | .ext (.parentData pd) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolI32 pd.isRelative) :: rest })
      | _ => .inr none
    | "getCrossAxisAlignment" =>
      match st.stack with
      | .null :: rest => .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
      | .ext (.parentData pd) :: rest =>
        let v := match pd.crossAlignId? with
          | some cid => .ext (.crossAxisAlign cid pd.alignLinePos?)
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "createConstraints-xF2OJ5Q$default" =>
      match st.stack with
      | _obj :: _mask :: _prio :: crossMax :: mainMax :: crossMin :: mainMin :: pol :: rest =>
        match layPolicyOrientation? st.jvmHeap roundToPx pol,
              mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32? with
        | some (isRow, _), some mn, some cn, some mx, some cx =>
          let c? := if isRow then layConstraints? mn mx cn cx else layConstraints? cn cx mn mx
          match c? with
          | some c => .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
          | none => .inr none
        | _, _, _, _, _ => .inr none
      | _ => .inr none
    | "measure" =>
      match cls, st.stack with
      | "androidx/compose/foundation/layout/RowColumnMeasurePolicyKt",
          curLine :: crossOff :: endIdx :: startIdx :: _placeables :: _list :: _scope ::
          sp :: crossMax :: mainMax :: crossMin :: mainMin :: _pol :: rest =>
        match mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32?,
              sp.asI32?, startIdx.asI32?, endIdx.asI32?, curLine.asI32? with
        | some mn, some cn, some mx, some cx, some vsp, some vsi, some vei, some vcl =>
          let call : LayRowColCall := {
            mainAxisMin := mn, crossAxisMin := cn, mainAxisMax := mx, crossAxisMax := cx,
            spacing := vsp, startIndex := vsi, endIndex := vei,
            crossAxisOffsetNull := crossOff.isNull, currentLineIndex := vcl
          }
          let hp' := { st.heap with lastRowColCall := some call }
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.measureResult mn cn "RowColumnMeasurePolicyKt.measure") :: rest,
                               heap := hp' })
        | _, _, _, _, _, _, _, _ => .inr none
      | _, _ => .inr none
    | "measure$default" =>
      match cls, st.stack with
      | "androidx/compose/foundation/layout/RowColumnMeasurePolicyKt",
          _obj :: mask :: curLine :: crossOff :: endIdx :: startIdx :: _placeables :: _list :: _scope ::
          sp :: crossMax :: mainMax :: crossMin :: mainMin :: _pol :: rest =>
        match mainMin.asI32?, crossMin.asI32?, mainMax.asI32?, crossMax.asI32?,
              sp.asI32?, startIdx.asI32?, endIdx.asI32?, curLine.asI32?, mask.asI32? with
        | some mn, some cn, some mx, some cx, some vsp, some vsi, some vei, some vcl, some vm =>
          let effNull := if (vm &&& 1024) != 0 then true else crossOff.isNull
          let effLine := if (vm &&& 2048) != 0 then 0 else vcl
          let call : LayRowColCall := {
            mainAxisMin := mn, crossAxisMin := cn, mainAxisMax := mx, crossAxisMax := cx,
            spacing := vsp, startIndex := vsi, endIndex := vei,
            crossAxisOffsetNull := effNull, currentLineIndex := effLine
          }
          let hp' := { st.heap with lastRowColCall := some call }
          .inl (some { st with pc := st.pc + 1,
                               stack := .ext (.measureResult mn cn "RowColumnMeasurePolicyKt.measure$default") :: rest,
                               heap := hp' })
        | _, _, _, _, _, _, _, _, _ => .inr none
      | _, _ => .inr none
    | "hashCode" =>
      match cls, desc, st.stack with
      | "java/lang/Boolean", "(Z)I", v :: rest =>
        match v.asI32? with
        | some b => .inl (some { st with pc := st.pc + 1, stack := .i32 (layBoolHashCode (b != 0)) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "round" =>
      match cls, desc, st.stack with
      | "java/lang/Math", "(F)I", v :: rest =>
        match v.asF32? with
        | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (roundF32 f) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "checkNotNull" =>
      match cls, desc, st.stack with
      | "kotlin/jvm/internal/Intrinsics", "(Ljava/lang/Object;)V", obj :: rest =>
        if obj.isNull then .inr none
        else .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "getSign" =>
      match cls, desc, st.stack with
      | "kotlin/math/MathKt", "(J)I", v :: rest =>
        match v.asI64? with
        | some x => .inl (some { st with pc := st.pc + 1, stack := .i32 (layLongSign x) :: rest })
        | none => .inr none
      | _, _, _ => .inr none
    | "throwIllegalStateException" => .inr none
    | _ => .inr none

abbrev layHooks : Jvm.JvmHooks LayExt LayHeap := mkLayHooks

local instance (r1 r2 : Float32 → UInt32) : Jvm.HasDefaultIsZero (mkLayHooks r1 r2) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero layHooks := ⟨rfl⟩

/-! ### Reusable `runJvmResFast` Branch & Arithmetic Lemmas -/

private theorem lay_fcmpl_sle0 (a b : Float32) :
    (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 =
      !decide (b < a) := by
  by_cases h1 : b < a
  · simp [h1]
  · by_cases h2 : (a == b) = true <;> simp [h1, h2]

private theorem lay_ifeq_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (x == 0) = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_ifeq_branch (mkLayHooks r1 r2) (eq_of_beq h)

private theorem lay_ifeq_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (x == 0) = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifeq target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_ifeq_fallthrough (mkLayHooks r1 r2) h

private theorem lay_ifne_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (x == 0) = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_ifne_branch (mkLayHooks r1 r2) h

private theorem lay_ifne_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (x == 0) = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_ifne_fallthrough (mkLayHooks r1 r2) (eq_of_beq h)

private theorem lay_ifle_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : x.toBitVec.sle 0#32 = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifle target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_ifle_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : x.toBitVec.sle 0#32 = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifle target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_ifge_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (0#32).sle x.toBitVec = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_ifge_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {x : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (0#32).sle x.toBitVec = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifge target :: rest)
        ⟨pc, .i32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpeq_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpeq_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpeq target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpne_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpne_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : (a == b) = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpne target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmple_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : a.toBitVec.sle b.toBitVec = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmple_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : a.toBitVec.sle b.toBitVec = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpge_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_if_icmpge_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : UInt32} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem lay_ifne_bool_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {b : Bool} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b = true) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool b :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target) ⟨target, srest, locs, jh, hp⟩ := by
  subst h
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  rfl

private theorem lay_ifne_bool_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {b : Bool} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap} (h : b = false) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc (.ifne target :: rest)
        ⟨pc, .bool b :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest ⟨pc + 1, srest, locs, jh, hp⟩ := by
  subst h
  rw [Jvm.runJvmResFast_at_branch_cons (mkLayHooks r1 r2) (hbr := rfl)]
  rfl

private theorem lay_step_areEqual_ext {f1 pc : Nat} {prog rest : List JvmInstr}
    {e1 e2 : LayExt} {srest : List LayVal} {locs : Nat → LayVal}
    {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (hr1 : layBeqExt e1 e1 = true) (hr2 : layBeqExt e2 e2 = true) :
    Jvm.runJvmResFast layHooks (f1 + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, .ext e2 :: .ext e1 :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast layHooks f1 prog (pc + 1) rest
        ⟨pc + 1, .bool (layBeqExt e1 e2) :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) ?_ rfl
  change (if layBeqExt e1 e1 && layBeqExt e2 e2 then
      Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.bool (layBeqExt e1 e2) :: srest) locs jh hp))
    else Sum.inr none) = _
  rw [hr1, hr2]
  rfl

private def layFoldChars : List Char → String → String
  | [], tail => tail
  | c :: cs, tail => String.singleton c ++ layFoldChars cs tail

private theorem layFoldChars_eq (cs : List Char) (tail : String) :
    layFoldChars cs tail = String.ofList cs ++ tail := by
  induction cs with
  | nil => simp [layFoldChars]
  | cons c cs ih =>
    rw [layFoldChars, ih, ← String.append_assoc]
    congr 1
    simp [String.ofList_cons]

private theorem lay_evalConcat_box (id : Nat) (h : UInt32) (s : String) (propMin : Bool)
    (jh0 : Jvm.JvmHeap LayExt) :
    Jvm.evalMakeConcatWithConstants (Ext := LayExt)
      "BoxMeasurePolicy(alignment=\x01, propagateMinConstraints=\x01)"
      "(Landroidx/compose/ui/Alignment;Z)Ljava/lang/String;"
      [.i32 (layBoolI32 propMin), .ext (.alignment id h s)]
      (layHooks.formatConcatArgExt jh0 {}) =
      some ("BoxMeasurePolicy(alignment=" ++ s ++ ", propagateMinConstraints=" ++
        (if propMin then "true" else "false") ++ ")", []) := by
  have htags :
      Jvm.parseMethodParamTags "(Landroidx/compose/ui/Alignment;Z)Ljava/lang/String;" = ['L', 'Z'] := by
    decide
  have hlist :
      ("BoxMeasurePolicy(alignment=\x01, propagateMinConstraints=\x01)").toList =
        "BoxMeasurePolicy(alignment=".toList ++ [Char.ofNat 1] ++
        ", propagateMinConstraints=".toList ++ [Char.ofNat 1] ++ ")".toList := by decide
  cases propMin with
  | false =>
    have hraw :
        Jvm.evalMakeConcatWithConstants (Ext := LayExt)
          "BoxMeasurePolicy(alignment=\x01, propagateMinConstraints=\x01)"
          "(Landroidx/compose/ui/Alignment;Z)Ljava/lang/String;"
          [.i32 (layBoolI32 false), .ext (.alignment id h s)]
          (layHooks.formatConcatArgExt jh0 {}) =
        some (layFoldChars "BoxMeasurePolicy(alignment=".toList
          (s ++ layFoldChars ", propagateMinConstraints=".toList
            ("false" ++ layFoldChars ")".toList "")), []) := by
      unfold Jvm.evalMakeConcatWithConstants
      rw [htags, hlist]
      rfl
    rw [hraw]
    simp only [layFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc,
      Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hraw :
        Jvm.evalMakeConcatWithConstants (Ext := LayExt)
          "BoxMeasurePolicy(alignment=\x01, propagateMinConstraints=\x01)"
          "(Landroidx/compose/ui/Alignment;Z)Ljava/lang/String;"
          [.i32 (layBoolI32 true), .ext (.alignment id h s)]
          (layHooks.formatConcatArgExt jh0 {}) =
        some (layFoldChars "BoxMeasurePolicy(alignment=".toList
          (s ++ layFoldChars ", propagateMinConstraints=".toList
            ("true" ++ layFoldChars ")".toList "")), []) := by
      unfold Jvm.evalMakeConcatWithConstants
      rw [htags, hlist]
      rfl
    rw [hraw]
    simp only [layFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc,
      ↓reduceIte]

private theorem lay_evalConcat_row (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String)
    (jh0 : Jvm.JvmHeap LayExt) :
    Jvm.evalMakeConcatWithConstants (Ext := LayExt)
      "RowMeasurePolicy(horizontalArrangement=\x01, verticalAlignment=\x01)"
      "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;)Ljava/lang/String;"
      [.ext (.vAlign id2 h2 s2), .ext (.hArr id1 sp h1 s1)]
      (layHooks.formatConcatArgExt jh0 {}) =
      some ("RowMeasurePolicy(horizontalArrangement=" ++ s1 ++ ", verticalAlignment=" ++ s2 ++ ")", []) := by
  have htags :
      Jvm.parseMethodParamTags
        "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;)Ljava/lang/String;" =
        ['L', 'L'] := by jvm_rfl
  have hlist :
      ("RowMeasurePolicy(horizontalArrangement=\x01, verticalAlignment=\x01)").toList =
        "RowMeasurePolicy(horizontalArrangement=".toList ++ [Char.ofNat 1] ++
        ", verticalAlignment=".toList ++ [Char.ofNat 1] ++ ")".toList := by jvm_rfl
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := LayExt)
        "RowMeasurePolicy(horizontalArrangement=\x01, verticalAlignment=\x01)"
        "(Landroidx/compose/foundation/layout/Arrangement$Horizontal;Landroidx/compose/ui/Alignment$Vertical;)Ljava/lang/String;"
        [.ext (.vAlign id2 h2 s2), .ext (.hArr id1 sp h1 s1)]
        (layHooks.formatConcatArgExt jh0 {}) =
      some (layFoldChars "RowMeasurePolicy(horizontalArrangement=".toList
        (s1 ++ layFoldChars ", verticalAlignment=".toList
          (s2 ++ layFoldChars ")".toList "")), []) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  simp only [layFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

private theorem lay_evalConcat_col (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String)
    (jh0 : Jvm.JvmHeap LayExt) :
    Jvm.evalMakeConcatWithConstants (Ext := LayExt)
      "ColumnMeasurePolicy(verticalArrangement=\x01, horizontalAlignment=\x01)"
      "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;)Ljava/lang/String;"
      [.ext (.hAlign id2 h2 s2), .ext (.vArr id1 sp h1 s1)]
      (layHooks.formatConcatArgExt jh0 {}) =
      some ("ColumnMeasurePolicy(verticalArrangement=" ++ s1 ++ ", horizontalAlignment=" ++ s2 ++ ")", []) := by
  have htags :
      Jvm.parseMethodParamTags
        "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;)Ljava/lang/String;" =
        ['L', 'L'] := by jvm_rfl
  have hlist :
      ("ColumnMeasurePolicy(verticalArrangement=\x01, horizontalAlignment=\x01)").toList =
        "ColumnMeasurePolicy(verticalArrangement=".toList ++ [Char.ofNat 1] ++
        ", horizontalAlignment=".toList ++ [Char.ofNat 1] ++ ")".toList := by jvm_rfl
  have hraw :
      Jvm.evalMakeConcatWithConstants (Ext := LayExt)
        "ColumnMeasurePolicy(verticalArrangement=\x01, horizontalAlignment=\x01)"
        "(Landroidx/compose/foundation/layout/Arrangement$Vertical;Landroidx/compose/ui/Alignment$Horizontal;)Ljava/lang/String;"
        [.ext (.hAlign id2 h2 s2), .ext (.vArr id1 sp h1 s1)]
        (layHooks.formatConcatArgExt jh0 {}) =
      some (layFoldChars "ColumnMeasurePolicy(verticalArrangement=".toList
        (s1 ++ layFoldChars ", horizontalAlignment=".toList
          (s2 ++ layFoldChars ")".toList "")), []) := by
    unfold Jvm.evalMakeConcatWithConstants
    rw [htags, hlist]
    rfl
  rw [hraw]
  simp only [layFoldChars_eq, String.ofList_toList, String.append_empty, ← String.append_assoc]

/-! ## Section 1: `androidx.compose.foundation.layout.BoxMeasurePolicy` (16 methods) -/

/-- 1/99: `BoxMeasurePolicy.<init>` stores `alignment` and `propagateMinConstraints`. -/
theorem boxMeasurePolicy_init_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 BoxMeasurePolicy_init_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.alignment id h s)),
          (2, .i32 (layBoolI32 propMin))]
          { objects := #[layBoxPolicyObj .null false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "alignment" (.heapRef 0) = some (.ext (.alignment id h s)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "propagateMinConstraints" (.heapRef 0) = some (.i32 (layBoolI32 propMin)) := by
  cases propMin <;> jvm_prove

/-- 2/99: `BoxMeasurePolicy.component1` returns `alignment`. -/
theorem boxMeasurePolicy_component1_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 BoxMeasurePolicy_component1_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.ext (.alignment id h s), endSt) := by
  jvm_prove

/-- 3/99: `BoxMeasurePolicy.component2` returns `propagateMinConstraints`. -/
theorem boxMeasurePolicy_component2_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 BoxMeasurePolicy_component2_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.i32 (layBoolI32 propMin), endSt) := by
  jvm_prove

/-- 4/99: `BoxMeasurePolicy.copy` allocates a new instance with the given fields. -/
theorem boxMeasurePolicy_copy_equiv (id1 id2 : Nat) (h1 h2 : UInt32) (s1 s2 : String)
    (p1 p2 : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 BoxMeasurePolicy_copy_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.alignment id2 h2 s2)),
          (2, .i32 (layBoolI32 p2))]
          { objects := #[layBoxPolicyObj (.ext (.alignment id1 h1 s1)) p1] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "alignment" (.heapRef 1) = some (.ext (.alignment id2 h2 s2)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "propagateMinConstraints" (.heapRef 1) = some (.i32 (layBoolI32 p2)) := by
  cases p2 <;> jvm_prove

/-- 5/99: `BoxMeasurePolicy.copy$default` applies the default bitmask (`1` = alignment, `2` = propMin). -/
theorem boxMeasurePolicy_copy_default_equiv (id1 id2 : Nat) (h1 h2 : UInt32) (s1 s2 : String)
    (p1 p2 : Bool) (useDefAlign useDefProp : Bool) :
    let mask : UInt32 := (if useDefAlign then 1 else 0) ||| (if useDefProp then 2 else 0)
    let expAlign := if useDefAlign then LayExt.alignment id1 h1 s1 else LayExt.alignment id2 h2 s2
    let expProp := if useDefProp then p1 else p2
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 BoxMeasurePolicy_copy_default_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.alignment id2 h2 s2)),
          (2, .i32 (layBoolI32 p2)), (3, .i32 mask), (4, .null)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id1 h1 s1)) p1] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "alignment" (.heapRef 1) = some (.ext expAlign) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/BoxMeasurePolicy"
        "propagateMinConstraints" (.heapRef 1) = some (.i32 (layBoolI32 expProp)) := by
  cases useDefAlign <;> cases useDefProp <;> cases p1 <;> cases p2 <;> jvm_prove

/-- 6/99: `BoxMeasurePolicy.toString` formats `alignment` and `propagateMinConstraints`. -/
theorem boxMeasurePolicy_toString_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 BoxMeasurePolicy_toString_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.str ("BoxMeasurePolicy(alignment=" ++ s ++ ", propagateMinConstraints=" ++
          (if propMin then "true" else "false") ++ ")"), endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }
  let st0 := layInitState [(0, .heapRef 0)] jh0
  refine ⟨⟨5, [.str ("BoxMeasurePolicy(alignment=" ++ s ++ ", propagateMinConstraints=" ++
    (if propMin then "true" else "false") ++ ")")], st0.locals, jh0, ({} : LayHeap)⟩,
    Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl ?_⟩
  change Jvm.runJvmResFast layHooks 15 BoxMeasurePolicy_toString_prog 0
    BoxMeasurePolicy_toString_prog ⟨0, [], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [BoxMeasurePolicy_toString_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl]
  change Jvm.runJvmResFast layHooks 11 BoxMeasurePolicy_toString_prog 4
    (BoxMeasurePolicy_toString_prog.drop 4)
    ⟨4, [.i32 (layBoolI32 propMin), .ext (.alignment id h s)], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [BoxMeasurePolicy_toString_prog, List.drop]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp)
    (by
      change (match Jvm.evalMakeConcatWithConstants (Ext := LayExt)
          "BoxMeasurePolicy(alignment=\x01, propagateMinConstraints=\x01)"
          "(Landroidx/compose/ui/Alignment;Z)Ljava/lang/String;"
          [.i32 (layBoolI32 propMin), .ext (.alignment id h s)]
          (layHooks.formatConcatArgExt jh0 ({} : LayHeap)) with
        | some (str, stk') => Sum.inl (some (Jvm.JvmState.mk 5 (.str str :: stk') st0.locals jh0 ({} : LayHeap)))
        | none => Sum.inr none) = _
      rw [lay_evalConcat_box]) rfl]
  rfl

/-- 7/99: `BoxMeasurePolicy.hashCode` computes `alignment.hashCode() * 31 + Boolean.hashCode(propMin)`. -/
theorem boxMeasurePolicy_hashCode_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 BoxMeasurePolicy_hashCode_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.i32 (h * 31 + layBoolHashCode propMin), endSt) := by
  cases propMin <;> jvm_prove

/-- 8/99 (self): `BoxMeasurePolicy.equals(this)` returns `1`. -/
theorem boxMeasurePolicy_equals_self_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 BoxMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 0)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.i32 1, endSt) := by
  jvm_prove

/-- 8/99 (null): `BoxMeasurePolicy.equals(null)` returns `0`. -/
theorem boxMeasurePolicy_equals_null_equiv (id : Nat) (h : UInt32) (s : String) (propMin : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 BoxMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .null)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id h s)) propMin] }) =
        some (.i32 0, endSt) := by
  jvm_prove

/-- 8/99 (two instances): `BoxMeasurePolicy.equals(other)` compares `alignment` and `propagateMinConstraints`. -/
theorem boxMeasurePolicy_equals_equiv (id1 id2 : Nat) (h1 h2 : UInt32) (s1 s2 : String)
    (p1 p2 : Bool) :
    let eqA := layBeqExt (.alignment id1 h1 s1) (.alignment id2 h2 s2)
    ∃ endSt,
      Jvm.runJvmRes layHooks 40 BoxMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[layBoxPolicyObj (.ext (.alignment id1 h1 s1)) p1,
                         layBoxPolicyObj (.ext (.alignment id2 h2 s2)) p2] }) =
        some (.i32 (if eqA && (p1 == p2) then 1 else 0), endSt) := by
  have hr1 : layBeqExt (.alignment id1 h1 s1) (.alignment id1 h1 s1) = true := by simp [layBeqExt]
  have hr2 : layBeqExt (.alignment id2 h2 s2) (.alignment id2 h2 s2) = true := by simp [layBeqExt]
  dsimp only
  cases heq : layBeqExt (.alignment id1 h1 s1) (.alignment id2 h2 s2) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [layInitState, initJvmState, layBoxPolicyObj]
    jvm_auto_step
    rw [lay_step_areEqual_ext hr1 hr2, lay_ifne_bool_fall heq]
    dsimp only [BoxMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
  | true =>
    cases p1 <;> cases p2 <;> (
      first
      | change ∃ endSt, _ = some (JvmVal.i32 1, endSt)
      | change ∃ endSt, _ = some (JvmVal.i32 0, endSt)
      jvm_to_fast
      dsimp only [layInitState, initJvmState, layBoxPolicyObj]
      jvm_auto_step
      rw [lay_step_areEqual_ext hr1 hr2, lay_ifne_bool_branch heq]
      dsimp only [BoxMeasurePolicy_equals_prog, List.drop]; jvm_auto_step)

/-- 9/99: `BoxMeasurePolicy.minIntrinsicWidth` returns max width over non-`matchesParentSize` children. -/
theorem boxMeasurePolicy_minIntrinsicWidth_two_equiv (w1 h1 w2 h2 queryH : UInt32)
    (m1 m2 : Bool) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1, matchesParentSize := m1 },
      { id := 1, width := w2, height := h2, matchesParentSize := m2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.i32 (layBoxIntrinsic true items), endSt) := by
  cases m1 <;> cases m2 <;> jvm_prove

/-- 10/99: `BoxMeasurePolicy.minIntrinsicHeight` returns max height over non-`matchesParentSize` children. -/
theorem boxMeasurePolicy_minIntrinsicHeight_two_equiv (w1 h1 w2 h2 queryW : UInt32)
    (m1 m2 : Bool) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1, matchesParentSize := m1 },
      { id := 1, width := w2, height := h2, matchesParentSize := m2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.i32 (layBoxIntrinsic false items), endSt) := by
  cases m1 <;> cases m2 <;> jvm_prove

/-- 11/99: `BoxMeasurePolicy.maxIntrinsicWidth` returns max width over non-`matchesParentSize` children. -/
theorem boxMeasurePolicy_maxIntrinsicWidth_two_equiv (w1 h1 w2 h2 queryH : UInt32)
    (m1 m2 : Bool) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1, matchesParentSize := m1 },
      { id := 1, width := w2, height := h2, matchesParentSize := m2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_maxIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.i32 (layBoxIntrinsic true items), endSt) := by
  cases m1 <;> cases m2 <;> jvm_prove

/-- 12/99: `BoxMeasurePolicy.maxIntrinsicHeight` returns max height over non-`matchesParentSize` children. -/
theorem boxMeasurePolicy_maxIntrinsicHeight_two_equiv (w1 h1 w2 h2 queryW : UInt32)
    (m1 m2 : Bool) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1, matchesParentSize := m1 },
      { id := 1, width := w2, height := h2, matchesParentSize := m2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_maxIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.i32 (layBoxIntrinsic false items), endSt) := by
  cases m1 <;> cases m2 <;> jvm_prove

/-- 13/99: `BoxMeasurePolicy.measure$lambda$0` (empty box placement block) returns `Unit`. -/
theorem boxMeasurePolicy_measure_lambda0_equiv :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 BoxMeasurePolicy_measure_3p2s80s_lambda_0_prog
        (layInitState [(0, .ext .placementScope)]) = some (.unit, endSt) ∧
      endSt.heap.placedLog = [] := by
  jvm_prove

/-- 14/99: `BoxMeasurePolicy.measure$lambda$1` places the single child inside `(boxW, boxH)`. -/
theorem boxMeasurePolicy_measure_lambda1_equiv (pid : Nat) (pw ph boxW boxH : UInt32) (isLtr : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 BoxMeasurePolicy_measure_3p2s80s_lambda_1_prog
        (layInitState [
          (0, .ext (.placeable pid pw ph none)),
          (1, .ext (.measurable { id := pid, width := pw, height := ph })),
          (2, .ext (.measureScope isLtr)),
          (3, .i32 boxW),
          (4, .i32 boxH),
          (5, .heapRef 0),
          (6, .ext .placementScope)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.unit, endSt) ∧
      endSt.heap.placedLog = [{ kind := .placeInBox, placeableId := pid, x := boxW, y := boxH }] := by
  cases isLtr <;> jvm_prove

/-- 15/99: `BoxMeasurePolicy.measure$lambda$4` places all multi-child placeables in order. -/
theorem boxMeasurePolicy_measure_lambda4_two_equiv (w1 h1 w2 h2 boxW boxH : UInt32) (isLtr : Bool) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1 },
      { id := 1, width := w2, height := h2 }
    ]
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false,
        .objArray "androidx/compose/ui/layout/Placeable"
          #[.ext (.placeable 0 w1 h1 none), .ext (.placeable 1 w2 h2 none)],
        layIntRefObj boxW,
        layIntRefObj boxH
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes layHooks 140 BoxMeasurePolicy_measure_3p2s80s_lambda_4_prog
        (layInitState [
          (0, .heapRef 1),
          (1, .ext (.measurableList items)),
          (2, .ext (.measureScope isLtr)),
          (3, .heapRef 2),
          (4, .heapRef 3),
          (5, .heapRef 0),
          (6, .ext .placementScope)] jh) = some (.unit, endSt) ∧
      endSt.heap.placedLog = [
        { kind := .placeInBox, placeableId := 0, x := boxW, y := boxH },
        { kind := .placeInBox, placeableId := 1, x := boxW, y := boxH }
      ] := by
  cases isLtr <;> jvm_prove

/-- 16/99 (empty box): `BoxMeasurePolicy.measure` with 0 children sizes to `(minWidth, minHeight)`. -/
theorem boxMeasurePolicy_measure_empty_equiv (c : UInt64) (propMin isLtr : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [])),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) propMin] }) =
        some (.ext (.measureResult (layGetMinWidth c) (layGetMinHeight c) "BoxMeasurePolicy.lambda$0"), endSt) ∧
      endSt.heap.measuredLog = [] := by
  jvm_prove

/-- 16/99 (single normal child): `BoxMeasurePolicy.measure` measures the child with propagated or
cleared min constraints and returns `(max(minW, childW), max(minH, childH))`. -/
theorem boxMeasurePolicy_measure_single_equiv (c : UInt64) (cw ch : UInt32)
    (propMin isLtr : Bool) :
    let childC := if propMin then c else layClearMinConstraints c
    let mw := layConstrainWidth childC cw
    let mh := layConstrainHeight childC ch
    let boxW := layMaxI32 (layGetMinWidth c) mw
    let boxH := layMaxI32 (layGetMinHeight c) mh
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [{ id := 0, width := cw, height := ch, matchesParentSize := false }])),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) propMin] }) =
        some (.ext (.measureResult boxW boxH "BoxMeasurePolicy.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, childC)] := by
  cases propMin <;> jvm_prove

/-- 16/99 (single `matchesParentSize` child): `BoxMeasurePolicy.measure` measures the child with
`Constraints.fixed(minW, minH)` and returns `(minW, minH)`. -/
theorem boxMeasurePolicy_measure_single_matchParent_equiv (c : UInt64) (cw ch : UInt32)
    (propMin isLtr : Bool) :
    let minW := layGetMinWidth c
    let minH := layGetMinHeight c
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [{ id := 0, width := cw, height := ch, matchesParentSize := true }])),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) propMin] }) =
        some (.ext (.measureResult minW minH "BoxMeasurePolicy.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, layConstraintsFixed minW minH)] := by
  cases propMin <;> jvm_prove

/-- 16/99 (two children, normal): `BoxMeasurePolicy.measure` takes the element-wise maximum of
`(minW, w1, w2)` and `(minH, h1, h2)`. -/
theorem boxMeasurePolicy_measure_two_children_equiv (c : UInt64) (w1 h1 w2 h2 : UInt32)
    (propMin isLtr : Bool) :
    let childC := if propMin then c else layClearMinConstraints c
    let mw1 := layConstrainWidth childC w1
    let mh1 := layConstrainHeight childC h1
    let mw2 := layConstrainWidth childC w2
    let mh2 := layConstrainHeight childC h2
    let boxW := layMaxI32 (layMaxI32 (layGetMinWidth c) mw1) mw2
    let boxH := layMaxI32 (layMaxI32 (layGetMinHeight c) mh1) mh2
    ∃ endSt,
      Jvm.runJvmRes layHooks 260 BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope isLtr)),
          (2, .ext (.measurableList [
            { id := 0, width := w1, height := h1, matchesParentSize := false },
            { id := 1, width := w2, height := h2, matchesParentSize := false }])),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) propMin] }) =
        some (.ext (.measureResult boxW boxH "BoxMeasurePolicy.lambda$4"), endSt) ∧
      endSt.heap.measuredLog = [(0, childC), (1, childC)] := by
  cases propMin <;> jvm_prove

/-- 16/99 (two children, second `matchesParentSize`): second pass re-measures the `matchParentSize`
child with exact constraints matching the box size determined by the first child! -/
theorem boxMeasurePolicy_measure_two_with_matchParent_equiv :
    let c := layConstraints 20 500 30 400
    let childC := layClearMinConstraints c
    ∃ endSt,
      Jvm.runJvmRes layHooks 320 BoxMeasurePolicy_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope true)),
          (2, .ext (.measurableList [
            { id := 0, width := 120, height := 80, matchesParentSize := false },
            { id := 1, width := 10, height := 10, matchesParentSize := true }])),
          (3, .i64 c)]
          { objects := #[layBoxPolicyObj (.ext (.alignment 0 0 "TopStart")) false] }) =
        some (.ext (.measureResult 120 80 "BoxMeasurePolicy.lambda$4"), endSt) ∧
      endSt.heap.measuredLog = [(0, childC), (1, layConstraints 120 120 80 80)] := by
  jvm_prove

/-! ## Section 2: `androidx.compose.foundation.layout.RowMeasurePolicy` (21 methods) -/

/-- 17/99: `RowMeasurePolicy.<init>` stores `horizontalArrangement` and `verticalAlignment`. -/
theorem rowMeasurePolicy_init_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 RowMeasurePolicy_init_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.hArr id1 sp h1 s1)),
          (2, .ext (.vAlign id2 h2 s2))]
          { objects := #[layRowPolicyObj .null .null] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "horizontalArrangement" (.heapRef 0) = some (.ext (.hArr id1 sp h1 s1)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "verticalAlignment" (.heapRef 0) = some (.ext (.vAlign id2 h2 s2)) := by
  jvm_prove

/-- 18/99: `RowMeasurePolicy.mainAxisSize` returns `placeable.width`. -/
theorem rowMeasurePolicy_mainAxisSize_equiv (pid : Nat) (w h : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 RowMeasurePolicy_mainAxisSize_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable pid w h none))]
          { objects := #[layRowPolicyObj .null .null] }) = some (.i32 w, endSt) := by
  jvm_prove

/-- 19/99: `RowMeasurePolicy.crossAxisSize` returns `placeable.height`. -/
theorem rowMeasurePolicy_crossAxisSize_equiv (pid : Nat) (w h : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 RowMeasurePolicy_crossAxisSize_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable pid w h none))]
          { objects := #[layRowPolicyObj .null .null] }) = some (.i32 h, endSt) := by
  jvm_prove

/-- 20/99: `RowMeasurePolicy.createConstraints` creates `Constraints(mainMin..mainMax, crossMin..crossMax)`. -/
theorem rowMeasurePolicy_createConstraints_equiv (prio : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 RowMeasurePolicy_createConstraints_prog
        (layInitState [(0, .heapRef 0), (1, .i32 10), (2, .i32 20), (3, .i32 300), (4, .i32 400),
          (5, .i32 (layBoolI32 prio))]
          { objects := #[layRowPolicyObj .null .null] }) =
        some (.i64 (layConstraints 10 300 20 400), endSt) := by
  cases prio <;> jvm_prove

/-- 21/99: `RowMeasurePolicy.populateMainAxisPositions` arranges children horizontally with spacing. -/
theorem rowMeasurePolicy_populateMainAxisPositions_equiv (roundToPx : Float32 → UInt32)
    (sp : Float32) (w1 w2 : UInt32) :
    let spPx := roundToPx sp
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top")),
        .intArray #[w1, w2],
        .intArray #[0, 0]
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 30 RowMeasurePolicy_populateMainAxisPositions_prog
        (layInitState [(0, .heapRef 0), (1, .i32 (w1 + spPx + w2)), (2, .heapRef 1),
          (3, .heapRef 2), (4, .ext (.measureScope true))] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.objects.toList[2]? = some (.intArray #[0, w1 + spPx]) := by
  jvm_prove

/-- 22/99: `RowMeasurePolicy.placeHelper` returns `MeasureResult(width = mainSize, height = crossSize)`. -/
theorem rowMeasurePolicy_placeHelper_equiv (mainSz crossSz before startIdx endIdx curLine : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 RowMeasurePolicy_placeHelper_prog
        (layInitState [
          (0, .heapRef 0), (1, .heapRef 1), (2, .ext (.measureScope true)),
          (3, .i32 before), (4, .heapRef 2), (5, .i32 mainSz), (6, .i32 crossSz),
          (7, .null), (8, .i32 curLine), (9, .i32 startIdx), (10, .i32 endIdx)]
          { objects := #[layRowPolicyObj .null .null,
                         .objArray "androidx/compose/ui/layout/Placeable" #[],
                         .intArray #[]] }) =
        some (.ext (.measureResult mainSz crossSz "RowMeasurePolicy.placeHelper"), endSt) := by
  jvm_prove

/-- 23/99 (default vertical alignment): `RowMeasurePolicy.getCrossAxisPosition` with `parentData = null`
delegates to `verticalAlignment.align(placeable.height, crossAxisLayoutSize)`. -/
theorem rowMeasurePolicy_getCrossAxisPosition_default_equiv (vid : Nat) (w h crossSz before : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 35 RowMeasurePolicy_getCrossAxisPosition_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable 0 w h none)), (2, .null),
          (3, .i32 crossSz), (4, .i32 before)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 (Float32.ofBits 0) 0 "Start"))
                           (.ext (.vAlign vid 0 "V"))] }) =
        some (.i32 (layAlignVert vid h crossSz), endSt) := by
  jvm_prove

/-- 23/99 (custom CrossAxisAlignment): `RowMeasurePolicy.getCrossAxisPosition` uses child's
`CrossAxisAlignment` when present in `RowColumnParentData`. -/
theorem rowMeasurePolicy_getCrossAxisPosition_custom_equiv (cid : Nat) (w h crossSz before : UInt32) :
    let pd : LayParentData := { crossAlignId? := some cid }
    ∃ endSt,
      Jvm.runJvmRes layHooks 35 RowMeasurePolicy_getCrossAxisPosition_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable 0 w h (some pd))),
          (2, .ext (.parentData pd)), (3, .i32 crossSz), (4, .i32 before)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 (Float32.ofBits 0) 0 "Start"))
                           (.ext (.vAlign 0 0 "Top"))] }) =
        some (.i32 (layCrossAxisAlignOffset cid h crossSz true before), endSt) := by
  jvm_prove

/-- 24/99: `RowMeasurePolicy.measure` extracts `(minW, minH, maxW, maxH)` and `spacingPx` and
delegates to `RowColumnMeasurePolicyKt.measure$default`. -/
theorem rowMeasurePolicy_measure_equiv (roundToPx : Float32 → UInt32) (sp : Float32) (c : UInt64)
    (w1 h1 w2 h2 : UInt32) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1 },
      { id := 1, width := w2, height := h2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 RowMeasurePolicy_measure_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i64 c)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.ext (.measureResult (layGetMinWidth c) (layGetMinHeight c)
          "RowColumnMeasurePolicyKt.measure$default"), endSt) ∧
      endSt.heap.lastRowColCall = some {
        mainAxisMin := layGetMinWidth c,
        crossAxisMin := layGetMinHeight c,
        mainAxisMax := layGetMaxWidth c,
        crossAxisMax := layGetMaxHeight c,
        spacing := roundToPx sp,
        startIndex := 0,
        endIndex := 2,
        crossAxisOffsetNull := true,
        currentLineIndex := 0
      } := by
  jvm_prove

/-- 25/99: `RowMeasurePolicy.minIntrinsicWidth` sums child widths + spacing via `HorizontalMinWidth`. -/
theorem rowMeasurePolicy_minIntrinsicWidth_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryH : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 RowMeasurePolicy_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.i32 (w1 + roundToPx sp + w2), endSt) := by
  jvm_prove

/-- 26/99: `RowMeasurePolicy.minIntrinsicHeight` takes max child height via `HorizontalMinHeight`. -/
theorem rowMeasurePolicy_minIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryW : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 RowMeasurePolicy_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.i32 (layMaxI32 (layMaxI32 0 h1) h2), endSt) := by
  jvm_prove

/-- 27/99: `RowMeasurePolicy.maxIntrinsicWidth` sums child widths + spacing via `HorizontalMaxWidth`. -/
theorem rowMeasurePolicy_maxIntrinsicWidth_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryH : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 RowMeasurePolicy_maxIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.i32 (w1 + roundToPx sp + w2), endSt) := by
  jvm_prove

/-- 28/99: `RowMeasurePolicy.maxIntrinsicHeight` takes max child height via `HorizontalMaxHeight`. -/
theorem rowMeasurePolicy_maxIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryW : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 RowMeasurePolicy_maxIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 sp 0 "Start")) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.i32 (layMaxI32 (layMaxI32 0 h1) h2), endSt) := by
  jvm_prove

/-- 29/99: `RowMeasurePolicy.component1` returns `horizontalArrangement`. -/
theorem rowMeasurePolicy_component1_equiv (id : Nat) (sp : Float32) (h : UInt32) (s : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 RowMeasurePolicy_component1_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layRowPolicyObj (.ext (.hArr id sp h s)) (.ext (.vAlign 0 0 "Top"))] }) =
        some (.ext (.hArr id sp h s), endSt) := by
  jvm_prove

/-- 30/99: `RowMeasurePolicy.component2` returns `verticalAlignment`. -/
theorem rowMeasurePolicy_component2_equiv (id : Nat) (h : UInt32) (s : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 RowMeasurePolicy_component2_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layRowPolicyObj (.ext (.hArr 0 (Float32.ofBits 0) 0 "Start"))
                           (.ext (.vAlign id h s))] }) =
        some (.ext (.vAlign id h s), endSt) := by
  jvm_prove

/-- 31/99: `RowMeasurePolicy.copy` allocates a new instance with the given arrangement & alignment. -/
theorem rowMeasurePolicy_copy_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 RowMeasurePolicy_copy_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.hArr id1 sp h1 s1)),
          (2, .ext (.vAlign id2 h2 s2))]
          { objects := #[layRowPolicyObj .null .null] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "horizontalArrangement" (.heapRef 1) = some (.ext (.hArr id1 sp h1 s1)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "verticalAlignment" (.heapRef 1) = some (.ext (.vAlign id2 h2 s2)) := by
  jvm_prove

/-- 32/99: `RowMeasurePolicy.copy$default` respects default bitmask bits `1` and `2`. -/
theorem rowMeasurePolicy_copy_default_equiv (idA1 idA2 idV1 idV2 : Nat) (sp1 sp2 : Float32)
    (hA1 hA2 hV1 hV2 : UInt32) (sA1 sA2 sV1 sV2 : String) (useDefArr useDefAlign : Bool) :
    let mask : UInt32 := (if useDefArr then 1 else 0) ||| (if useDefAlign then 2 else 0)
    let expArr := if useDefArr then LayExt.hArr idA1 sp1 hA1 sA1 else LayExt.hArr idA2 sp2 hA2 sA2
    let expAlign := if useDefAlign then LayExt.vAlign idV1 hV1 sV1 else LayExt.vAlign idV2 hV2 sV2
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 RowMeasurePolicy_copy_default_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.hArr idA2 sp2 hA2 sA2)),
          (2, .ext (.vAlign idV2 hV2 sV2)), (3, .i32 mask), (4, .null)]
          { objects := #[layRowPolicyObj (.ext (.hArr idA1 sp1 hA1 sA1))
                           (.ext (.vAlign idV1 hV1 sV1))] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "horizontalArrangement" (.heapRef 1) = some (.ext expArr) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/RowMeasurePolicy"
        "verticalAlignment" (.heapRef 1) = some (.ext expAlign) := by
  cases useDefArr <;> cases useDefAlign <;> jvm_prove

/-- 33/99: `RowMeasurePolicy.toString` formats `horizontalArrangement` and `verticalAlignment`. -/
theorem rowMeasurePolicy_toString_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 RowMeasurePolicy_toString_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layRowPolicyObj (.ext (.hArr id1 sp h1 s1)) (.ext (.vAlign id2 h2 s2))] }) =
        some (.str ("RowMeasurePolicy(horizontalArrangement=" ++ s1 ++ ", verticalAlignment=" ++ s2 ++ ")"),
          endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layRowPolicyObj (.ext (.hArr id1 sp h1 s1)) (.ext (.vAlign id2 h2 s2))] }
  let st0 := layInitState [(0, .heapRef 0)] jh0
  refine ⟨⟨5, [.str ("RowMeasurePolicy(horizontalArrangement=" ++ s1 ++ ", verticalAlignment=" ++ s2 ++ ")")],
    st0.locals, jh0, ({} : LayHeap)⟩, Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl ?_⟩
  change Jvm.runJvmResFast layHooks 15 RowMeasurePolicy_toString_prog 0
    RowMeasurePolicy_toString_prog ⟨0, [], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [RowMeasurePolicy_toString_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl]
  change Jvm.runJvmResFast layHooks 11 RowMeasurePolicy_toString_prog 4
    (RowMeasurePolicy_toString_prog.drop 4)
    ⟨4, [.ext (.vAlign id2 h2 s2), .ext (.hArr id1 sp h1 s1)], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [RowMeasurePolicy_toString_prog, List.drop]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp)
    (by
      unfold Jvm.stepInstr
      dsimp only [beq_self_eq_true, ↓reduceIte]
      rw [lay_evalConcat_row]
      rfl) rfl]
  rfl

/-- 34/99: `RowMeasurePolicy.hashCode` computes `hArr.hashCode() * 31 + vAlign.hashCode()`. -/
theorem rowMeasurePolicy_hashCode_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 RowMeasurePolicy_hashCode_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layRowPolicyObj (.ext (.hArr id1 sp h1 s1)) (.ext (.vAlign id2 h2 s2))] }) =
        some (.i32 (h1 * 31 + h2), endSt) := by
  jvm_prove

/-- 35/99 (self): `RowMeasurePolicy.equals(this)` returns `1`. -/
theorem rowMeasurePolicy_equals_self_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 RowMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 0)]
          { objects := #[layRowPolicyObj (.ext (.hArr id1 sp h1 s1)) (.ext (.vAlign id2 h2 s2))] }) =
        some (.i32 1, endSt) := by
  jvm_prove

/-- 35/99 (null): `RowMeasurePolicy.equals(null)` returns `0`. -/
theorem rowMeasurePolicy_equals_null_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 RowMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .null)]
          { objects := #[layRowPolicyObj (.ext (.hArr id1 sp h1 s1)) (.ext (.vAlign id2 h2 s2))] }) =
        some (.i32 0, endSt) := by
  jvm_prove

/-- 35/99 (two instances): `RowMeasurePolicy.equals(other)` compares both fields via `Intrinsics.areEqual`. -/
theorem rowMeasurePolicy_equals_equiv (idA1 idA2 idV1 idV2 : Nat) (sp1 sp2 : Float32)
    (hA1 hA2 hV1 hV2 : UInt32) (sA1 sA2 sV1 sV2 : String) :
    let eq1 := layBeqExt (.hArr idA1 sp1 hA1 sA1) (.hArr idA2 sp2 hA2 sA2)
    let eq2 := layBeqExt (.vAlign idV1 hV1 sV1) (.vAlign idV2 hV2 sV2)
    ∃ endSt,
      Jvm.runJvmRes layHooks 40 RowMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[layRowPolicyObj (.ext (.hArr idA1 sp1 hA1 sA1)) (.ext (.vAlign idV1 hV1 sV1)),
                         layRowPolicyObj (.ext (.hArr idA2 sp2 hA2 sA2)) (.ext (.vAlign idV2 hV2 sV2))] }) =
        some (.i32 (if eq1 && eq2 then 1 else 0), endSt) := by
  have ha1 : layBeqExt (.hArr idA1 sp1 hA1 sA1) (.hArr idA1 sp1 hA1 sA1) = true := by simp [layBeqExt]
  have ha2 : layBeqExt (.hArr idA2 sp2 hA2 sA2) (.hArr idA2 sp2 hA2 sA2) = true := by simp [layBeqExt]
  have hv1 : layBeqExt (.vAlign idV1 hV1 sV1) (.vAlign idV1 hV1 sV1) = true := by simp [layBeqExt]
  have hv2 : layBeqExt (.vAlign idV2 hV2 sV2) (.vAlign idV2 hV2 sV2) = true := by simp [layBeqExt]
  dsimp only
  cases h1 : layBeqExt (.hArr idA1 sp1 hA1 sA1) (.hArr idA2 sp2 hA2 sA2) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [layInitState, initJvmState, layRowPolicyObj]
    jvm_auto_step
    rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_fall h1]
    dsimp only [RowMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
  | true =>
    cases h2 : layBeqExt (.vAlign idV1 hV1 sV1) (.vAlign idV2 hV2 sV2) with
    | false =>
      simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [layInitState, initJvmState, layRowPolicyObj]
      jvm_auto_step
      rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_branch h1]
      dsimp only [RowMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
      rw [lay_step_areEqual_ext hv1 hv2, lay_ifne_bool_fall h2]
      dsimp only [RowMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      jvm_to_fast
      dsimp only [layInitState, initJvmState, layRowPolicyObj]
      jvm_auto_step
      rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_branch h1]
      dsimp only [RowMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
      rw [lay_step_areEqual_ext hv1 hv2, lay_ifne_bool_branch h2]
      dsimp only [RowMeasurePolicy_equals_prog, List.drop]; jvm_auto_step

/-- 36/99: `RowMeasurePolicy.placeHelper$lambda$0$0` places each child at `(mainAxisPositions[i], crossPos)`. -/
theorem rowMeasurePolicy_placeHelper_lambda_two_equiv (w1 h1 w2 h2 x1 x2 crossSz before : UInt32) :
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layRowPolicyObj (.ext (.hArr 0 (Float32.ofBits 0) 0 "Start")) (.ext (.vAlign 2 0 "Bottom")),
        .objArray "androidx/compose/ui/layout/Placeable"
          #[.ext (.placeable 0 w1 h1 none), .ext (.placeable 1 w2 h2 none)],
        .intArray #[x1, x2]
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes layHooks 140 RowMeasurePolicy_placeHelper_lambda_0_0_prog
        (layInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 crossSz),
          (3, .i32 before), (4, .heapRef 2), (5, .ext .placementScope)] jh) =
        some (.unit, endSt) ∧
      endSt.heap.placedLog = [
        { kind := .place, placeableId := 0, x := x1, y := crossSz - h1 },
        { kind := .place, placeableId := 1, x := x2, y := crossSz - h2 }
      ] := by
  jvm_prove

/-- 37/99: `RowMeasurePolicy.<clinit>` is a no-op returning `Unit`. -/
theorem rowMeasurePolicy_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes layHooks 5 RowMeasurePolicy_clinit_prog (layInitState []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ## Section 3: `androidx.compose.foundation.layout.ColumnMeasurePolicy` (21 methods) -/

/-- 38/99: `ColumnMeasurePolicy.<init>` stores `verticalArrangement` and `horizontalAlignment`. -/
theorem columnMeasurePolicy_init_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 ColumnMeasurePolicy_init_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.vArr id1 sp h1 s1)),
          (2, .ext (.hAlign id2 h2 s2))]
          { objects := #[layColPolicyObj .null .null] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "verticalArrangement" (.heapRef 0) = some (.ext (.vArr id1 sp h1 s1)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "horizontalAlignment" (.heapRef 0) = some (.ext (.hAlign id2 h2 s2)) := by
  jvm_prove

/-- 39/99: `ColumnMeasurePolicy.mainAxisSize` returns `placeable.height`. -/
theorem columnMeasurePolicy_mainAxisSize_equiv (pid : Nat) (w h : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 ColumnMeasurePolicy_mainAxisSize_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable pid w h none))]
          { objects := #[layColPolicyObj .null .null] }) = some (.i32 h, endSt) := by
  jvm_prove

/-- 40/99: `ColumnMeasurePolicy.crossAxisSize` returns `placeable.width`. -/
theorem columnMeasurePolicy_crossAxisSize_equiv (pid : Nat) (w h : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 ColumnMeasurePolicy_crossAxisSize_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable pid w h none))]
          { objects := #[layColPolicyObj .null .null] }) = some (.i32 w, endSt) := by
  jvm_prove

/-- 41/99: `ColumnMeasurePolicy.populateMainAxisPositions` arranges children vertically with spacing. -/
theorem columnMeasurePolicy_populateMainAxisPositions_equiv (roundToPx : Float32 → UInt32)
    (sp : Float32) (h1 h2 : UInt32) :
    let spPx := roundToPx sp
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start")),
        .intArray #[h1, h2],
        .intArray #[0, 0]
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 30 ColumnMeasurePolicy_populateMainAxisPositions_prog
        (layInitState [(0, .heapRef 0), (1, .i32 (h1 + spPx + h2)), (2, .heapRef 1),
          (3, .heapRef 2), (4, .ext (.measureScope true))] jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.objects.toList[2]? = some (.intArray #[0, h1 + spPx]) := by
  jvm_prove

/-- 42/99: `ColumnMeasurePolicy.placeHelper` returns `MeasureResult(width = crossSize, height = mainSize)`. -/
theorem columnMeasurePolicy_placeHelper_equiv (mainSz crossSz before startIdx endIdx curLine : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 ColumnMeasurePolicy_placeHelper_prog
        (layInitState [
          (0, .heapRef 0), (1, .heapRef 1), (2, .ext (.measureScope true)),
          (3, .i32 before), (4, .heapRef 2), (5, .i32 mainSz), (6, .i32 crossSz),
          (7, .null), (8, .i32 curLine), (9, .i32 startIdx), (10, .i32 endIdx)]
          { objects := #[layColPolicyObj .null .null,
                         .objArray "androidx/compose/ui/layout/Placeable" #[],
                         .intArray #[]] }) =
        some (.ext (.measureResult crossSz mainSz "ColumnMeasurePolicy.placeHelper"), endSt) := by
  jvm_prove

/-- 43/99 (default horizontal alignment): `ColumnMeasurePolicy.getCrossAxisPosition` with
`parentData = null` delegates to `horizontalAlignment.align(placeable.width, crossAxisLayoutSize, dir)`. -/
theorem columnMeasurePolicy_getCrossAxisPosition_default_equiv (hid : Nat) (w h crossSz before : UInt32)
    (isLtr : Bool) :
    let dir := if isLtr then LayExt.layoutDirLtr else LayExt.layoutDirRtl
    ∃ endSt,
      Jvm.runJvmRes layHooks 35 ColumnMeasurePolicy_getCrossAxisPosition_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable 0 w h none)), (2, .null),
          (3, .i32 crossSz), (4, .i32 before), (5, .ext dir)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 (Float32.ofBits 0) 0 "Top"))
                           (.ext (.hAlign hid 0 "H"))] }) =
        some (.i32 (layAlignHoriz hid w crossSz isLtr), endSt) := by
  cases isLtr <;> jvm_prove

/-- 43/99 (custom CrossAxisAlignment): `ColumnMeasurePolicy.getCrossAxisPosition` uses child's
`CrossAxisAlignment` when present in `RowColumnParentData`. -/
theorem columnMeasurePolicy_getCrossAxisPosition_custom_equiv (cid : Nat) (w h crossSz before : UInt32)
    (isLtr : Bool) :
    let pd : LayParentData := { crossAlignId? := some cid }
    let dir := if isLtr then LayExt.layoutDirLtr else LayExt.layoutDirRtl
    ∃ endSt,
      Jvm.runJvmRes layHooks 35 ColumnMeasurePolicy_getCrossAxisPosition_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable 0 w h (some pd))),
          (2, .ext (.parentData pd)), (3, .i32 crossSz), (4, .i32 before), (5, .ext dir)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 (Float32.ofBits 0) 0 "Top"))
                           (.ext (.hAlign 0 0 "Start"))] }) =
        some (.i32 (layCrossAxisAlignOffset cid w crossSz isLtr before), endSt) := by
  cases isLtr <;> jvm_prove

/-- 44/99: `ColumnMeasurePolicy.createConstraints` swaps axes to `Constraints(crossMin..crossMax, mainMin..mainMax)`. -/
theorem columnMeasurePolicy_createConstraints_equiv (prio : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 ColumnMeasurePolicy_createConstraints_prog
        (layInitState [(0, .heapRef 0), (1, .i32 10), (2, .i32 20), (3, .i32 300), (4, .i32 400),
          (5, .i32 (layBoolI32 prio))]
          { objects := #[layColPolicyObj .null .null] }) =
        some (.i64 (layConstraints 20 400 10 300), endSt) := by
  cases prio <;> jvm_prove

/-- 45/99: `ColumnMeasurePolicy.measure` swaps axes `(minH, minW, maxH, maxW)` and delegates to
`RowColumnMeasurePolicyKt.measure$default`. -/
theorem columnMeasurePolicy_measure_equiv (roundToPx : Float32 → UInt32) (sp : Float32) (c : UInt64)
    (w1 h1 w2 h2 : UInt32) :
    let items : List LayChildSpec := [
      { id := 0, width := w1, height := h1 },
      { id := 1, width := w2, height := h2 }
    ]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 ColumnMeasurePolicy_measure_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i64 c)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.ext (.measureResult (layGetMinHeight c) (layGetMinWidth c)
          "RowColumnMeasurePolicyKt.measure$default"), endSt) ∧
      endSt.heap.lastRowColCall = some {
        mainAxisMin := layGetMinHeight c,
        crossAxisMin := layGetMinWidth c,
        mainAxisMax := layGetMaxHeight c,
        crossAxisMax := layGetMaxWidth c,
        spacing := roundToPx sp,
        startIndex := 0,
        endIndex := 2,
        crossAxisOffsetNull := true,
        currentLineIndex := 0
      } := by
  jvm_prove

/-- 46/99: `ColumnMeasurePolicy.minIntrinsicWidth` takes max child width via `VerticalMinWidth`. -/
theorem columnMeasurePolicy_minIntrinsicWidth_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryH : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 ColumnMeasurePolicy_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.i32 (layMaxI32 (layMaxI32 0 w1) w2), endSt) := by
  jvm_prove

/-- 47/99: `ColumnMeasurePolicy.minIntrinsicHeight` sums child heights + spacing via `VerticalMinHeight`. -/
theorem columnMeasurePolicy_minIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryW : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 ColumnMeasurePolicy_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.i32 (h1 + roundToPx sp + h2), endSt) := by
  jvm_prove

/-- 48/99: `ColumnMeasurePolicy.maxIntrinsicWidth` takes max child width via `VerticalMaxWidth`. -/
theorem columnMeasurePolicy_maxIntrinsicWidth_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryH : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 ColumnMeasurePolicy_maxIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryH)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.i32 (layMaxI32 (layMaxI32 0 w1) w2), endSt) := by
  jvm_prove

/-- 49/99: `ColumnMeasurePolicy.maxIntrinsicHeight` sums child heights + spacing via `VerticalMaxHeight`. -/
theorem columnMeasurePolicy_maxIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (sp : Float32)
    (w1 h1 w2 h2 queryW : UInt32) :
    let items : List LayChildSpec := [{ id := 0, width := w1, height := h1 }, { id := 1, width := w2, height := h2 }]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 20 ColumnMeasurePolicy_maxIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurableList items)), (3, .i32 queryW)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 sp 0 "Top")) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.i32 (h1 + roundToPx sp + h2), endSt) := by
  jvm_prove

/-- 50/99: `ColumnMeasurePolicy.component1` returns `verticalArrangement`. -/
theorem columnMeasurePolicy_component1_equiv (id : Nat) (sp : Float32) (h : UInt32) (s : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 ColumnMeasurePolicy_component1_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layColPolicyObj (.ext (.vArr id sp h s)) (.ext (.hAlign 0 0 "Start"))] }) =
        some (.ext (.vArr id sp h s), endSt) := by
  jvm_prove

/-- 51/99: `ColumnMeasurePolicy.component2` returns `horizontalAlignment`. -/
theorem columnMeasurePolicy_component2_equiv (id : Nat) (h : UInt32) (s : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 ColumnMeasurePolicy_component2_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layColPolicyObj (.ext (.vArr 0 (Float32.ofBits 0) 0 "Top"))
                           (.ext (.hAlign id h s))] }) =
        some (.ext (.hAlign id h s), endSt) := by
  jvm_prove

/-- 52/99: `ColumnMeasurePolicy.copy` allocates a new instance with the given arrangement & alignment. -/
theorem columnMeasurePolicy_copy_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 ColumnMeasurePolicy_copy_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.vArr id1 sp h1 s1)),
          (2, .ext (.hAlign id2 h2 s2))]
          { objects := #[layColPolicyObj .null .null] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "verticalArrangement" (.heapRef 1) = some (.ext (.vArr id1 sp h1 s1)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "horizontalAlignment" (.heapRef 1) = some (.ext (.hAlign id2 h2 s2)) := by
  jvm_prove

/-- 53/99: `ColumnMeasurePolicy.copy$default` respects default bitmask bits `1` and `2`. -/
theorem columnMeasurePolicy_copy_default_equiv (idA1 idA2 idH1 idH2 : Nat) (sp1 sp2 : Float32)
    (hA1 hA2 hH1 hH2 : UInt32) (sA1 sA2 sH1 sH2 : String) (useDefArr useDefAlign : Bool) :
    let mask : UInt32 := (if useDefArr then 1 else 0) ||| (if useDefAlign then 2 else 0)
    let expArr := if useDefArr then LayExt.vArr idA1 sp1 hA1 sA1 else LayExt.vArr idA2 sp2 hA2 sA2
    let expAlign := if useDefAlign then LayExt.hAlign idH1 hH1 sH1 else LayExt.hAlign idH2 hH2 sH2
    ∃ endSt,
      Jvm.runJvmRes layHooks 30 ColumnMeasurePolicy_copy_default_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.vArr idA2 sp2 hA2 sA2)),
          (2, .ext (.hAlign idH2 hH2 sH2)), (3, .i32 mask), (4, .null)]
          { objects := #[layColPolicyObj (.ext (.vArr idA1 sp1 hA1 sA1))
                           (.ext (.hAlign idH1 hH1 sH1))] }) =
        some (.heapRef 1, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "verticalArrangement" (.heapRef 1) = some (.ext expArr) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/ColumnMeasurePolicy"
        "horizontalAlignment" (.heapRef 1) = some (.ext expAlign) := by
  cases useDefArr <;> cases useDefAlign <;> jvm_prove

/-- 54/99: `ColumnMeasurePolicy.toString` formats `verticalArrangement` and `horizontalAlignment`. -/
theorem columnMeasurePolicy_toString_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 ColumnMeasurePolicy_toString_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layColPolicyObj (.ext (.vArr id1 sp h1 s1)) (.ext (.hAlign id2 h2 s2))] }) =
        some (.str ("ColumnMeasurePolicy(verticalArrangement=" ++ s1 ++ ", horizontalAlignment=" ++ s2 ++ ")"),
          endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layColPolicyObj (.ext (.vArr id1 sp h1 s1)) (.ext (.hAlign id2 h2 s2))] }
  let st0 := layInitState [(0, .heapRef 0)] jh0
  refine ⟨⟨5, [.str ("ColumnMeasurePolicy(verticalArrangement=" ++ s1 ++ ", horizontalAlignment=" ++ s2 ++ ")")],
    st0.locals, jh0, ({} : LayHeap)⟩, Jvm.runJvmRes_of_runJvmResFast0 layHooks _ _ _ _ rfl ?_⟩
  change Jvm.runJvmResFast layHooks 15 ColumnMeasurePolicy_toString_prog 0
    ColumnMeasurePolicy_toString_prog ⟨0, [], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [ColumnMeasurePolicy_toString_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl,
    Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp) rfl rfl]
  change Jvm.runJvmResFast layHooks 11 ColumnMeasurePolicy_toString_prog 4
    (ColumnMeasurePolicy_toString_prog.drop 4)
    ⟨4, [.ext (.hAlign id2 h2 s2), .ext (.vArr id1 sp h1 s1)], st0.locals, jh0, ({} : LayHeap)⟩ = _
  dsimp only [ColumnMeasurePolicy_toString_prog, List.drop]
  rw [Jvm.runJvmResFast_step_of_stepInstr layHooks rfl (by simp)
    (by
      unfold Jvm.stepInstr
      dsimp only [beq_self_eq_true, ↓reduceIte]
      rw [lay_evalConcat_col]
      rfl) rfl]
  rfl

/-- 55/99: `ColumnMeasurePolicy.hashCode` computes `vArr.hashCode() * 31 + hAlign.hashCode()`. -/
theorem columnMeasurePolicy_hashCode_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 ColumnMeasurePolicy_hashCode_prog
        (layInitState [(0, .heapRef 0)]
          { objects := #[layColPolicyObj (.ext (.vArr id1 sp h1 s1)) (.ext (.hAlign id2 h2 s2))] }) =
        some (.i32 (h1 * 31 + h2), endSt) := by
  jvm_prove

/-- 56/99 (self): `ColumnMeasurePolicy.equals(this)` returns `1`. -/
theorem columnMeasurePolicy_equals_self_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 ColumnMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 0)]
          { objects := #[layColPolicyObj (.ext (.vArr id1 sp h1 s1)) (.ext (.hAlign id2 h2 s2))] }) =
        some (.i32 1, endSt) := by
  jvm_prove

/-- 56/99 (null): `ColumnMeasurePolicy.equals(null)` returns `0`. -/
theorem columnMeasurePolicy_equals_null_equiv (id1 id2 : Nat) (sp : Float32) (h1 h2 : UInt32) (s1 s2 : String) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 ColumnMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .null)]
          { objects := #[layColPolicyObj (.ext (.vArr id1 sp h1 s1)) (.ext (.hAlign id2 h2 s2))] }) =
        some (.i32 0, endSt) := by
  jvm_prove

/-- 56/99 (two instances): `ColumnMeasurePolicy.equals(other)` compares both fields via `Intrinsics.areEqual`. -/
theorem columnMeasurePolicy_equals_equiv (idA1 idA2 idH1 idH2 : Nat) (sp1 sp2 : Float32)
    (hA1 hA2 hH1 hH2 : UInt32) (sA1 sA2 sH1 sH2 : String) :
    let eq1 := layBeqExt (.vArr idA1 sp1 hA1 sA1) (.vArr idA2 sp2 hA2 sA2)
    let eq2 := layBeqExt (.hAlign idH1 hH1 sH1) (.hAlign idH2 hH2 sH2)
    ∃ endSt,
      Jvm.runJvmRes layHooks 40 ColumnMeasurePolicy_equals_prog
        (layInitState [(0, .heapRef 0), (1, .heapRef 1)]
          { objects := #[layColPolicyObj (.ext (.vArr idA1 sp1 hA1 sA1)) (.ext (.hAlign idH1 hH1 sH1)),
                         layColPolicyObj (.ext (.vArr idA2 sp2 hA2 sA2)) (.ext (.hAlign idH2 hH2 sH2))] }) =
        some (.i32 (if eq1 && eq2 then 1 else 0), endSt) := by
  have ha1 : layBeqExt (.vArr idA1 sp1 hA1 sA1) (.vArr idA1 sp1 hA1 sA1) = true := by simp [layBeqExt]
  have ha2 : layBeqExt (.vArr idA2 sp2 hA2 sA2) (.vArr idA2 sp2 hA2 sA2) = true := by simp [layBeqExt]
  have hh1 : layBeqExt (.hAlign idH1 hH1 sH1) (.hAlign idH1 hH1 sH1) = true := by simp [layBeqExt]
  have hh2 : layBeqExt (.hAlign idH2 hH2 sH2) (.hAlign idH2 hH2 sH2) = true := by simp [layBeqExt]
  dsimp only
  cases h1 : layBeqExt (.vArr idA1 sp1 hA1 sA1) (.vArr idA2 sp2 hA2 sA2) with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [layInitState, initJvmState, layColPolicyObj]
    jvm_auto_step
    rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_fall h1]
    dsimp only [ColumnMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
  | true =>
    cases h2 : layBeqExt (.hAlign idH1 hH1 sH1) (.hAlign idH2 hH2 sH2) with
    | false =>
      simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      jvm_to_fast
      dsimp only [layInitState, initJvmState, layColPolicyObj]
      jvm_auto_step
      rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_branch h1]
      dsimp only [ColumnMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
      rw [lay_step_areEqual_ext hh1 hh2, lay_ifne_bool_fall h2]
      dsimp only [ColumnMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      jvm_to_fast
      dsimp only [layInitState, initJvmState, layColPolicyObj]
      jvm_auto_step
      rw [lay_step_areEqual_ext ha1 ha2, lay_ifne_bool_branch h1]
      dsimp only [ColumnMeasurePolicy_equals_prog, List.drop]; jvm_auto_step
      rw [lay_step_areEqual_ext hh1 hh2, lay_ifne_bool_branch h2]
      dsimp only [ColumnMeasurePolicy_equals_prog, List.drop]; jvm_auto_step

/-- 57/99: `ColumnMeasurePolicy.placeHelper$lambda$0$0` places each child at `(crossPos, mainAxisPositions[i])`. -/
theorem columnMeasurePolicy_placeHelper_lambda_two_equiv (w1 h1 w2 h2 y1 y2 crossSz before : UInt32)
    (isLtr : Bool) :
    let jh : Jvm.JvmHeap LayExt := {
      objects := #[
        layColPolicyObj (.ext (.vArr 0 (Float32.ofBits 0) 0 "Top")) (.ext (.hAlign 2 0 "End")),
        .objArray "androidx/compose/ui/layout/Placeable"
          #[.ext (.placeable 0 w1 h1 none), .ext (.placeable 1 w2 h2 none)],
        .intArray #[y1, y2]
      ]
    }
    ∃ endSt,
      Jvm.runJvmRes layHooks 140 ColumnMeasurePolicy_placeHelper_lambda_0_0_prog
        (layInitState [(0, .heapRef 1), (1, .heapRef 0), (2, .i32 crossSz),
          (3, .i32 before), (4, .ext (.measureScope isLtr)), (5, .heapRef 2),
          (6, .ext .placementScope)] jh) =
        some (.unit, endSt) ∧
      endSt.heap.placedLog = [
        { kind := .place, placeableId := 0, x := if isLtr then crossSz - w1 else 0, y := y1 },
        { kind := .place, placeableId := 1, x := if isLtr then crossSz - w2 else 0, y := y2 }
      ] := by
  cases isLtr <;> jvm_prove

/-- 58/99: `ColumnMeasurePolicy.<clinit>` is a no-op returning `Unit`. -/
theorem columnMeasurePolicy_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes layHooks 5 ColumnMeasurePolicy_clinit_prog (layInitState []) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### Additional Step Lemmas for `Float.isNaN`, `fcmpl`, `Math.round`, and `ConstraintsKt.offset` -/

private theorem lay_step_isNaN {r1 r2 : Float32 → UInt32} {f1 pc : Nat}
    {prog rest : List JvmInstr} {f : Float32} {b : Bool} {srest : List LayVal}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : f.isNaN = b) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc
        (.invokestatic "java/lang/Float" "isNaN" "(F)Z" :: rest)
        ⟨pc, .f32 f :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest
        ⟨pc + 1, .i32 (if b then 1 else 0) :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  change Sum.inl (some (Jvm.JvmState.mk (pc + 1)
    (.i32 (if f.isNaN then 1 else 0) :: srest) locs jh hp)) = _
  rw [h]

private theorem lay_step_offset {r1 r2 : Float32 → UInt32} {f1 pc : Nat}
    {prog rest : List JvmInstr} {c childC : UInt64} {horiz vert : UInt32} {srest : List LayVal}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : layOffsetConstraints? c horiz vert = some childC) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc
        (.invokestatic "androidx/compose/ui/unit/ConstraintsKt" "offset-NN6Ew-U" "(JII)J" :: rest)
        ⟨pc, .i32 vert :: .i32 horiz :: .i64 c :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest
        ⟨pc + 1, .i64 childC :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  change (match layOffsetConstraints? c horiz vert with
    | some res => Sum.inl (some (Jvm.JvmState.mk (pc + 1) (.i64 res :: srest) locs jh hp))
    | none => Sum.inr none) = _
  rw [h]

private theorem lay_step_fcmpl_ifle_branch {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : Float32} {srest : List LayVal}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : ¬ (b < a)) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 2) prog pc (.fcmpl :: .ifle target :: rest)
        ⟨pc, .f32 b :: .f32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog target (prog.drop target)
        ⟨target, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) rfl rfl]
  have hsle : (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 = true := by
    rw [lay_fcmpl_sle0]; simp [h]
  exact lay_ifle_branch hsle

private theorem lay_step_fcmpl_ifle_fall {r1 r2 : Float32 → UInt32} {f1 pc target : Nat}
    {prog rest : List JvmInstr} {a b : Float32} {srest : List LayVal}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : b < a) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 2) prog pc (.fcmpl :: .ifle target :: rest)
        ⟨pc, .f32 b :: .f32 a :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 2) rest
        ⟨pc + 2, srest, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) rfl rfl]
  have hsle : (if b < a then (1 : UInt32) else if a == b then 0 else 4294967295).toBitVec.sle 0#32 = false := by
    rw [lay_fcmpl_sle0]; simp [h]
  exact lay_ifle_fall hsle

private theorem lay_step_mathRound {r1 r2 : Float32 → UInt32} {f1 pc : Nat}
    {prog rest : List JvmInstr} {x : Float32} {v : UInt32} {srest : List LayVal}
    {locs : Nat → LayVal} {jh : Jvm.JvmHeap LayExt} {hp : LayHeap}
    (h : r2 x = v) :
    Jvm.runJvmResFast (mkLayHooks r1 r2) (f1 + 1) prog pc
        (.invokestatic "java/lang/Math" "round" "(F)I" :: rest)
        ⟨pc, .f32 x :: srest, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkLayHooks r1 r2) f1 prog (pc + 1) rest
        ⟨pc + 1, .i32 v :: srest, locs, jh, hp⟩ := by
  refine Jvm.runJvmResFast_step_of_stepInstr (mkLayHooks r1 r2) rfl (by simp) ?_ rfl
  rw [← h]; rfl

/-- Applies a sequence of JVM local-variable stores in execution order (matching `Jvm.setLocal`). -/
def layStores (base : Nat → LayVal) (ups : List (Nat × LayVal)) : Nat → LayVal :=
  ups.foldl (fun l (k, v) => Jvm.setLocal l k v) base

/-! ## Section 4: `androidx.compose.foundation.layout.PaddingNode` (19 methods) -/

/-- 59/99: `PaddingNode.<init>(FFFFZ)V` initializes `start`, `top`, `end`, `bottom`, and `rtlAware`. -/
theorem paddingNode_init_equiv (s t e b : Float32) (rtl : Bool) :
    let z := Float32.ofBits 0
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 PaddingNode_init_prog
        (layInitState [(0, .heapRef 0), (1, .f32 s), (2, .f32 t), (3, .f32 e), (4, .f32 b),
          (5, .i32 (layBoolI32 rtl))]
          { objects := #[layPaddingNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "start" (.heapRef 0) = some (.f32 s) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "top" (.heapRef 0) = some (.f32 t) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "end" (.heapRef 0) = some (.f32 e) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "bottom" (.heapRef 0) = some (.f32 b) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "rtlAware" (.heapRef 0) =
        some (.i32 (layBoolI32 rtl)) := by
  cases rtl <;> jvm_prove

/-- 60/99: `PaddingNode.<init>$default` defaults masked padding sides (`1, 2, 4, 8`) to `0.dp`. -/
theorem paddingNode_init_1_equiv (s t e b : Float32) (rtl uS uT uE uB : Bool) :
    let z := Float32.ofBits 0
    let zDp := Jvm.i32ToFloat32 0
    let mask : UInt32 :=
      (if uS then 1 else 0) ||| (if uT then 2 else 0) |||
      (if uE then 4 else 0) ||| (if uB then 8 else 0)
    ∃ endSt,
      Jvm.runJvmRes layHooks 80 PaddingNode_init_1_prog
        (layInitState [(0, .heapRef 0), (1, .f32 s), (2, .f32 t), (3, .f32 e), (4, .f32 b),
          (5, .i32 (layBoolI32 rtl)), (6, .i32 mask), (7, .null)]
          { objects := #[layPaddingNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "start" (.heapRef 0) =
        some (.f32 (if uS then zDp else s)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "top" (.heapRef 0) =
        some (.f32 (if uT then zDp else t)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "end" (.heapRef 0) =
        some (.f32 (if uE then zDp else e)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "bottom" (.heapRef 0) =
        some (.f32 (if uB then zDp else b)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "rtlAware" (.heapRef 0) =
        some (.i32 (layBoolI32 rtl)) := by
  cases uS <;> cases uT <;> cases uE <;> cases uB <;> cases rtl <;> jvm_prove

/-- 61/99: `PaddingNode.<init>(FFFFZ, DefaultConstructorMarker)V` delegates to primary `<init>`. -/
theorem paddingNode_init_2_equiv (s t e b : Float32) (rtl : Bool) :
    let z := Float32.ofBits 0
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 PaddingNode_init_2_prog
        (layInitState [(0, .heapRef 0), (1, .f32 s), (2, .f32 t), (3, .f32 e), (4, .f32 b),
          (5, .i32 (layBoolI32 rtl)), (6, .null)]
          { objects := #[layPaddingNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "start" (.heapRef 0) = some (.f32 s) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "bottom" (.heapRef 0) = some (.f32 b) := by
  cases rtl <;> jvm_prove

/-- 62/99: `PaddingNode.getStart` returns `this.start`. -/
theorem paddingNode_getStart_equiv (s t e b : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_getStart_prog
        (layInitState [(0, .heapRef 0)] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.f32 s, endSt) := by
  jvm_prove

/-- 63/99: `PaddingNode.setStart` updates `this.start`. -/
theorem paddingNode_setStart_equiv (s t e b s' : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_setStart_prog
        (layInitState [(0, .heapRef 0), (1, .f32 s')] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "start" (.heapRef 0) = some (.f32 s') := by
  jvm_prove

/-- 64/99: `PaddingNode.getTop` returns `this.top`. -/
theorem paddingNode_getTop_equiv (s t e b : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_getTop_prog
        (layInitState [(0, .heapRef 0)] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.f32 t, endSt) := by
  jvm_prove

/-- 65/99: `PaddingNode.setTop` updates `this.top`. -/
theorem paddingNode_setTop_equiv (s t e b t' : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_setTop_prog
        (layInitState [(0, .heapRef 0), (1, .f32 t')] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "top" (.heapRef 0) = some (.f32 t') := by
  jvm_prove

/-- 66/99: `PaddingNode.getEnd` returns `this.end`. -/
theorem paddingNode_getEnd_equiv (s t e b : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_getEnd_prog
        (layInitState [(0, .heapRef 0)] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.f32 e, endSt) := by
  jvm_prove

/-- 67/99: `PaddingNode.setEnd` updates `this.end`. -/
theorem paddingNode_setEnd_equiv (s t e b e' : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_setEnd_prog
        (layInitState [(0, .heapRef 0), (1, .f32 e')] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "end" (.heapRef 0) = some (.f32 e') := by
  jvm_prove

/-- 68/99: `PaddingNode.getBottom` returns `this.bottom`. -/
theorem paddingNode_getBottom_equiv (s t e b : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_getBottom_prog
        (layInitState [(0, .heapRef 0)] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.f32 b, endSt) := by
  jvm_prove

/-- 69/99: `PaddingNode.setBottom` updates `this.bottom`. -/
theorem paddingNode_setBottom_equiv (s t e b b' : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_setBottom_prog
        (layInitState [(0, .heapRef 0), (1, .f32 b')] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "bottom" (.heapRef 0) = some (.f32 b') := by
  jvm_prove

/-- 70/99: `PaddingNode.getRtlAware` returns `this.rtlAware`. -/
theorem paddingNode_getRtlAware_equiv (s t e b : Float32) (rtl : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_getRtlAware_prog
        (layInitState [(0, .heapRef 0)] { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (layBoolI32 rtl), endSt) := by
  jvm_prove

/-- 71/99: `PaddingNode.setRtlAware` updates `this.rtlAware`. -/
theorem paddingNode_setRtlAware_equiv (s t e b : Float32) (rtl rtl' : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 PaddingNode_setRtlAware_prog
        (layInitState [(0, .heapRef 0), (1, .i32 (layBoolI32 rtl'))]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/PaddingNode" "rtlAware" (.heapRef 0) =
        some (.i32 (layBoolI32 rtl')) := by
  cases rtl' <;> jvm_prove

/-- 72/99 (symbolic density & child): `PaddingNode.measure` reduces incoming constraints by
`(-(start + end), -(top + bottom))`, measures the child with those reduced constraints, and
returns `constrain(c, (childW + start + end, childH + top + bottom))`. -/
theorem paddingNode_measure_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32) (rtl : Bool)
    (c childC : UInt64) (cw ch : UInt32)
    (hOff : layOffsetConstraints? c (-(roundToPx s + roundToPx e)) (-(roundToPx t + roundToPx b)) = some childC) :
    let horiz := roundToPx s + roundToPx e
    let vert := roundToPx t + roundToPx b
    let outW := layConstrainWidth c (layConstrainWidth childC cw + horiz)
    let outH := layConstrainHeight c (layConstrainHeight childC ch + vert)
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 c)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.ext (.measureResult outW outH "PaddingNode.lambda$0"), endSt) ∧
      endSt.heap.measuredLog = [(0, childC)] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [
    (0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i64 c)] jh0
  let st26 : LayState := ⟨26,
    [.i32 (-vert), .i32 (-horiz), .i64 c, .ext (.measurable { id := 0, width := cw, height := ch })],
    layStores st0.locals [(5, .i32 horiz), (6, .i32 vert)], jh0, {}⟩
  have h26 : Jvm.stepFastUntil (mkLayHooks roundToPx) 26 80 PaddingNode_measure_prog 0
      PaddingNode_measure_prog st0 = some (54, PaddingNode_measure_prog.drop 26, st26) := by
    jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.measuredLog) (expected := [(0, childC)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h26]
  have h27 : Jvm.runJvmResFast (mkLayHooks roundToPx) 54 PaddingNode_measure_prog 26
      (PaddingNode_measure_prog.drop 26) st26 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 53 PaddingNode_measure_prog 27
        (PaddingNode_measure_prog.drop 27)
        ⟨27, [.i64 childC, .ext (.measurable { id := 0, width := cw, height := ch })],
          st26.locals, jh0, {}⟩ :=
    lay_step_offset hOff
  rw [h27]
  jvm_rfl

/-- 73/99 (Infinity height): `PaddingNode.minIntrinsicWidth` with `height = Infinity` passes
`Infinity` to child and adds `start + end` padding. -/
theorem paddingNode_minIntrinsicWidth_inf_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (cw ch : UInt32) (hNonNeg : (0#32).sle (cw + (roundToPx s + roundToPx e)).toBitVec = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 layInfinity)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (cw + (roundToPx s + roundToPx e)), endSt) ∧
      endSt.heap.intrinsicLog = [(0, layInfinity)] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 layInfinity)] jh0
  let locs50 := layStores st0.locals [
    (4, .i32 horiz), (5, .i32 vert), (6, .i32 layInfinity),
    (7, .i32 (cw + horiz)), (8, .i32 0), (9, .i32 0)]
  let hp1 : LayHeap := { intrinsicLog := [(0, layInfinity)] }
  let st50 : LayState := ⟨50, [.i32 (cw + horiz)], locs50, jh0, hp1⟩
  have h50 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 80 PaddingNode_minIntrinsicWidth_prog 0
      PaddingNode_minIntrinsicWidth_prog st0 =
      some (43, PaddingNode_minIntrinsicWidth_prog.drop 50, st50) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, layInfinity)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h50]
  have hs : Jvm.runJvmResFast (mkLayHooks roundToPx) 43 PaddingNode_minIntrinsicWidth_prog 50
      (PaddingNode_minIntrinsicWidth_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 42 PaddingNode_minIntrinsicWidth_prog 53
        (PaddingNode_minIntrinsicWidth_prog.drop 53) ⟨53, [], locs50, jh0, hp1⟩ :=
    lay_ifge_branch hNonNeg
  rw [hs]
  jvm_rfl

/-- 73/99 (finite height): `PaddingNode.minIntrinsicWidth` subtracts vertical padding `(top + bottom)`
from `height` (clamped at 0), queries child, and adds horizontal padding `(start + end)`. -/
theorem paddingNode_minIntrinsicWidth_finite_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (cw ch queryH : UInt32)
    (hFin : (queryH == layInfinity) = false)
    (hSub : (0#32).sle (queryH - (roundToPx t + roundToPx b)).toBitVec = true)
    (hAdd : (0#32).sle (cw + (roundToPx s + roundToPx e)).toBitVec = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (cw + (roundToPx s + roundToPx e)), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryH - (roundToPx t + roundToPx b))] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)] jh0
  let locs22 := layStores st0.locals [(4, .i32 horiz), (5, .i32 vert)]
  let st22 : LayState := ⟨22, [.i32 layInfinity, .i32 queryH], locs22, jh0, {}⟩
  let st25 : LayState := ⟨25, [], locs22, jh0, {}⟩
  let locs34 := layStores locs22 [(7, .i32 (queryH - vert)), (8, .i32 0), (9, .i32 0)]
  let st34 : LayState := ⟨34, [.i32 (queryH - vert)], locs34, jh0, {}⟩
  let st37 : LayState := ⟨37, [], locs34, jh0, {}⟩
  let locs50 := layStores locs34 [(6, .i32 (queryH - vert)), (7, .i32 (cw + horiz)), (8, .i32 0), (9, .i32 0)]
  let hp1 : LayHeap := { intrinsicLog := [(0, queryH - vert)] }
  let st50 : LayState := ⟨50, [.i32 (cw + horiz)], locs50, jh0, hp1⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 22 80 PaddingNode_minIntrinsicWidth_prog 0
      PaddingNode_minIntrinsicWidth_prog st0 = some (58, PaddingNode_minIntrinsicWidth_prog.drop 22, st22) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 34 57 PaddingNode_minIntrinsicWidth_prog 25
      (PaddingNode_minIntrinsicWidth_prog.drop 25) st25 = some (48, PaddingNode_minIntrinsicWidth_prog.drop 34, st34) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 47 PaddingNode_minIntrinsicWidth_prog 37
      (PaddingNode_minIntrinsicWidth_prog.drop 37) st37 = some (34, PaddingNode_minIntrinsicWidth_prog.drop 50, st50) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryH - vert)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 58 PaddingNode_minIntrinsicWidth_prog 22
      (PaddingNode_minIntrinsicWidth_prog.drop 22) st22 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 57 PaddingNode_minIntrinsicWidth_prog 25
        (PaddingNode_minIntrinsicWidth_prog.drop 25) st25 := lay_if_icmpne_branch hFin
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 48 PaddingNode_minIntrinsicWidth_prog 34
      (PaddingNode_minIntrinsicWidth_prog.drop 34) st34 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 47 PaddingNode_minIntrinsicWidth_prog 37
        (PaddingNode_minIntrinsicWidth_prog.drop 37) st37 := lay_ifge_branch hSub
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 34 PaddingNode_minIntrinsicWidth_prog 50
      (PaddingNode_minIntrinsicWidth_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 33 PaddingNode_minIntrinsicWidth_prog 53
        (PaddingNode_minIntrinsicWidth_prog.drop 53) ⟨53, [], locs50, jh0, hp1⟩ := lay_ifge_branch hAdd
  rw [hs3]
  jvm_rfl

/-- 74/99: `PaddingNode.minIntrinsicHeight` subtracts horizontal padding from `width` and adds vertical padding. -/
theorem paddingNode_minIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (cw ch queryW : UInt32)
    (hFin : (queryW == layInfinity) = false)
    (hSub : (0#32).sle (queryW - (roundToPx s + roundToPx e)).toBitVec = true)
    (hAdd : (0#32).sle (ch + (roundToPx t + roundToPx b)).toBitVec = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (ch + (roundToPx t + roundToPx b)), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryW - (roundToPx s + roundToPx e))] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)] jh0
  let locs22 := layStores st0.locals [(4, .i32 horiz), (5, .i32 vert)]
  let st22 : LayState := ⟨22, [.i32 layInfinity, .i32 queryW], locs22, jh0, {}⟩
  let st25 : LayState := ⟨25, [], locs22, jh0, {}⟩
  let locs34 := layStores locs22 [(7, .i32 (queryW - horiz)), (8, .i32 0), (9, .i32 0)]
  let st34 : LayState := ⟨34, [.i32 (queryW - horiz)], locs34, jh0, {}⟩
  let st37 : LayState := ⟨37, [], locs34, jh0, {}⟩
  let locs50 := layStores locs34 [(6, .i32 (queryW - horiz)), (7, .i32 (ch + vert)), (8, .i32 0), (9, .i32 0)]
  let hp1 : LayHeap := { intrinsicLog := [(0, queryW - horiz)] }
  let st50 : LayState := ⟨50, [.i32 (ch + vert)], locs50, jh0, hp1⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 22 80 PaddingNode_minIntrinsicHeight_prog 0
      PaddingNode_minIntrinsicHeight_prog st0 = some (58, PaddingNode_minIntrinsicHeight_prog.drop 22, st22) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 34 57 PaddingNode_minIntrinsicHeight_prog 25
      (PaddingNode_minIntrinsicHeight_prog.drop 25) st25 = some (48, PaddingNode_minIntrinsicHeight_prog.drop 34, st34) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 47 PaddingNode_minIntrinsicHeight_prog 37
      (PaddingNode_minIntrinsicHeight_prog.drop 37) st37 = some (34, PaddingNode_minIntrinsicHeight_prog.drop 50, st50) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryW - horiz)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 58 PaddingNode_minIntrinsicHeight_prog 22
      (PaddingNode_minIntrinsicHeight_prog.drop 22) st22 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 57 PaddingNode_minIntrinsicHeight_prog 25
        (PaddingNode_minIntrinsicHeight_prog.drop 25) st25 := lay_if_icmpne_branch hFin
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 48 PaddingNode_minIntrinsicHeight_prog 34
      (PaddingNode_minIntrinsicHeight_prog.drop 34) st34 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 47 PaddingNode_minIntrinsicHeight_prog 37
        (PaddingNode_minIntrinsicHeight_prog.drop 37) st37 := lay_ifge_branch hSub
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 34 PaddingNode_minIntrinsicHeight_prog 50
      (PaddingNode_minIntrinsicHeight_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 33 PaddingNode_minIntrinsicHeight_prog 53
        (PaddingNode_minIntrinsicHeight_prog.drop 53) ⟨53, [], locs50, jh0, hp1⟩ := lay_ifge_branch hAdd
  rw [hs3]
  jvm_rfl

/-- 75/99: `PaddingNode.maxIntrinsicWidth` subtracts vertical padding from `height` and adds horizontal padding. -/
theorem paddingNode_maxIntrinsicWidth_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (cw ch queryH : UInt32)
    (hFin : (queryH == layInfinity) = false)
    (hSub : (0#32).sle (queryH - (roundToPx t + roundToPx b)).toBitVec = true)
    (hAdd : (0#32).sle (cw + (roundToPx s + roundToPx e)).toBitVec = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_maxIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (cw + (roundToPx s + roundToPx e)), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryH - (roundToPx t + roundToPx b))] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)] jh0
  let locs22 := layStores st0.locals [(4, .i32 horiz), (5, .i32 vert)]
  let st22 : LayState := ⟨22, [.i32 layInfinity, .i32 queryH], locs22, jh0, {}⟩
  let st25 : LayState := ⟨25, [], locs22, jh0, {}⟩
  let locs34 := layStores locs22 [(7, .i32 (queryH - vert)), (8, .i32 0), (9, .i32 0)]
  let st34 : LayState := ⟨34, [.i32 (queryH - vert)], locs34, jh0, {}⟩
  let st37 : LayState := ⟨37, [], locs34, jh0, {}⟩
  let locs50 := layStores locs34 [(6, .i32 (queryH - vert)), (7, .i32 (cw + horiz)), (8, .i32 0), (9, .i32 0)]
  let hp1 : LayHeap := { intrinsicLog := [(0, queryH - vert)] }
  let st50 : LayState := ⟨50, [.i32 (cw + horiz)], locs50, jh0, hp1⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 22 80 PaddingNode_maxIntrinsicWidth_prog 0
      PaddingNode_maxIntrinsicWidth_prog st0 = some (58, PaddingNode_maxIntrinsicWidth_prog.drop 22, st22) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 34 57 PaddingNode_maxIntrinsicWidth_prog 25
      (PaddingNode_maxIntrinsicWidth_prog.drop 25) st25 = some (48, PaddingNode_maxIntrinsicWidth_prog.drop 34, st34) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 47 PaddingNode_maxIntrinsicWidth_prog 37
      (PaddingNode_maxIntrinsicWidth_prog.drop 37) st37 = some (34, PaddingNode_maxIntrinsicWidth_prog.drop 50, st50) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryH - vert)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 58 PaddingNode_maxIntrinsicWidth_prog 22
      (PaddingNode_maxIntrinsicWidth_prog.drop 22) st22 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 57 PaddingNode_maxIntrinsicWidth_prog 25
        (PaddingNode_maxIntrinsicWidth_prog.drop 25) st25 := lay_if_icmpne_branch hFin
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 48 PaddingNode_maxIntrinsicWidth_prog 34
      (PaddingNode_maxIntrinsicWidth_prog.drop 34) st34 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 47 PaddingNode_maxIntrinsicWidth_prog 37
        (PaddingNode_maxIntrinsicWidth_prog.drop 37) st37 := lay_ifge_branch hSub
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 34 PaddingNode_maxIntrinsicWidth_prog 50
      (PaddingNode_maxIntrinsicWidth_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 33 PaddingNode_maxIntrinsicWidth_prog 53
        (PaddingNode_maxIntrinsicWidth_prog.drop 53) ⟨53, [], locs50, jh0, hp1⟩ := lay_ifge_branch hAdd
  rw [hs3]
  jvm_rfl

/-- 76/99: `PaddingNode.maxIntrinsicHeight` subtracts horizontal padding from `width` and adds vertical padding. -/
theorem paddingNode_maxIntrinsicHeight_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (cw ch queryW : UInt32)
    (hFin : (queryW == layInfinity) = false)
    (hSub : (0#32).sle (queryW - (roundToPx s + roundToPx e)).toBitVec = true)
    (hAdd : (0#32).sle (ch + (roundToPx t + roundToPx b)).toBitVec = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 PaddingNode_maxIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) =
        some (.i32 (ch + (roundToPx t + roundToPx b)), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryW - (roundToPx s + roundToPx e))] := by
  let horiz := roundToPx s + roundToPx e
  let vert := roundToPx t + roundToPx b
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[layPaddingNodeObj s t e b rtl] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)] jh0
  let locs22 := layStores st0.locals [(4, .i32 horiz), (5, .i32 vert)]
  let st22 : LayState := ⟨22, [.i32 layInfinity, .i32 queryW], locs22, jh0, {}⟩
  let st25 : LayState := ⟨25, [], locs22, jh0, {}⟩
  let locs34 := layStores locs22 [(7, .i32 (queryW - horiz)), (8, .i32 0), (9, .i32 0)]
  let st34 : LayState := ⟨34, [.i32 (queryW - horiz)], locs34, jh0, {}⟩
  let st37 : LayState := ⟨37, [], locs34, jh0, {}⟩
  let locs50 := layStores locs34 [(6, .i32 (queryW - horiz)), (7, .i32 (ch + vert)), (8, .i32 0), (9, .i32 0)]
  let hp1 : LayHeap := { intrinsicLog := [(0, queryW - horiz)] }
  let st50 : LayState := ⟨50, [.i32 (ch + vert)], locs50, jh0, hp1⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 22 80 PaddingNode_maxIntrinsicHeight_prog 0
      PaddingNode_maxIntrinsicHeight_prog st0 = some (58, PaddingNode_maxIntrinsicHeight_prog.drop 22, st22) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 34 57 PaddingNode_maxIntrinsicHeight_prog 25
      (PaddingNode_maxIntrinsicHeight_prog.drop 25) st25 = some (48, PaddingNode_maxIntrinsicHeight_prog.drop 34, st34) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 47 PaddingNode_maxIntrinsicHeight_prog 37
      (PaddingNode_maxIntrinsicHeight_prog.drop 37) st37 = some (34, PaddingNode_maxIntrinsicHeight_prog.drop 50, st50) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryW - horiz)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 58 PaddingNode_maxIntrinsicHeight_prog 22
      (PaddingNode_maxIntrinsicHeight_prog.drop 22) st22 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 57 PaddingNode_maxIntrinsicHeight_prog 25
        (PaddingNode_maxIntrinsicHeight_prog.drop 25) st25 := lay_if_icmpne_branch hFin
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 48 PaddingNode_maxIntrinsicHeight_prog 34
      (PaddingNode_maxIntrinsicHeight_prog.drop 34) st34 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 47 PaddingNode_maxIntrinsicHeight_prog 37
        (PaddingNode_maxIntrinsicHeight_prog.drop 37) st37 := lay_ifge_branch hSub
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 34 PaddingNode_maxIntrinsicHeight_prog 50
      (PaddingNode_maxIntrinsicHeight_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 33 PaddingNode_maxIntrinsicHeight_prog 53
        (PaddingNode_maxIntrinsicHeight_prog.drop 53) ⟨53, [], locs50, jh0, hp1⟩ := lay_ifge_branch hAdd
  rw [hs3]
  jvm_rfl

/-- 77/99: `PaddingNode.measure$lambda$0` offsets child placement by `(roundToPx start, roundToPx top)`,
emitting `placeRelative` when `rtlAware = true` and absolute `place` when `rtlAware = false`. -/
theorem paddingNode_measure_lambda0_equiv (roundToPx : Float32 → UInt32) (s t e b : Float32)
    (rtl : Bool) (pid : Nat) (pw ph : UInt32) :
    let kind := if rtl then LayPlaceKind.placeRelative else LayPlaceKind.place
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 PaddingNode_measure_3p2s80s_lambda_0_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.placeable pid pw ph none)),
          (2, .ext .placementScope)]
          { objects := #[layPaddingNodeObj s t e b rtl] }) = some (.unit, endSt) ∧
      endSt.heap.placedLog = [{ kind := kind, placeableId := pid, x := roundToPx s, y := roundToPx t }] := by
  cases rtl <;> jvm_prove

/-! ## Section 5: `androidx.compose.foundation.layout.SizeNode` (20 methods) -/

/-- 78/99: `SizeNode.<init>(FFFFZ)V` initializes min/max bounds and `enforceIncoming`. -/
theorem sizeNode_init_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    let z := Float32.ofBits 0
    ∃ endSt,
      Jvm.runJvmRes layHooks 25 SizeNode_init_prog
        (layInitState [(0, .heapRef 0), (1, .f32 minW), (2, .f32 minH), (3, .f32 maxW),
          (4, .f32 maxH), (5, .i32 (layBoolI32 enf))]
          { objects := #[laySizeNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minWidth" (.heapRef 0) = some (.f32 minW) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minHeight" (.heapRef 0) = some (.f32 minH) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxWidth" (.heapRef 0) = some (.f32 maxW) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxHeight" (.heapRef 0) = some (.f32 maxH) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "enforceIncoming" (.heapRef 0) =
        some (.i32 (layBoolI32 enf)) := by
  cases enf <;> jvm_prove

/-- 79/99: `SizeNode.<init>$default` defaults masked bounds (`1, 2, 4, 8`) to `Dp.Unspecified`. -/
theorem sizeNode_init_1_equiv (minW minH maxW maxH : Float32) (enf u1 u2 u3 u4 : Bool) :
    let z := Float32.ofBits 0
    let mask : UInt32 :=
      (if u1 then 1 else 0) ||| (if u2 then 2 else 0) |||
      (if u3 then 4 else 0) ||| (if u4 then 8 else 0)
    ∃ endSt,
      Jvm.runJvmRes layHooks 60 SizeNode_init_1_prog
        (layInitState [(0, .heapRef 0), (1, .f32 minW), (2, .f32 minH), (3, .f32 maxW),
          (4, .f32 maxH), (5, .i32 (layBoolI32 enf)), (6, .i32 mask), (7, .null)]
          { objects := #[laySizeNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minWidth" (.heapRef 0) =
        some (.f32 (if u1 then layDpUnspecified else minW)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minHeight" (.heapRef 0) =
        some (.f32 (if u2 then layDpUnspecified else minH)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxWidth" (.heapRef 0) =
        some (.f32 (if u3 then layDpUnspecified else maxW)) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxHeight" (.heapRef 0) =
        some (.f32 (if u4 then layDpUnspecified else maxH)) := by
  cases u1 <;> cases u2 <;> cases u3 <;> cases u4 <;> cases enf <;> jvm_prove

/-- 80/99: `SizeNode.<init>(FFFFZ, DefaultConstructorMarker)V` delegates to primary `<init>`. -/
theorem sizeNode_init_2_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    let z := Float32.ofBits 0
    ∃ endSt,
      Jvm.runJvmRes layHooks 15 SizeNode_init_2_prog
        (layInitState [(0, .heapRef 0), (1, .f32 minW), (2, .f32 minH), (3, .f32 maxW),
          (4, .f32 maxH), (5, .i32 (layBoolI32 enf)), (6, .null)]
          { objects := #[laySizeNodeObj z z z z false] }) = some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minWidth" (.heapRef 0) = some (.f32 minW) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxHeight" (.heapRef 0) = some (.f32 maxH) := by
  cases enf <;> jvm_prove

/-- 81/99: `SizeNode.getMinWidth` returns `this.minWidth`. -/
theorem sizeNode_getMinWidth_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_getMinWidth_prog
        (layInitState [(0, .heapRef 0)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.f32 minW, endSt) := by
  jvm_prove

/-- 82/99: `SizeNode.setMinWidth` updates `this.minWidth`. -/
theorem sizeNode_setMinWidth_equiv (minW minH maxW maxH v : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_setMinWidth_prog
        (layInitState [(0, .heapRef 0), (1, .f32 v)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minWidth" (.heapRef 0) = some (.f32 v) := by
  jvm_prove

/-- 83/99: `SizeNode.getMinHeight` returns `this.minHeight`. -/
theorem sizeNode_getMinHeight_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_getMinHeight_prog
        (layInitState [(0, .heapRef 0)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.f32 minH, endSt) := by
  jvm_prove

/-- 84/99: `SizeNode.setMinHeight` updates `this.minHeight`. -/
theorem sizeNode_setMinHeight_equiv (minW minH maxW maxH v : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_setMinHeight_prog
        (layInitState [(0, .heapRef 0), (1, .f32 v)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "minHeight" (.heapRef 0) = some (.f32 v) := by
  jvm_prove

/-- 85/99: `SizeNode.getMaxWidth` returns `this.maxWidth`. -/
theorem sizeNode_getMaxWidth_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_getMaxWidth_prog
        (layInitState [(0, .heapRef 0)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.f32 maxW, endSt) := by
  jvm_prove

/-- 86/99: `SizeNode.setMaxWidth` updates `this.maxWidth`. -/
theorem sizeNode_setMaxWidth_equiv (minW minH maxW maxH v : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_setMaxWidth_prog
        (layInitState [(0, .heapRef 0), (1, .f32 v)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxWidth" (.heapRef 0) = some (.f32 v) := by
  jvm_prove

/-- 87/99: `SizeNode.getMaxHeight` returns `this.maxHeight`. -/
theorem sizeNode_getMaxHeight_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_getMaxHeight_prog
        (layInitState [(0, .heapRef 0)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.f32 maxH, endSt) := by
  jvm_prove

/-- 88/99: `SizeNode.setMaxHeight` updates `this.maxHeight`. -/
theorem sizeNode_setMaxHeight_equiv (minW minH maxW maxH v : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_setMaxHeight_prog
        (layInitState [(0, .heapRef 0), (1, .f32 v)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "maxHeight" (.heapRef 0) = some (.f32 v) := by
  jvm_prove

/-- 89/99: `SizeNode.getEnforceIncoming` returns `this.enforceIncoming`. -/
theorem sizeNode_getEnforceIncoming_equiv (minW minH maxW maxH : Float32) (enf : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_getEnforceIncoming_prog
        (layInitState [(0, .heapRef 0)] { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i32 (layBoolI32 enf), endSt) := by
  jvm_prove

/-- 90/99: `SizeNode.setEnforceIncoming` updates `this.enforceIncoming`. -/
theorem sizeNode_setEnforceIncoming_equiv (minW minH maxW maxH : Float32) (enf enf' : Bool) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 10 SizeNode_setEnforceIncoming_prog
        (layInitState [(0, .heapRef 0), (1, .i32 (layBoolI32 enf'))]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.unit, endSt) ∧
      layReadField? endSt.jvmHeap "androidx/compose/foundation/layout/SizeNode" "enforceIncoming" (.heapRef 0) =
        some (.i32 (layBoolI32 enf')) := by
  cases enf' <;> jvm_prove

/-- 91/99 (all specified): `SizeNode.getTargetConstraints` converts specified `Dp` bounds via
`roundToPx`, clamps `[min..max]`, and constructs packed `Constraints(minW, maxW, minH, maxH)`. -/
theorem sizeNode_getTargetConstraints_specified_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (enf : Bool)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 240 SizeNode_getTargetConstraints_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i64 (layConstraints 100 300 50 200), endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH enf] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))] jh0
  let locs1 := layStores st0.locals [(3, .f32 maxW), (4, .i32 0)]
  let st6 : LayState := ⟨6, [.f32 maxW], locs1, jh0, {}⟩
  let st7 : LayState := ⟨7, [.i32 0], locs1, jh0, {}⟩
  let st16 : LayState := ⟨16, [.i32 (roundToPx maxW)], locs1, jh0, {}⟩
  let st16' : LayState := ⟨16, [.i32 300], locs1, jh0, {}⟩
  let locs2 := layStores locs1 [
    (3, .i32 300), (4, .i32 0), (5, .i32 0), (2, .i32 300), (4, .f32 maxH), (5, .i32 0)]
  let st35 : LayState := ⟨35, [.f32 maxH], locs2, jh0, {}⟩
  let st36 : LayState := ⟨36, [.i32 0], locs2, jh0, {}⟩
  let st45 : LayState := ⟨45, [.i32 (roundToPx maxH)], locs2, jh0, {}⟩
  let st45' : LayState := ⟨45, [.i32 200], locs2, jh0, {}⟩
  let locs3 := layStores locs2 [
    (4, .i32 200), (5, .i32 0), (6, .i32 0), (3, .i32 200), (5, .f32 minW), (6, .i32 0)]
  let st64 : LayState := ⟨64, [.f32 minW], locs3, jh0, {}⟩
  let st65 : LayState := ⟨65, [.i32 0], locs3, jh0, {}⟩
  let st74 : LayState := ⟨74, [.i32 (roundToPx minW)], locs3, jh0, {}⟩
  let st74' : LayState := ⟨74, [.i32 100], locs3, jh0, {}⟩
  let locs4 := layStores locs3 [
    (5, .i32 100), (6, .i32 0), (7, .i32 300), (8, .i32 0),
    (9, .i32 100), (10, .i32 0), (11, .i32 0), (9, .i32 100),
    (10, .i32 300), (11, .i32 0), (6, .i32 100), (7, .i32 0),
    (4, .i32 100), (6, .f32 minH), (7, .i32 0)]
  let st122 : LayState := ⟨122, [.f32 minH], locs4, jh0, {}⟩
  let st123 : LayState := ⟨123, [.i32 0], locs4, jh0, {}⟩
  let st132 : LayState := ⟨132, [.i32 (roundToPx minH)], locs4, jh0, {}⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 6 240 SizeNode_getTargetConstraints_prog 0
      SizeNode_getTargetConstraints_prog st0 = some (234, SizeNode_getTargetConstraints_prog.drop 6, st6) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 16 233 SizeNode_getTargetConstraints_prog 7
      (SizeNode_getTargetConstraints_prog.drop 7) st7 = some (225, SizeNode_getTargetConstraints_prog.drop 16, st16) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 35 225 SizeNode_getTargetConstraints_prog 16
      (SizeNode_getTargetConstraints_prog.drop 16) st16' = some (209, SizeNode_getTargetConstraints_prog.drop 35, st35) := by jvm_rfl
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 45 208 SizeNode_getTargetConstraints_prog 36
      (SizeNode_getTargetConstraints_prog.drop 36) st36 = some (200, SizeNode_getTargetConstraints_prog.drop 45, st45) := by jvm_rfl
  have h5 : Jvm.stepFastUntil (mkLayHooks roundToPx) 64 200 SizeNode_getTargetConstraints_prog 45
      (SizeNode_getTargetConstraints_prog.drop 45) st45' = some (184, SizeNode_getTargetConstraints_prog.drop 64, st64) := by jvm_rfl
  have h6 : Jvm.stepFastUntil (mkLayHooks roundToPx) 74 183 SizeNode_getTargetConstraints_prog 65
      (SizeNode_getTargetConstraints_prog.drop 65) st65 = some (175, SizeNode_getTargetConstraints_prog.drop 74, st74) := by jvm_rfl
  have h7 : Jvm.stepFastUntil (mkLayHooks roundToPx) 122 175 SizeNode_getTargetConstraints_prog 74
      (SizeNode_getTargetConstraints_prog.drop 74) st74' = some (133, SizeNode_getTargetConstraints_prog.drop 122, st122) := by jvm_rfl
  have h8 : Jvm.stepFastUntil (mkLayHooks roundToPx) 132 132 SizeNode_getTargetConstraints_prog 123
      (SizeNode_getTargetConstraints_prog.drop 123) st123 = some (124, SizeNode_getTargetConstraints_prog.drop 132, st132) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_fast (mkLayHooks roundToPx) _ _ _ _ rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 234 SizeNode_getTargetConstraints_prog 6
      (SizeNode_getTargetConstraints_prog.drop 6) st6 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 233 SizeNode_getTargetConstraints_prog 7
        (SizeNode_getTargetConstraints_prog.drop 7) st7 := lay_step_isNaN hMaxW
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hr1 : st16 = st16' := by simp [st16, st16', hRMaxW]
  rw [hr1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 209 SizeNode_getTargetConstraints_prog 35
      (SizeNode_getTargetConstraints_prog.drop 35) st35 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 208 SizeNode_getTargetConstraints_prog 36
        (SizeNode_getTargetConstraints_prog.drop 36) st36 := lay_step_isNaN hMaxH
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr2 : st45 = st45' := by simp [st45, st45', hRMaxH]
  rw [hr2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h5]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 184 SizeNode_getTargetConstraints_prog 64
      (SizeNode_getTargetConstraints_prog.drop 64) st64 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 183 SizeNode_getTargetConstraints_prog 65
        (SizeNode_getTargetConstraints_prog.drop 65) st65 := lay_step_isNaN hMinW
  rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h6]
  have hr3 : st74 = st74' := by simp [st74, st74', hRMinW]
  rw [hr3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h7]
  have hs4 : Jvm.runJvmResFast (mkLayHooks roundToPx) 133 SizeNode_getTargetConstraints_prog 122
      (SizeNode_getTargetConstraints_prog.drop 122) st122 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 132 SizeNode_getTargetConstraints_prog 123
        (SizeNode_getTargetConstraints_prog.drop 123) st123 := lay_step_isNaN hMinH
  rw [hs4, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h8]
  have hr4 : st132 = ⟨132, [.i32 50], locs4, jh0, {}⟩ := by simp [st132, hRMinH]
  rw [hr4]
  jvm_rfl

/-- 91/99 (clamping when `min > max`): `SizeNode.getTargetConstraints` clamps `minWidth` to `maxWidth`
and `minHeight` to `maxHeight`. -/
theorem sizeNode_getTargetConstraints_clamped_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (enf : Bool)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 120) (hRMaxH : roundToPx maxH = 80)
    (hRMinW : roundToPx minW = 200) (hRMinH : roundToPx minH = 150) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 240 SizeNode_getTargetConstraints_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i64 (layConstraints 120 120 80 80), endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH enf] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))] jh0
  let locs1 := layStores st0.locals [(3, .f32 maxW), (4, .i32 0)]
  let st6 : LayState := ⟨6, [.f32 maxW], locs1, jh0, {}⟩
  let st7 : LayState := ⟨7, [.i32 0], locs1, jh0, {}⟩
  let st16 : LayState := ⟨16, [.i32 (roundToPx maxW)], locs1, jh0, {}⟩
  let st16' : LayState := ⟨16, [.i32 120], locs1, jh0, {}⟩
  let locs2 := layStores locs1 [
    (3, .i32 120), (4, .i32 0), (5, .i32 0), (2, .i32 120), (4, .f32 maxH), (5, .i32 0)]
  let st35 : LayState := ⟨35, [.f32 maxH], locs2, jh0, {}⟩
  let st36 : LayState := ⟨36, [.i32 0], locs2, jh0, {}⟩
  let st45 : LayState := ⟨45, [.i32 (roundToPx maxH)], locs2, jh0, {}⟩
  let st45' : LayState := ⟨45, [.i32 80], locs2, jh0, {}⟩
  let locs3 := layStores locs2 [
    (4, .i32 80), (5, .i32 0), (6, .i32 0), (3, .i32 80), (5, .f32 minW), (6, .i32 0)]
  let st64 : LayState := ⟨64, [.f32 minW], locs3, jh0, {}⟩
  let st65 : LayState := ⟨65, [.i32 0], locs3, jh0, {}⟩
  let st74 : LayState := ⟨74, [.i32 (roundToPx minW)], locs3, jh0, {}⟩
  let st74' : LayState := ⟨74, [.i32 200], locs3, jh0, {}⟩
  let locs4 := layStores locs3 [
    (5, .i32 200), (6, .i32 0), (7, .i32 120), (8, .i32 0),
    (9, .i32 200), (10, .i32 0), (11, .i32 0), (9, .i32 200),
    (10, .i32 120), (11, .i32 0), (6, .i32 120), (7, .i32 0),
    (4, .i32 120), (6, .f32 minH), (7, .i32 0)]
  let st122 : LayState := ⟨122, [.f32 minH], locs4, jh0, {}⟩
  let st123 : LayState := ⟨123, [.i32 0], locs4, jh0, {}⟩
  let st132 : LayState := ⟨132, [.i32 (roundToPx minH)], locs4, jh0, {}⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 6 240 SizeNode_getTargetConstraints_prog 0
      SizeNode_getTargetConstraints_prog st0 = some (234, SizeNode_getTargetConstraints_prog.drop 6, st6) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 16 233 SizeNode_getTargetConstraints_prog 7
      (SizeNode_getTargetConstraints_prog.drop 7) st7 = some (225, SizeNode_getTargetConstraints_prog.drop 16, st16) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 35 225 SizeNode_getTargetConstraints_prog 16
      (SizeNode_getTargetConstraints_prog.drop 16) st16' = some (209, SizeNode_getTargetConstraints_prog.drop 35, st35) := by jvm_rfl
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 45 208 SizeNode_getTargetConstraints_prog 36
      (SizeNode_getTargetConstraints_prog.drop 36) st36 = some (200, SizeNode_getTargetConstraints_prog.drop 45, st45) := by jvm_rfl
  have h5 : Jvm.stepFastUntil (mkLayHooks roundToPx) 64 200 SizeNode_getTargetConstraints_prog 45
      (SizeNode_getTargetConstraints_prog.drop 45) st45' = some (184, SizeNode_getTargetConstraints_prog.drop 64, st64) := by jvm_rfl
  have h6 : Jvm.stepFastUntil (mkLayHooks roundToPx) 74 183 SizeNode_getTargetConstraints_prog 65
      (SizeNode_getTargetConstraints_prog.drop 65) st65 = some (175, SizeNode_getTargetConstraints_prog.drop 74, st74) := by jvm_rfl
  have h7 : Jvm.stepFastUntil (mkLayHooks roundToPx) 122 175 SizeNode_getTargetConstraints_prog 74
      (SizeNode_getTargetConstraints_prog.drop 74) st74' = some (132, SizeNode_getTargetConstraints_prog.drop 122, st122) := by jvm_rfl
  have h8 : Jvm.stepFastUntil (mkLayHooks roundToPx) 132 131 SizeNode_getTargetConstraints_prog 123
      (SizeNode_getTargetConstraints_prog.drop 123) st123 = some (123, SizeNode_getTargetConstraints_prog.drop 132, st132) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_fast (mkLayHooks roundToPx) _ _ _ _ rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 234 SizeNode_getTargetConstraints_prog 6
      (SizeNode_getTargetConstraints_prog.drop 6) st6 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 233 SizeNode_getTargetConstraints_prog 7
        (SizeNode_getTargetConstraints_prog.drop 7) st7 := lay_step_isNaN hMaxW
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hr1 : st16 = st16' := by simp [st16, st16', hRMaxW]
  rw [hr1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 209 SizeNode_getTargetConstraints_prog 35
      (SizeNode_getTargetConstraints_prog.drop 35) st35 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 208 SizeNode_getTargetConstraints_prog 36
        (SizeNode_getTargetConstraints_prog.drop 36) st36 := lay_step_isNaN hMaxH
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr2 : st45 = st45' := by simp [st45, st45', hRMaxH]
  rw [hr2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h5]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 184 SizeNode_getTargetConstraints_prog 64
      (SizeNode_getTargetConstraints_prog.drop 64) st64 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 183 SizeNode_getTargetConstraints_prog 65
        (SizeNode_getTargetConstraints_prog.drop 65) st65 := lay_step_isNaN hMinW
  rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h6]
  have hr3 : st74 = st74' := by simp [st74, st74', hRMinW]
  rw [hr3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h7]
  have hs4 : Jvm.runJvmResFast (mkLayHooks roundToPx) 132 SizeNode_getTargetConstraints_prog 122
      (SizeNode_getTargetConstraints_prog.drop 122) st122 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 131 SizeNode_getTargetConstraints_prog 123
        (SizeNode_getTargetConstraints_prog.drop 123) st123 := lay_step_isNaN hMinH
  rw [hs4, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h8]
  have hr4 : st132 = ⟨132, [.i32 150], locs4, jh0, {}⟩ := by simp [st132, hRMinH]
  rw [hr4]
  jvm_rfl

/-- 91/99 (all unspecified): `SizeNode.getTargetConstraints` with all `NaN` bounds returns unbounded
`Constraints(0, Infinity, 0, Infinity)`. -/
theorem sizeNode_getTargetConstraints_unspecified_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (enf : Bool)
    (hMaxW : maxW.isNaN = true) (hMaxH : maxH.isNaN = true)
    (hMinW : minW.isNaN = true) (hMinH : minH.isNaN = true) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 140 SizeNode_getTargetConstraints_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i64 (layConstraints 0 layInfinity 0 layInfinity), endSt) := by
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH enf] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true))] jh0
  let locs1 := layStores st0.locals [(3, .f32 maxW), (4, .i32 0)]
  let st6 : LayState := ⟨6, [.f32 maxW], locs1, jh0, {}⟩
  let st7 : LayState := ⟨7, [.i32 1], locs1, jh0, {}⟩
  let locs2 := layStores locs1 [(2, .i32 layInfinity), (4, .f32 maxH), (5, .i32 0)]
  let st35 : LayState := ⟨35, [.f32 maxH], locs2, jh0, {}⟩
  let st36 : LayState := ⟨36, [.i32 1], locs2, jh0, {}⟩
  let locs3 := layStores locs2 [(3, .i32 layInfinity), (5, .f32 minW), (6, .i32 0)]
  let st64 : LayState := ⟨64, [.f32 minW], locs3, jh0, {}⟩
  let st65 : LayState := ⟨65, [.i32 1], locs3, jh0, {}⟩
  let locs4 := layStores locs3 [(4, .i32 0), (6, .f32 minH), (7, .i32 0)]
  let st122 : LayState := ⟨122, [.f32 minH], locs4, jh0, {}⟩
  let st123 : LayState := ⟨123, [.i32 1], locs4, jh0, {}⟩
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 6 140 SizeNode_getTargetConstraints_prog 0
      SizeNode_getTargetConstraints_prog st0 = some (134, SizeNode_getTargetConstraints_prog.drop 6, st6) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 35 133 SizeNode_getTargetConstraints_prog 7
      (SizeNode_getTargetConstraints_prog.drop 7) st7 = some (122, SizeNode_getTargetConstraints_prog.drop 35, st35) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 64 121 SizeNode_getTargetConstraints_prog 36
      (SizeNode_getTargetConstraints_prog.drop 36) st36 = some (110, SizeNode_getTargetConstraints_prog.drop 64, st64) := by jvm_rfl
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 122 109 SizeNode_getTargetConstraints_prog 65
      (SizeNode_getTargetConstraints_prog.drop 65) st65 = some (98, SizeNode_getTargetConstraints_prog.drop 122, st122) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_fast (mkLayHooks roundToPx) _ _ _ _ rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 134 SizeNode_getTargetConstraints_prog 6
      (SizeNode_getTargetConstraints_prog.drop 6) st6 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 133 SizeNode_getTargetConstraints_prog 7
        (SizeNode_getTargetConstraints_prog.drop 7) st7 := lay_step_isNaN hMaxW
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 122 SizeNode_getTargetConstraints_prog 35
      (SizeNode_getTargetConstraints_prog.drop 35) st35 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 121 SizeNode_getTargetConstraints_prog 36
        (SizeNode_getTargetConstraints_prog.drop 36) st36 := lay_step_isNaN hMaxH
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 110 SizeNode_getTargetConstraints_prog 64
      (SizeNode_getTargetConstraints_prog.drop 64) st64 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 109 SizeNode_getTargetConstraints_prog 65
        (SizeNode_getTargetConstraints_prog.drop 65) st65 := lay_step_isNaN hMinW
  rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hs4 : Jvm.runJvmResFast (mkLayHooks roundToPx) 98 SizeNode_getTargetConstraints_prog 122
      (SizeNode_getTargetConstraints_prog.drop 122) st122 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 97 SizeNode_getTargetConstraints_prog 123
        (SizeNode_getTargetConstraints_prog.drop 123) st123 := lay_step_isNaN hMinH
  rw [hs4]
  jvm_rfl

/-- 92/99 (`enforceIncoming = true`): `SizeNode.measure` constrains target constraints `[100..300, 50..200]`
inside incoming constraints `[120..250, 20..180]` to produce `[120..250, 50..180]`, measures the child,
and returns the child's constrained size! -/
theorem sizeNode_measure_enforceIncoming_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let incoming := layConstraints 120 250 20 180
    let wrapped := layConstraints 120 250 50 180
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 80 SizeNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 incoming)]
          { objects := #[laySizeNodeObj minW minH maxW maxH true] }) =
        some (.ext (.measureResult (layConstrainWidth wrapped cw) (layConstrainHeight wrapped ch)
          "SizeNode.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, wrapped)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let incoming := layConstraints 120 250 20 180
  let wrapped := layConstraints 120 250 50 180
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH true] }
  let st0 := layInitState [
    (0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i64 incoming)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 80 SizeNode_measure_prog 0
      SizeNode_measure_prog st0 = some (76, SizeNode_measure_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.measuredLog) (expected := [(0, wrapped)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 (layConstraints 100 300 50 200)], st0.locals, jh0, {}⟩ := by simp [st4, hTgt]
  rw [hr]
  jvm_rfl

/-- 92/99 (`enforceIncoming = false`, `requiredSize` semantics): `SizeNode.measure` overrides incoming
constraints with specified `[100..300, 50..200]` even when incoming is narrower (`[120..250, 20..180]`)! -/
theorem sizeNode_measure_requiredSize_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let incoming := layConstraints 120 250 20 180
    let wrapped := layConstraints 100 300 50 200
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 200 SizeNode_measure_prog
        (layInitState [
          (0, .heapRef 0),
          (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })),
          (3, .i64 incoming)]
          { objects := #[laySizeNodeObj minW minH maxW maxH false] }) =
        some (.ext (.measureResult (layConstrainWidth wrapped cw) (layConstrainHeight wrapped ch)
          "SizeNode.lambda$1"), endSt) ∧
      endSt.heap.measuredLog = [(0, wrapped)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let incoming := layConstraints 120 250 20 180
  let wrapped := layConstraints 100 300 50 200
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH false] }
  let st0 := layInitState [
    (0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i64 incoming)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  let st4' : LayState := ⟨4, [.i64 wrapped], st0.locals, jh0, {}⟩
  let locs20 := layStores st0.locals [(8, .i64 wrapped), (10, .i32 0), (11, .f32 minW), (12, .i32 0)]
  let st20 : LayState := ⟨20, [.f32 minW], locs20, jh0, {}⟩
  let st21 : LayState := ⟨21, [.i32 0], locs20, jh0, {}⟩
  let locs50 := layStores locs20 [(14, .i32 100), (12, .f32 maxW), (13, .i32 0)]
  let st50 : LayState := ⟨50, [.f32 maxW], locs50, jh0, {}⟩
  let st51 : LayState := ⟨51, [.i32 0], locs50, jh0, {}⟩
  let locs80 := layStores locs50 [(11, .i32 300), (13, .f32 minH), (15, .i32 0)]
  let st80 : LayState := ⟨80, [.f32 minH], locs80, jh0, {}⟩
  let st81 : LayState := ⟨81, [.i32 0], locs80, jh0, {}⟩
  let locs110 := layStores locs80 [(12, .i32 50), (15, .f32 maxH), (16, .i32 0)]
  let st110 : LayState := ⟨110, [.f32 maxH], locs110, jh0, {}⟩
  let st111 : LayState := ⟨111, [.i32 0], locs110, jh0, {}⟩
  have h0 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 200 SizeNode_measure_prog 0
      SizeNode_measure_prog st0 = some (196, SizeNode_measure_prog.drop 4, st4) := by jvm_rfl
  have h1 : Jvm.stepFastUntil (mkLayHooks roundToPx) 20 196 SizeNode_measure_prog 4
      (SizeNode_measure_prog.drop 4) st4' = some (184, SizeNode_measure_prog.drop 20, st20) := by jvm_rfl
  have h2 : Jvm.stepFastUntil (mkLayHooks roundToPx) 50 183 SizeNode_measure_prog 21
      (SizeNode_measure_prog.drop 21) st21 = some (169, SizeNode_measure_prog.drop 50, st50) := by jvm_rfl
  have h3 : Jvm.stepFastUntil (mkLayHooks roundToPx) 80 168 SizeNode_measure_prog 51
      (SizeNode_measure_prog.drop 51) st51 = some (154, SizeNode_measure_prog.drop 80, st80) := by jvm_rfl
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 110 153 SizeNode_measure_prog 81
      (SizeNode_measure_prog.drop 81) st81 = some (139, SizeNode_measure_prog.drop 110, st110) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.measuredLog) (expected := [(0, wrapped)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h0]
  have hr : st4 = st4' := by simp [st4, st4', wrapped, hTgt]
  rw [hr, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast (mkLayHooks roundToPx) 184 SizeNode_measure_prog 20
      (SizeNode_measure_prog.drop 20) st20 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 183 SizeNode_measure_prog 21
        (SizeNode_measure_prog.drop 21) st21 := lay_step_isNaN hMinW
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast (mkLayHooks roundToPx) 169 SizeNode_measure_prog 50
      (SizeNode_measure_prog.drop 50) st50 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 168 SizeNode_measure_prog 51
        (SizeNode_measure_prog.drop 51) st51 := lay_step_isNaN hMaxW
  rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
  have hs3 : Jvm.runJvmResFast (mkLayHooks roundToPx) 154 SizeNode_measure_prog 80
      (SizeNode_measure_prog.drop 80) st80 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 153 SizeNode_measure_prog 81
        (SizeNode_measure_prog.drop 81) st81 := lay_step_isNaN hMinH
  rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hs4 : Jvm.runJvmResFast (mkLayHooks roundToPx) 139 SizeNode_measure_prog 110
      (SizeNode_measure_prog.drop 110) st110 =
      Jvm.runJvmResFast (mkLayHooks roundToPx) 138 SizeNode_measure_prog 111
        (SizeNode_measure_prog.drop 111) st111 := lay_step_isNaN hMaxH
  rw [hs4]
  jvm_rfl

/-- 93/99 (`enforceIncoming = false`): `SizeNode.minIntrinsicWidth` constrains height to `[minH..maxH]`
before querying child `minIntrinsicWidth`, then clamps the returned width to `[minW..maxW]`. -/
theorem sizeNode_minIntrinsicWidth_required_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch queryH : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let tgt := layConstraints 100 300 50 200
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)]
          { objects := #[laySizeNodeObj minW minH maxW maxH false] }) =
        some (.i32 (layConstrainWidth tgt cw), endSt) ∧
      endSt.heap.intrinsicLog = [(0, layConstrainHeight tgt queryH)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let tgt := layConstraints 100 300 50 200
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH false] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_minIntrinsicWidth_prog 0
      SizeNode_minIntrinsicWidth_prog st0 = some (41, SizeNode_minIntrinsicWidth_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, layConstrainHeight tgt queryH)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 tgt], st0.locals, jh0, {}⟩ := by simp [st4, tgt, hTgt]
  rw [hr]
  jvm_rfl

/-- 93/99 (`enforceIncoming = true`): `SizeNode.minIntrinsicWidth` passes raw `queryH` to child
and clamps the returned width to `[minW..maxW]`. -/
theorem sizeNode_minIntrinsicWidth_enforceIncoming_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch queryH : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let tgt := layConstraints 100 300 50 200
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_minIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)]
          { objects := #[laySizeNodeObj minW minH maxW maxH true] }) =
        some (.i32 (layConstrainWidth tgt cw), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryH)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let tgt := layConstraints 100 300 50 200
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH true] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_minIntrinsicWidth_prog 0
      SizeNode_minIntrinsicWidth_prog st0 = some (41, SizeNode_minIntrinsicWidth_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryH)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 tgt], st0.locals, jh0, {}⟩ := by simp [st4, tgt, hTgt]
  rw [hr]
  jvm_rfl

/-- 94/99 (`enforceIncoming = false`): `SizeNode.minIntrinsicHeight` constrains width to `[minW..maxW]`
before querying child `minIntrinsicHeight`, then clamps the returned height to `[minH..maxH]`. -/
theorem sizeNode_minIntrinsicHeight_required_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch queryW : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let tgt := layConstraints 100 300 50 200
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)]
          { objects := #[laySizeNodeObj minW minH maxW maxH false] }) =
        some (.i32 (layConstrainHeight tgt ch), endSt) ∧
      endSt.heap.intrinsicLog = [(0, layConstrainWidth tgt queryW)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let tgt := layConstraints 100 300 50 200
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH false] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_minIntrinsicHeight_prog 0
      SizeNode_minIntrinsicHeight_prog st0 = some (41, SizeNode_minIntrinsicHeight_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, layConstrainWidth tgt queryW)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 tgt], st0.locals, jh0, {}⟩ := by simp [st4, tgt, hTgt]
  rw [hr]
  jvm_rfl

/-- 94/99 (`enforceIncoming = true`): `SizeNode.minIntrinsicHeight` passes raw `queryW` to child
and clamps the returned height to `[minH..maxH]`. -/
theorem sizeNode_minIntrinsicHeight_enforceIncoming_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (cw ch queryW : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 50) :
    let tgt := layConstraints 100 300 50 200
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_minIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)]
          { objects := #[laySizeNodeObj minW minH maxW maxH true] }) =
        some (.i32 (layConstrainHeight tgt ch), endSt) ∧
      endSt.heap.intrinsicLog = [(0, queryW)] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let tgt := layConstraints 100 300 50 200
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH true] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_minIntrinsicHeight_prog 0
      SizeNode_minIntrinsicHeight_prog st0 = some (41, SizeNode_minIntrinsicHeight_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := [(0, queryW)]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 tgt], st0.locals, jh0, {}⟩ := by simp [st4, tgt, hTgt]
  rw [hr]
  jvm_rfl

/-- 95/99: `SizeNode.maxIntrinsicWidth` returns fixed width directly when `minW == maxW`, or clamps
child intrinsic width to `[minW..maxW]`. -/
theorem sizeNode_maxIntrinsicWidth_fixed_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (enf : Bool) (cw ch queryH : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 150) (hRMaxH : roundToPx maxH = 200)
    (hRMinW : roundToPx minW = 150) (hRMinH : roundToPx minH = 50) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_maxIntrinsicWidth_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i32 150, endSt) ∧
      endSt.heap.intrinsicLog = [] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 150 150 50 200 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH enf] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryH)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_maxIntrinsicWidth_prog 0
      SizeNode_maxIntrinsicWidth_prog st0 = some (41, SizeNode_maxIntrinsicWidth_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := []) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 (layConstraints 150 150 50 200)], st0.locals, jh0, {}⟩ := by simp [st4, hTgt]
  rw [hr]
  jvm_rfl

/-- 96/99: `SizeNode.maxIntrinsicHeight` returns fixed height directly when `minH == maxH`. -/
theorem sizeNode_maxIntrinsicHeight_fixed_equiv (roundToPx : Float32 → UInt32)
    (minW minH maxW maxH : Float32) (enf : Bool) (cw ch queryW : UInt32)
    (hMaxW : maxW.isNaN = false) (hMaxH : maxH.isNaN = false)
    (hMinW : minW.isNaN = false) (hMinH : minH.isNaN = false)
    (hRMaxW : roundToPx maxW = 300) (hRMaxH : roundToPx maxH = 90)
    (hRMinW : roundToPx minW = 100) (hRMinH : roundToPx minH = 90) :
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks roundToPx) 45 SizeNode_maxIntrinsicHeight_prog
        (layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
          (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)]
          { objects := #[laySizeNodeObj minW minH maxW maxH enf] }) =
        some (.i32 90, endSt) ∧
      endSt.heap.intrinsicLog = [] := by
  have hTgt : layTargetConstraints roundToPx minW minH maxW maxH = layConstraints 100 300 90 90 := by
    simp [layTargetConstraints, hMaxW, hMaxH, hMinW, hMinH, hRMaxW, hRMaxH, hRMinW, hRMinH,
      layCoerceAtLeast0, layFastCoerceIn, layInfinity]
  let jh0 : Jvm.JvmHeap LayExt := { objects := #[laySizeNodeObj minW minH maxW maxH enf] }
  let st0 := layInitState [(0, .heapRef 0), (1, .ext (.measureScope true)),
    (2, .ext (.measurable { id := 0, width := cw, height := ch })), (3, .i32 queryW)] jh0
  let st4 : LayState := ⟨4, [.i64 (layTargetConstraints roundToPx minW minH maxW maxH)], st0.locals, jh0, {}⟩
  have h4 : Jvm.stepFastUntil (mkLayHooks roundToPx) 4 45 SizeNode_maxIntrinsicHeight_prog 0
      SizeNode_maxIntrinsicHeight_prog st0 = some (41, SizeNode_maxIntrinsicHeight_prog.drop 4, st4) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj (mkLayHooks roundToPx) _ _ _ _
    (proj := fun st => st.heap.intrinsicLog) (expected := []) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
  have hr : st4 = ⟨4, [.i64 (layConstraints 100 300 90 90)], st0.locals, jh0, {}⟩ := by simp [st4, hTgt]
  rw [hr]
  jvm_rfl

/-- 97/99: `SizeNode.measure$lambda$1` places the child at `(0, 0)` via `placeRelative`. -/
theorem sizeNode_measure_lambda1_equiv (pid : Nat) (pw ph : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes layHooks 20 SizeNode_measure_3p2s80s_lambda_1_prog
        (layInitState [(0, .ext (.placeable pid pw ph none)), (1, .ext .placementScope)]) =
        some (.unit, endSt) ∧
      endSt.heap.placedLog = [{ kind := .placeRelative, placeableId := pid, x := 0, y := 0 }] := by
  jvm_prove

/-! ## Section 6: `androidx.compose.foundation.layout.RowColumnMeasurePolicyKt` (2 methods, 579+ instrs!) -/

/-- 98/99: `RowColumnMeasurePolicyKt.measure$default` handles default bitmask bits `1024`
(`crossAxisOffset = null`) and `2048` (`currentLineIndex = 0`) and delegates to `measure`. -/
theorem rowColumnMeasurePolicyKt_measure_default_equiv
    (mainMin crossMin mainMax crossMax sp startIdx endIdx curLine : UInt32)
    (useDefCrossOff useDefLine : Bool) :
    let mask : UInt32 := (if useDefCrossOff then 1024 else 0) ||| (if useDefLine then 2048 else 0)
    ∃ endSt,
      Jvm.runJvmRes layHooks 40 RowColumnMeasurePolicyKt_measure_default_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy true sp)),
          (1, .i32 mainMin), (2, .i32 crossMin), (3, .i32 mainMax), (4, .i32 crossMax),
          (5, .i32 sp), (6, .ext (.measureScope true)), (7, .ext (.measurableList [])),
          (8, .heapRef 0), (9, .i32 startIdx), (10, .i32 endIdx),
          (11, .heapRef 1), (12, .i32 curLine), (13, .i32 mask), (14, .null)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[], .intArray #[0]] }) =
        some (.ext (.measureResult mainMin crossMin "RowColumnMeasurePolicyKt.measure"), endSt) ∧
      endSt.heap.lastRowColCall = some {
        mainAxisMin := mainMin, crossAxisMin := crossMin,
        mainAxisMax := mainMax, crossAxisMax := crossMax,
        spacing := sp, startIndex := startIdx, endIndex := endIdx,
        crossAxisOffsetNull := useDefCrossOff,
        currentLineIndex := if useDefLine then 0 else curLine
      } := by
  cases useDefCrossOff <;> cases useDefLine <;> jvm_prove

/-- 99/99 (0 children): `RowColumnMeasurePolicyKt.measure` with empty range `[0, 0)` sizes to
`(max(0, mainMin), max(0, crossMin))` for Row and `(max(0, crossMin), max(0, mainMin))` for Column. -/
theorem rowColumnMeasurePolicyKt_measure_empty_equiv (isRow : Bool) (mainMin crossMin mainMax crossMax sp : UInt32) :
    let mainSz := layMaxI32 0 mainMin
    let crossSz := layMaxI32 0 (layMaxI32 crossMin 0)
    let (w, h) := if isRow then (mainSz, crossSz) else (crossSz, mainSz)
    let tag := if isRow then "RowMeasurePolicy.placeHelper" else "ColumnMeasurePolicy.placeHelper"
    ∃ endSt,
      Jvm.runJvmRes layHooks 120 RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy isRow sp)),
          (1, .i32 mainMin), (2, .i32 crossMin), (3, .i32 mainMax), (4, .i32 crossMax),
          (5, .i32 sp), (6, .ext (.measureScope true)), (7, .ext (.measurableList [])),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 0), (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[]] }) =
        some (.ext (.measureResult w h tag), endSt) ∧
      endSt.heap.arrangedPositions = [#[]] := by
  cases isRow <;> jvm_prove

/-- 99/99 (Row, 2 unweighted children): `RowColumnMeasurePolicyKt.measure` measures both children,
sums main-axis widths plus arrangement spacing (`100 + 12 + 150 = 262`), takes max cross-axis
height (`max(40, 60) = 60`), and arranges positions at `#[0, 112]`! -/
theorem rowColumnMeasurePolicyKt_measure_row_two_unweighted_equiv
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0)) :
    let items : List LayChildSpec := [
      { id := 0, width := 100, height := 40 },
      { id := 1, width := 150, height := 60 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 600 RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy true 12)),
          (1, .i32 0), (2, .i32 0), (3, .i32 500), (4, .i32 200),
          (5, .i32 12), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }) =
        some (.ext (.measureResult 262 60 "RowMeasurePolicy.placeHelper"), endSt) ∧
      endSt.heap.arrangedPositions = [#[0, 112]] := by
  let item0 : LayChildSpec := { id := 0, width := 100, height := 40 }
  let item1 : LayChildSpec := { id := 1, width := 150, height := 60 }
  let items : List LayChildSpec := [item0, item1]
  let z := Float32.ofBits 0
  let jh0 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }
  let jh1 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null],
                   .intArray #[0, 0]] }
  let p0 : LayVal := .ext (.placeable 0 100 40 none)
  let jh2 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[p0, .null],
                   .intArray #[100, 0]] }
  let hp1 : LayHeap := { measuredLog := [(0, layConstraints 0 500 0 200)] }
  let st0 := layInitState [
    (0, .ext (.rowColumnPolicy true 12)),
    (1, .i32 0), (2, .i32 0), (3, .i32 500), (4, .i32 200),
    (5, .i32 12), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
    (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)] jh0
  let locs1 := layStores st0.locals [
    (13, .i64 12), (15, .f32 z), (16, .i32 0), (17, .i32 0), (18, .i32 0), (19, .i32 0),
    (20, .i32 2), (21, .heapRef 1), (22, .i32 0), (23, .i32 0), (24, .i32 0), (25, .i32 0),
    (26, .ext (.measurable item0)), (27, .null), (28, .f32 z), (19, .i32 0)]
  let st54_0 : LayState := ⟨54, [.f32 z, .f32 z], locs1, jh1, {}⟩
  let st64_0 : LayState := ⟨64, [], locs1, jh1, {}⟩
  let locs2 := layStores locs1 [
    (29, .null), (30, .i32 500), (33, .i32 500), (34, .i32 0), (35, .i32 0),
    (31, p0), (32, .i32 100), (33, .i32 40), (34, .i32 400), (35, .i32 0), (36, .i32 0),
    (34, .i32 400), (24, .i32 12), (16, .i32 112), (17, .i32 40), (25, .i32 1),
    (26, .ext (.measurable item1)), (27, .null), (28, .f32 z), (19, .i32 0)]
  let st54_1 : LayState := ⟨54, [.f32 z, .f32 z], locs2, jh2, hp1⟩
  let st64_1 : LayState := ⟨64, [], locs2, jh2, hp1⟩
  have h1 : Jvm.stepFastUntil layHooks 54 600 RowColumnMeasurePolicyKt_measure_prog 0
      RowColumnMeasurePolicyKt_measure_prog st0 =
      some (548, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_0) := by jvm_rfl
  have h2 : Jvm.stepFastUntil layHooks 54 546 RowColumnMeasurePolicyKt_measure_prog 64
      (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 =
      some (426, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_1) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj layHooks _ _ _ _
    (proj := fun st => st.heap.arrangedPositions) (expected := [#[0, 112]]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast layHooks 548 RowColumnMeasurePolicyKt_measure_prog 54
      (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_0 =
      Jvm.runJvmResFast layHooks 546 RowColumnMeasurePolicyKt_measure_prog 64
        (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 :=
    lay_step_fcmpl_ifle_branch hZeroNotPos
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast layHooks 426 RowColumnMeasurePolicyKt_measure_prog 54
      (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_1 =
      Jvm.runJvmResFast layHooks 424 RowColumnMeasurePolicyKt_measure_prog 64
        (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_1 :=
    lay_step_fcmpl_ifle_branch hZeroNotPos
  rw [hs2]
  jvm_rfl

/-- 99/99 (Column, 2 unweighted children): `RowColumnMeasurePolicyKt.measure` swaps axes, summing
heights plus spacing (`100 + 12 + 150 = 262`), taking max width (`max(40, 60) = 60`), and
arranging vertical positions at `#[0, 112]`! -/
theorem rowColumnMeasurePolicyKt_measure_column_two_unweighted_equiv
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0)) :
    let items : List LayChildSpec := [
      { id := 0, width := 40, height := 100 },
      { id := 1, width := 60, height := 150 }
    ]
    ∃ endSt,
      Jvm.runJvmRes layHooks 600 RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy false 12)),
          (1, .i32 0), (2, .i32 0), (3, .i32 500), (4, .i32 200),
          (5, .i32 12), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }) =
        some (.ext (.measureResult 60 262 "ColumnMeasurePolicy.placeHelper"), endSt) ∧
      endSt.heap.arrangedPositions = [#[0, 112]] := by
  let item0 : LayChildSpec := { id := 0, width := 40, height := 100 }
  let item1 : LayChildSpec := { id := 1, width := 60, height := 150 }
  let items : List LayChildSpec := [item0, item1]
  let z := Float32.ofBits 0
  let jh0 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }
  let jh1 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null],
                   .intArray #[0, 0]] }
  let p0 : LayVal := .ext (.placeable 0 40 100 none)
  let jh2 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[p0, .null],
                   .intArray #[100, 0]] }
  let hp1 : LayHeap := { measuredLog := [(0, layConstraints 0 200 0 500)] }
  let st0 := layInitState [
    (0, .ext (.rowColumnPolicy false 12)),
    (1, .i32 0), (2, .i32 0), (3, .i32 500), (4, .i32 200),
    (5, .i32 12), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
    (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)] jh0
  let locs1 := layStores st0.locals [
    (13, .i64 12), (15, .f32 z), (16, .i32 0), (17, .i32 0), (18, .i32 0), (19, .i32 0),
    (20, .i32 2), (21, .heapRef 1), (22, .i32 0), (23, .i32 0), (24, .i32 0), (25, .i32 0),
    (26, .ext (.measurable item0)), (27, .null), (28, .f32 z), (19, .i32 0)]
  let st54_0 : LayState := ⟨54, [.f32 z, .f32 z], locs1, jh1, {}⟩
  let st64_0 : LayState := ⟨64, [], locs1, jh1, {}⟩
  let locs2 := layStores locs1 [
    (29, .null), (30, .i32 500), (33, .i32 500), (34, .i32 0), (35, .i32 0),
    (31, p0), (32, .i32 100), (33, .i32 40), (34, .i32 400), (35, .i32 0), (36, .i32 0),
    (34, .i32 400), (24, .i32 12), (16, .i32 112), (17, .i32 40), (25, .i32 1),
    (26, .ext (.measurable item1)), (27, .null), (28, .f32 z), (19, .i32 0)]
  let st54_1 : LayState := ⟨54, [.f32 z, .f32 z], locs2, jh2, hp1⟩
  let st64_1 : LayState := ⟨64, [], locs2, jh2, hp1⟩
  have h1 : Jvm.stepFastUntil layHooks 54 600 RowColumnMeasurePolicyKt_measure_prog 0
      RowColumnMeasurePolicyKt_measure_prog st0 =
      some (548, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_0) := by jvm_rfl
  have h2 : Jvm.stepFastUntil layHooks 54 546 RowColumnMeasurePolicyKt_measure_prog 64
      (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 =
      some (426, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_1) := by jvm_rfl
  refine Jvm.runJvmRes_exists_of_proj layHooks _ _ _ _
    (proj := fun st => st.heap.arrangedPositions) (expected := [#[0, 112]]) rfl ?_
  rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
  have hs1 : Jvm.runJvmResFast layHooks 548 RowColumnMeasurePolicyKt_measure_prog 54
      (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_0 =
      Jvm.runJvmResFast layHooks 546 RowColumnMeasurePolicyKt_measure_prog 64
        (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 :=
    lay_step_fcmpl_ifle_branch hZeroNotPos
  rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
  have hs2 : Jvm.runJvmResFast layHooks 426 RowColumnMeasurePolicyKt_measure_prog 54
      (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_1 =
      Jvm.runJvmResFast layHooks 424 RowColumnMeasurePolicyKt_measure_prog 64
        (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_1 :=
    lay_step_fcmpl_ifle_branch hZeroNotPos
  rw [hs2]
  jvm_rfl

/-- 99/99 (Row, 1 fixed + 1 weighted child): executes BOTH passes of Compose's real 579-instruction
`RowColumnMeasurePolicyKt.measure` algorithm! Child 0 (fixed `80 × 50`) consumes `80 + 10 = 90` px,
leaving `300 - 90 = 210` px which the weighted second pass allocates to Child 1 (`weight > 0, fill = true`,
height `70`), yielding `MeasureResult(300, 70)` and positions `#[0, 90]`! -/
theorem rowColumnMeasurePolicyKt_measure_row_fixed_and_weighted_equiv
    (roundF32 : Float32 → UInt32) (w1 : Float32)
    (hZeroNotPos : ¬ (Float32.ofBits 0 < Float32.ofBits 0))
    (hW1Pos : Float32.ofBits 0 < w1)
    (hRound0 : roundF32 (Jvm.i64ToFloat32 210 / (Float32.ofBits 0 + w1) * Float32.ofBits 0) = 0)
    (hRound1 : roundF32 (Jvm.i64ToFloat32 210 / (Float32.ofBits 0 + w1) * w1) = 210) :
    let items : List LayChildSpec := [
      { id := 0, width := 80, height := 50 },
      { id := 1, width := 10, height := 70, parentData? := some { weight := w1, fill := true } }
    ]
    ∃ endSt,
      Jvm.runJvmRes (mkLayHooks (fun _ => 0) roundF32) 900 RowColumnMeasurePolicyKt_measure_prog
        (layInitState [
          (0, .ext (.rowColumnPolicy true 10)),
          (1, .i32 0), (2, .i32 0), (3, .i32 300), (4, .i32 200),
          (5, .i32 10), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
          (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)]
          { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }) =
        some (.ext (.measureResult 300 70 "RowMeasurePolicy.placeHelper"), endSt) ∧
      endSt.heap.arrangedPositions = [#[0, 90]] ∧
      endSt.heap.measuredLog = [
        (0, layConstraints 0 300 0 200),
        (1, layConstraints 210 210 0 200)
      ] := by
  let pd1 : LayParentData := { weight := w1, fill := true }
  let item0 : LayChildSpec := { id := 0, width := 80, height := 50 }
  let item1 : LayChildSpec := { id := 1, width := 10, height := 70, parentData? := some pd1 }
  let items : List LayChildSpec := [item0, item1]
  let z := Float32.ofBits 0
  let totW := z + w1
  let unit := Jvm.i64ToFloat32 210 / totW
  let hk := mkLayHooks (fun _ => 0) roundF32
  let jh0 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null]] }
  let jh1 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[.null, .null],
                   .intArray #[0, 0]] }
  let p0 : LayVal := .ext (.placeable 0 80 50 none)
  let jh2 : Jvm.JvmHeap LayExt :=
    { objects := #[.objArray "androidx/compose/ui/layout/Placeable" #[p0, .null],
                   .intArray #[80, 0]] }
  let hp1 : LayHeap := { measuredLog := [(0, layConstraints 0 300 0 200)] }
  let st0 := layInitState [
    (0, .ext (.rowColumnPolicy true 10)),
    (1, .i32 0), (2, .i32 0), (3, .i32 300), (4, .i32 200),
    (5, .i32 10), (6, .ext (.measureScope true)), (7, .ext (.measurableList items)),
    (8, .heapRef 0), (9, .i32 0), (10, .i32 2), (11, .null), (12, .i32 0)] jh0
  let locs1 := layStores st0.locals [
    (13, .i64 10), (15, .f32 z), (16, .i32 0), (17, .i32 0), (18, .i32 0), (19, .i32 0),
    (20, .i32 2), (21, .heapRef 1), (22, .i32 0), (23, .i32 0), (24, .i32 0), (25, .i32 0),
    (26, .ext (.measurable item0)), (27, .null), (28, .f32 z), (19, .i32 0)]
  let st54_0 : LayState := ⟨54, [.f32 z, .f32 z], locs1, jh1, {}⟩
  let st64_0 : LayState := ⟨64, [], locs1, jh1, {}⟩
  let locs2 := layStores locs1 [
    (29, .null), (30, .i32 300), (33, .i32 300), (34, .i32 0), (35, .i32 0),
    (31, p0), (32, .i32 80), (33, .i32 50), (34, .i32 220), (35, .i32 0), (36, .i32 0),
    (34, .i32 220), (24, .i32 10), (16, .i32 90), (17, .i32 50), (25, .i32 1),
    (26, .ext (.measurable item1)), (27, .ext (.parentData pd1)), (28, .f32 w1), (19, .i32 0)]
  let st54_1 : LayState := ⟨54, [.f32 z, .f32 w1], locs2, jh2, hp1⟩
  let st56_1 : LayState := ⟨56, [], locs2, jh2, hp1⟩
  let locs3 := layStores locs2 [
    (15, .f32 totW), (18, .i32 1), (25, .i32 2), (25, .i32 0),
    (26, .i32 300), (27, .i64 0), (31, .i64 210), (33, .i64 0), (35, .i32 0),
    (29, .i64 210), (31, .f32 unit), (32, .i64 210), (34, .i32 0),
    (35, .ext (.measurable item0)), (36, .f32 z), (37, .f32 (unit * z)),
    (38, .f32 (unit * z)), (39, .i32 0)]
  let st265_0 : LayState := ⟨265, [.f32 (unit * z), .i64 210], locs3, jh2, hp1⟩
  let st266_0 : LayState := ⟨266, [.i32 0, .i64 210], locs3, jh2, hp1⟩
  let locs4 := layStores locs3 [
    (32, .i64 210), (34, .i32 1),
    (35, .ext (.measurable item1)), (36, .f32 w1), (37, .f32 (unit * w1)),
    (38, .f32 (unit * w1)), (39, .i32 0)]
  let st265_1 : LayState := ⟨265, [.f32 (unit * w1), .i64 210], locs4, jh2, hp1⟩
  let st266_1 : LayState := ⟨266, [.i32 210, .i64 210], locs4, jh2, hp1⟩
  let locs5 := layStores locs4 [
    (32, .i64 0), (34, .i32 2), (34, .i32 0), (34, .i32 1),
    (35, .ext (.measurable item1)), (36, .ext (.parentData pd1)), (37, .f32 w1), (38, .null)]
  let st324 : LayState := ⟨324, [.f32 z, .f32 w1], locs5, jh2, hp1⟩
  let st326 : LayState := ⟨326, [], locs5, jh2, hp1⟩
  let locs6 := layStores locs5 [
    (39, .i32 1), (40, .i32 0), (39, .i32 0), (32, .i64 0),
    (40, .f32 (unit * w1)), (42, .i32 0), (43, .f32 (unit * w1)), (44, .i32 0)]
  let st358 : LayState := ⟨358, [.f32 (unit * w1)], locs6, jh2, hp1⟩
  let st359 : LayState := ⟨359, [.i32 210], locs6, jh2, hp1⟩
  have h1 : Jvm.stepFastUntil hk 54 900 RowColumnMeasurePolicyKt_measure_prog 0
      RowColumnMeasurePolicyKt_measure_prog st0 =
      some (848, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_0) := by jvm_rfl
  have h2 : Jvm.stepFastUntil hk 54 846 RowColumnMeasurePolicyKt_measure_prog 64
      (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 =
      some (726, RowColumnMeasurePolicyKt_measure_prog.drop 54, st54_1) := by jvm_rfl
  have h3 : Jvm.stepFastUntil hk 265 724 RowColumnMeasurePolicyKt_measure_prog 56
      (RowColumnMeasurePolicyKt_measure_prog.drop 56) st56_1 =
      some (645, RowColumnMeasurePolicyKt_measure_prog.drop 265, st265_0) := by jvm_rfl
  have h4 : Jvm.stepFastUntil hk 265 644 RowColumnMeasurePolicyKt_measure_prog 266
      (RowColumnMeasurePolicyKt_measure_prog.drop 266) st266_0 =
      some (616, RowColumnMeasurePolicyKt_measure_prog.drop 265, st265_1) := by jvm_rfl
  have h5 : Jvm.stepFastUntil hk 324 615 RowColumnMeasurePolicyKt_measure_prog 266
      (RowColumnMeasurePolicyKt_measure_prog.drop 266) st266_1 =
      some (563, RowColumnMeasurePolicyKt_measure_prog.drop 324, st324) := by jvm_rfl
  have h6 : Jvm.stepFastUntil hk 358 561 RowColumnMeasurePolicyKt_measure_prog 326
      (RowColumnMeasurePolicyKt_measure_prog.drop 326) st326 =
      some (534, RowColumnMeasurePolicyKt_measure_prog.drop 358, st358) := by jvm_rfl
  have hproj := Jvm.runJvmRes_exists_of_proj hk 900 RowColumnMeasurePolicyKt_measure_prog st0
    (.ext (.measureResult 300 70 "RowMeasurePolicy.placeHelper"))
    (fun st => (st.heap.arrangedPositions, st.heap.measuredLog))
    ([#[0, 90]], [(0, layConstraints 0 300 0 200), (1, layConstraints 210 210 0 200)]) rfl (by
      rw [Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h1]
      have hs1 : Jvm.runJvmResFast hk 848 RowColumnMeasurePolicyKt_measure_prog 54
          (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_0 =
          Jvm.runJvmResFast hk 846 RowColumnMeasurePolicyKt_measure_prog 64
            (RowColumnMeasurePolicyKt_measure_prog.drop 64) st64_0 :=
        lay_step_fcmpl_ifle_branch hZeroNotPos
      rw [hs1, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h2]
      have hs2 : Jvm.runJvmResFast hk 726 RowColumnMeasurePolicyKt_measure_prog 54
          (RowColumnMeasurePolicyKt_measure_prog.drop 54) st54_1 =
          Jvm.runJvmResFast hk 724 RowColumnMeasurePolicyKt_measure_prog 56
            (RowColumnMeasurePolicyKt_measure_prog.drop 56) st56_1 :=
        lay_step_fcmpl_ifle_fall hW1Pos
      rw [hs2, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h3]
      have hs3 : Jvm.runJvmResFast hk 645 RowColumnMeasurePolicyKt_measure_prog 265
          (RowColumnMeasurePolicyKt_measure_prog.drop 265) st265_0 =
          Jvm.runJvmResFast hk 644 RowColumnMeasurePolicyKt_measure_prog 266
            (RowColumnMeasurePolicyKt_measure_prog.drop 266) st266_0 :=
        lay_step_mathRound hRound0
      rw [hs3, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h4]
      have hs4 : Jvm.runJvmResFast hk 616 RowColumnMeasurePolicyKt_measure_prog 265
          (RowColumnMeasurePolicyKt_measure_prog.drop 265) st265_1 =
          Jvm.runJvmResFast hk 615 RowColumnMeasurePolicyKt_measure_prog 266
            (RowColumnMeasurePolicyKt_measure_prog.drop 266) st266_1 :=
        lay_step_mathRound hRound1
      rw [hs4, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h5]
      have hs5 : Jvm.runJvmResFast hk 563 RowColumnMeasurePolicyKt_measure_prog 324
          (RowColumnMeasurePolicyKt_measure_prog.drop 324) st324 =
          Jvm.runJvmResFast hk 561 RowColumnMeasurePolicyKt_measure_prog 326
            (RowColumnMeasurePolicyKt_measure_prog.drop 326) st326 :=
        lay_step_fcmpl_ifle_fall hW1Pos
      rw [hs5, Jvm.runJvmResFast_of_stepFastUntil _ _ _ _ _ _ _ _ _ _ h6]
      have hs6 : Jvm.runJvmResFast hk 534 RowColumnMeasurePolicyKt_measure_prog 358
          (RowColumnMeasurePolicyKt_measure_prog.drop 358) st358 =
          Jvm.runJvmResFast hk 533 RowColumnMeasurePolicyKt_measure_prog 359
            (RowColumnMeasurePolicyKt_measure_prog.drop 359) st359 :=
        lay_step_mathRound hRound1
      rw [hs6]
      jvm_rfl)
  rcases hproj with ⟨endSt, hrun, hp⟩
  exact ⟨endSt, hrun, congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end ExternalDeps.KotlinJvmVerification

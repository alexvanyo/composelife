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
import KotlinJvmBytecode
import ComposeLife.ExternalDeps.Model

namespace ExternalDeps.KotlinJvmVerification
open ExternalDeps.KotlinJvmBytecode
open ComposeLife.ExternalDeps.Model
open Jvm

/-!
# Compose Foundation `SizeKt` & Kotlin `RangesKt` JVM Bytecode Equivalence

Proves symbolic JVM bytecode equivalence starting at PC 0 for all 50 lifted methods across:
1. `androidx/compose/foundation/layout/SizeKt` (37 methods):
   - Exact modifier chain construction (`Modifier.then(SizeElement / FillElement /
     WrapContentElement / UnspecifiedConstraintsElement)`) with exact `Dp` / `Float` /
     `Alignment` / `enforceIncoming` / `InspectorInfo` arguments, including default-argument
     bitmask wrappers, `DpSize` unpacking overloads, static cache fast-paths, and `<clinit>`.
2. `kotlin/ranges/RangesKt` (1 method) & `kotlin/ranges/RangesKt__RangesKt` (12 methods):
   - Exact range construction (`ComparableRange`, `ComparableOpenEndRange`,
     `ClosedDoubleRange`, `OpenEndDoubleRange`, `ClosedFloatRange`, `OpenEndFloatRange`),
     nullable-value `contains` semantics for `ClosedRange` and `OpenEndRange`, and
     `checkStepIsPositive` validation (`Unit` when positive, `IllegalArgumentException` with
     exact formatted message when non-positive).
-/

/-! ### Domain Model & Pure Specifications -/

/-- Compose `Dp.Unspecified` (`Float.NaN`, canonical quiet NaN `0x7fc00000`). -/
def srDpUnspecified : Float32 := Float32.ofBits 2143289344

/-- Compose `1.0f` (`Float.toBits 1.0f = 0x3f800000 = 1065353216`). -/
def srOneF32 : Float32 := Float32.ofBits 1065353216

/-- Symbolic horizontal alignment (`Alignment.Horizontal`). -/
inductive SrAlignH where
  | centerHorizontally
  | start
  | custom (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic vertical alignment (`Alignment.Vertical`). -/
inductive SrAlignV where
  | centerVertically
  | top
  | custom (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic 2D alignment (`Alignment`). -/
inductive SrAlign where
  | center
  | topStart
  | custom (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic `FillElement` direction (`Direction.Horizontal`, `Direction.Vertical`, `Direction.Both`). -/
inductive SrFillDir where
  | horizontal
  | vertical
  | both
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic `WrapContentElement` specification. -/
inductive SrWrapSpec where
  | width (align : SrAlignH) (unbounded : Bool)
  | height (align : SrAlignV) (unbounded : Bool)
  | size (align : SrAlign) (unbounded : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Symbolic `InspectorInfo` lambda produced by `SizeKt` modifier builders, carrying the exact
generated `$inlined$debugInspectorInfo$1` class name and captured `Dp` arguments. -/
inductive SrInspectorInfo where
  | noInspectorInfo
  | debug1 (cls : String) (v1 : Float32)
  | debug2 (cls : String) (v1 v2 : Float32)
  | debug4 (cls : String) (v1 v2 v3 v4 : Float32)
  deriving DecidableEq, Repr, Inhabited

/-- Pure algebraic model of Compose `Modifier` chains built by `SizeKt`. -/
inductive SrModifier where
  | base (id : Nat)
  | sizeElement (minW minH maxW maxH : Float32) (enforceIncoming : Bool) (inspector : SrInspectorInfo)
  | fillElement (dir : SrFillDir) (fraction : Float32)
  | wrapContentElement (spec : SrWrapSpec)
  | unspecifiedConstraintsElement (minW minH : Float32)
  | combined (outer inner : SrModifier)
  deriving DecidableEq, Repr, Inhabited

/-- Exact `FillElement` modifier selected by `SizeKt.fillMax*` (uses cached `1.0f` element when
`fraction == 1.0f` and `!(fraction < 1.0f)`). -/
def srFillModifier (dir : SrFillDir) (mod : SrModifier) (fraction : Float32) : SrModifier :=
  .combined mod
    (.fillElement dir (if !(decide (fraction < srOneF32)) && (fraction == srOneF32) then srOneF32 else fraction))

/-- Domain extension values for `SizeKt` and `RangesKt` JVM bytecode verification. -/
inductive SizeRangesExt where
  | modifier (m : SrModifier)
  | inspectorInfo (info : SrInspectorInfo)
  | alignH (a : SrAlignH)
  | alignV (a : SrAlignV)
  | align (a : SrAlign)
  | dpCompanion
  | fillElementCompanion
  | wrapContentElementCompanion
  | alignmentCompanion
  | comparable (key : Int)
  | nonComparable (id : Nat)
  | symClosedRange (rid : Nat)
  | symOpenEndRange (rid : Nat)
  | numberVal (repr : String)
  deriving DecidableEq, Repr, Inhabited

/-- Explicit structural equality on `SrAlignH` for fast kernel reduction. -/
def srBeqAlignH : SrAlignH → SrAlignH → Bool
  | .centerHorizontally, .centerHorizontally => true
  | .start, .start => true
  | .custom a, .custom b => a == b
  | _, _ => false

/-- Explicit structural equality on `SrAlignV` for fast kernel reduction. -/
def srBeqAlignV : SrAlignV → SrAlignV → Bool
  | .centerVertically, .centerVertically => true
  | .top, .top => true
  | .custom a, .custom b => a == b
  | _, _ => false

/-- Explicit structural equality on `SrAlign` for fast kernel reduction. -/
def srBeqAlign : SrAlign → SrAlign → Bool
  | .center, .center => true
  | .topStart, .topStart => true
  | .custom a, .custom b => a == b
  | _, _ => false

/-- Explicit structural equality on `SizeRangesExt` (reflexive on every constructor). -/
def srBeqExt : SizeRangesExt → SizeRangesExt → Bool
  | .modifier a, .modifier b => a == b
  | .inspectorInfo a, .inspectorInfo b => a == b
  | .alignH a, .alignH b => srBeqAlignH a b
  | .alignV a, .alignV b => srBeqAlignV a b
  | .align a, .align b => srBeqAlign a b
  | .dpCompanion, .dpCompanion => true
  | .fillElementCompanion, .fillElementCompanion => true
  | .wrapContentElementCompanion, .wrapContentElementCompanion => true
  | .alignmentCompanion, .alignmentCompanion => true
  | .comparable a, .comparable b => a == b
  | .nonComparable a, .nonComparable b => a == b
  | .symClosedRange a, .symClosedRange b => a == b
  | .symOpenEndRange a, .symOpenEndRange b => a == b
  | .numberVal a, .numberVal b => a == b
  | _, _ => false

/-- Runtime configuration & symbolic range membership predicates for `SizeKt` & `RangesKt`. -/
structure SizeRangesHeap where
  debugInspectorInfoEnabled : Bool := false
  closedContains : Nat → Int → Bool := fun _ _ => false
  openEndContains : Nat → Int → Bool := fun _ _ => false
  deriving Inhabited

/-- Exact static fields initialized by `SizeKt.<clinit>`. -/
def srSizeKtStatics : List (String × String × JvmVal SizeRangesExt) :=
  [ ("androidx/compose/foundation/layout/SizeKt", "WrapContentSizeTopStart",
      .ext (.modifier (.wrapContentElement (.size .topStart false))))
  , ("androidx/compose/foundation/layout/SizeKt", "WrapContentSizeCenter",
      .ext (.modifier (.wrapContentElement (.size .center false))))
  , ("androidx/compose/foundation/layout/SizeKt", "WrapContentHeightTop",
      .ext (.modifier (.wrapContentElement (.height .top false))))
  , ("androidx/compose/foundation/layout/SizeKt", "WrapContentHeightCenter",
      .ext (.modifier (.wrapContentElement (.height .centerVertically false))))
  , ("androidx/compose/foundation/layout/SizeKt", "WrapContentWidthStart",
      .ext (.modifier (.wrapContentElement (.width .start false))))
  , ("androidx/compose/foundation/layout/SizeKt", "WrapContentWidthCenter",
      .ext (.modifier (.wrapContentElement (.width .centerHorizontally false))))
  , ("androidx/compose/foundation/layout/SizeKt", "FillWholeMaxSize",
      .ext (.modifier (.fillElement .both srOneF32)))
  , ("androidx/compose/foundation/layout/SizeKt", "FillWholeMaxHeight",
      .ext (.modifier (.fillElement .vertical srOneF32)))
  , ("androidx/compose/foundation/layout/SizeKt", "FillWholeMaxWidth",
      .ext (.modifier (.fillElement .horizontal srOneF32)))
  ]

/-- Initial JVM heap populated with `SizeKt`'s `<clinit>` static cache. -/
def srSizeKtHeap : JvmHeap SizeRangesExt :=
  { statics := srSizeKtStatics }

/-- Initial JVM state builder for `SizeKt` & `RangesKt` verification. -/
def srInitState (slots : List (Nat × JvmVal SizeRangesExt))
    (jvmHeap : JvmHeap SizeRangesExt := {})
    (heap : SizeRangesHeap := {}) : JvmState SizeRangesExt SizeRangesHeap :=
  initJvmState slots (.i32 0) heap jvmHeap

/-- Lift a nullable symbolic `Comparable` into `JvmVal SizeRangesExt`. -/
def srOptComparable : Option Int → JvmVal SizeRangesExt
  | none => .null
  | some k => .ext (.comparable k)

/-- Pure `String.valueOf(Object)` conversion for `StringBuilder.append(Object)`. -/
def srValToString? : JvmVal SizeRangesExt → Option String
  | .null => some "null"
  | .str s => some s
  | .boxedInt n => some (i32ToDecimalString n)
  | .boxedLong n => some (i64ToDecimalString n)
  | .boxedBool b => some (if b then "true" else "false")
  | .ext (.numberVal repr) => some repr
  | _ => none

private def srIsInstance (h : JvmHeap SizeRangesExt) (cls : String) (v : JvmVal SizeRangesExt) : Bool :=
  match v with
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance objCls _) => objCls == cls
    | _ => false
  | _ => false

private def srReadInspectorInfo? (h : JvmHeap SizeRangesExt) (v : JvmVal SizeRangesExt) :
    Option SrInspectorInfo :=
  match v with
  | .ext (.inspectorInfo info) => some info
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance _ fields) =>
      match (fields.find? (fun (f, _) => f == "info")).map Prod.snd with
      | some (.ext (.inspectorInfo info)) => some info
      | _ => none
    | _ => none
  | _ => none

private def srAsModifier? (h : JvmHeap SizeRangesExt) (v : JvmVal SizeRangesExt) : Option SrModifier :=
  match v with
  | .ext (.modifier m) => some m
  | .heapRef addr =>
    match h.objects.toList[addr]? with
    | some (.instance cls fields) =>
      if cls == "androidx/compose/foundation/layout/SizeElement" then
        match fields with
        | [(_, v1), (_, v2), (_, v3), (_, v4), (_, v5), (_, v6)] => do
          let minW ← v1.asF32?
          let minH ← v2.asF32?
          let maxW ← v3.asF32?
          let maxH ← v4.asF32?
          let enf ← v5.asI32?
          match v6 with
          | .ext (.inspectorInfo info) => some (.sizeElement minW minH maxW maxH (enf != 0) info)
          | _ => none
        | _ => none
      else if cls == "androidx/compose/foundation/layout/UnspecifiedConstraintsElement" then
        match fields with
        | [(_, v1), (_, v2)] => do
          let minW ← v1.asF32?
          let minH ← v2.asF32?
          some (.unspecifiedConstraintsElement minW minH)
        | _ => none
      else none
    | _ => none
  | _ => none

/-- O(1)-in-kernel detector for `androidx/compose/foundation/layout/SizeKt$...$$inlined$debugInspectorInfo$1`
(avoids 85-character `String.beq` reduction in the Lean 4.28 kernel by checking `'$'` at byte 41). -/
private def srIsDebugInspectorClass (cls : String) : Bool :=
  cls.toByteArray.data.toList[41]? == some 36

private def srStepInvokeSpecial (st : JvmState SizeRangesExt SizeRangesHeap)
    (cls method desc : String) :
    Option (JvmState SizeRangesExt SizeRangesHeap) ⊕ Option (JvmVal SizeRangesExt) :=
  if method != "<init>" then .inr none
  else if cls == "java/lang/Object" || cls == "kotlin/ranges/RangesKt___RangesKt" then
    match st.stack with
    | .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _ => .inr none
  else if srIsDebugInspectorClass cls then
    if desc == "(F)V" then
      match st.stack with
      | a :: .heapRef addr :: rest =>
        match a.asF32? with
        | some v =>
          let h' := st.jvmHeap.setFast addr (.instance cls [("info", .ext (.inspectorInfo (.debug1 cls v)))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _ => .inr none
    else if desc == "(FF)V" then
      match st.stack with
      | b :: a :: .heapRef addr :: rest =>
        match a.asF32?, b.asF32? with
        | some v1, some v2 =>
          let h' := st.jvmHeap.setFast addr (.instance cls [("info", .ext (.inspectorInfo (.debug2 cls v1 v2)))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | _, _ => .inr none
      | _ => .inr none
    else if desc == "(FFFF)V" then
      match st.stack with
      | d :: c :: b :: a :: .heapRef addr :: rest =>
        let info? : Option SrInspectorInfo := do
          let v1 ← a.asF32?
          let v2 ← b.asF32?
          let v3 ← c.asF32?
          let v4 ← d.asF32?
          some (.debug4 cls v1 v2 v3 v4)
        match info? with
        | some info =>
          let h' := st.jvmHeap.setFast addr (.instance cls [("info", .ext (.inspectorInfo info))])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        | none => .inr none
      | _ => .inr none
    else .inr none
  else if cls == "androidx/compose/foundation/layout/SizeElement" then
    match st.stack with
    | _marker :: .i32 m :: insp :: enf :: maxH :: maxW :: minH :: minW :: .heapRef addr :: rest =>
      let res? : Option (JvmHeap SizeRangesExt) := do
        let w1 ← minW.asF32?
        let h1 ← minH.asF32?
        let w2 ← maxW.asF32?
        let h2 ← maxH.asF32?
        let e ← enf.asI32?
        let info ← srReadInspectorInfo? st.jvmHeap insp
        let effMinW := if (m &&& 1) != 0 then srDpUnspecified else w1
        let effMinH := if (m &&& 2) != 0 then srDpUnspecified else h1
        let effMaxW := if (m &&& 4) != 0 then srDpUnspecified else w2
        let effMaxH := if (m &&& 8) != 0 then srDpUnspecified else h2
        some (st.jvmHeap.setFast addr (.instance "androidx/compose/foundation/layout/SizeElement"
          [ ("minWidth", .f32 effMinW), ("minHeight", .f32 effMinH),
            ("maxWidth", .f32 effMaxW), ("maxHeight", .f32 effMaxH),
            ("enforceIncoming", .i32 (e &&& 1)), ("inspectorInfo", .ext (.inspectorInfo info)) ]))
      match res? with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _marker :: insp :: enf :: maxH :: maxW :: minH :: minW :: .heapRef addr :: rest =>
      let res? : Option (JvmHeap SizeRangesExt) := do
        let w1 ← minW.asF32?
        let h1 ← minH.asF32?
        let w2 ← maxW.asF32?
        let h2 ← maxH.asF32?
        let e ← enf.asI32?
        let info ← srReadInspectorInfo? st.jvmHeap insp
        some (st.jvmHeap.setFast addr (.instance "androidx/compose/foundation/layout/SizeElement"
          [ ("minWidth", .f32 w1), ("minHeight", .f32 h1),
            ("maxWidth", .f32 w2), ("maxHeight", .f32 h2),
            ("enforceIncoming", .i32 (e &&& 1)), ("inspectorInfo", .ext (.inspectorInfo info)) ]))
      match res? with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | _ => .inr none
  else if cls == "androidx/compose/foundation/layout/UnspecifiedConstraintsElement" then
    match st.stack with
    | _marker :: minH :: minW :: .heapRef addr :: rest =>
      match minW.asF32?, minH.asF32? with
      | some w, some h =>
        if srIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("minWidth", .f32 w), ("minHeight", .f32 h)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/ComparableRange" then
    match st.stack with
    | endIncl :: start :: .heapRef addr :: rest =>
      if srIsInstance st.jvmHeap cls (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance cls [("start", start), ("endInclusive", endIncl)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/ComparableOpenEndRange" then
    match st.stack with
    | endExcl :: start :: .heapRef addr :: rest =>
      if srIsInstance st.jvmHeap cls (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance cls [("start", start), ("endExclusive", endExcl)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/ClosedDoubleRange" then
    match st.stack with
    | endIncl :: start :: .heapRef addr :: rest =>
      match start.asF64?, endIncl.asF64? with
      | some s, some e =>
        if srIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("start", .f64 s), ("endInclusive", .f64 e)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/OpenEndDoubleRange" then
    match st.stack with
    | endExcl :: start :: .heapRef addr :: rest =>
      match start.asF64?, endExcl.asF64? with
      | some s, some e =>
        if srIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("start", .f64 s), ("endExclusive", .f64 e)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/ClosedFloatRange" then
    match st.stack with
    | endIncl :: start :: .heapRef addr :: rest =>
      match start.asF32?, endIncl.asF32? with
      | some s, some e =>
        if srIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("start", .f32 s), ("endInclusive", .f32 e)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  else if cls == "kotlin/ranges/OpenEndFloatRange" then
    match st.stack with
    | endExcl :: start :: .heapRef addr :: rest =>
      match start.asF32?, endExcl.asF32? with
      | some s, some e =>
        if srIsInstance st.jvmHeap cls (.heapRef addr) then
          let h' := st.jvmHeap.setFast addr (.instance cls [("start", .f32 s), ("endExclusive", .f32 e)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
        else .inr none
      | _, _ => .inr none
    | _ => .inr none
  else if cls == "java/lang/IllegalArgumentException" then
    match st.stack with
    | .str msg :: .heapRef addr :: rest =>
      if srIsInstance st.jvmHeap cls (.heapRef addr) then
        let h' := st.jvmHeap.setFast addr (.instance cls [("detailMessage", .str msg)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | _ => .inr none
  else .inr none

private def srStepInvokeVirtual (st : JvmState SizeRangesExt SizeRangesHeap)
    (cls method _desc : String) :
    Option (JvmState SizeRangesExt SizeRangesHeap) ⊕ Option (JvmVal SizeRangesExt) :=
  if cls == "androidx/compose/ui/unit/Dp$Companion" then
    match st.stack with
    | .ext .dpCompanion :: rest =>
      if method == "getUnspecified-D9Ej5fM" then
        .inl (some { st with pc := st.pc + 1, stack := .f32 srDpUnspecified :: rest })
      else .inr none
    | _ => .inr none
  else if cls == "androidx/compose/foundation/layout/FillElement$Companion" then
    match st.stack with
    | frac :: .ext .fillElementCompanion :: rest =>
      match frac.asF32? with
      | some f =>
        if method == "width" then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.fillElement .horizontal f)) :: rest })
        else if method == "height" then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.fillElement .vertical f)) :: rest })
        else if method == "size" then
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.fillElement .both f)) :: rest })
        else .inr none
      | none => .inr none
    | _ => .inr none
  else if cls == "androidx/compose/foundation/layout/WrapContentElement$Companion" then
    match method, st.stack with
    | "width", unb :: .ext (.alignH a) :: .ext .wrapContentElementCompanion :: rest =>
      match unb.asI32? with
      | some u =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.modifier (.wrapContentElement (.width a (u != 0)))) :: rest })
      | none => .inr none
    | "height", unb :: .ext (.alignV a) :: .ext .wrapContentElementCompanion :: rest =>
      match unb.asI32? with
      | some u =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.modifier (.wrapContentElement (.height a (u != 0)))) :: rest })
      | none => .inr none
    | "size", unb :: .ext (.align a) :: .ext .wrapContentElementCompanion :: rest =>
      match unb.asI32? with
      | some u =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.modifier (.wrapContentElement (.size a (u != 0)))) :: rest })
      | none => .inr none
    | _, _ => .inr none
  else if cls == "androidx/compose/ui/Alignment$Companion" then
    match st.stack with
    | .ext .alignmentCompanion :: rest =>
      if method == "getCenterHorizontally" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignH .centerHorizontally) :: rest })
      else if method == "getStart" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignH .start) :: rest })
      else if method == "getCenterVertically" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignV .centerVertically) :: rest })
      else if method == "getTop" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.alignV .top) :: rest })
      else if method == "getCenter" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.align .center) :: rest })
      else if method == "getTopStart" then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.align .topStart) :: rest })
      else .inr none
    | _ => .inr none
  else if cls == "java/lang/StringBuilder" && method == "append" then
    match st.stack with
    | arg :: .heapRef addr :: rest =>
      match st.jvmHeap.objects.toList[addr]?, srValToString? arg with
      | some (.stringBuilder buf), some s =>
        let h' := st.jvmHeap.setFast addr (.stringBuilder (buf ++ s))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  else .inr none

private def srStepInvokeStatic (st : JvmState SizeRangesExt SizeRangesHeap)
    (cls method _desc : String) :
    Option (JvmState SizeRangesExt SizeRangesHeap) ⊕ Option (JvmVal SizeRangesExt) :=
  if cls == "androidx/compose/ui/platform/InspectableValueKt" then
    if method == "isDebugInspectorInfoEnabled" then
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.debugInspectorInfoEnabled then 1 else 0) :: st.stack })
    else if method == "getNoInspectorInfo" then
      .inl (some { st with pc := st.pc + 1, stack := .ext (.inspectorInfo .noInspectorInfo) :: st.stack })
    else .inr none
  else if cls == "androidx/compose/ui/unit/DpSize" then
    match st.stack with
    | packed :: rest =>
      match packed.asI64? with
      | some p =>
        if method == "getWidth-D9Ej5fM" then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (unpackHighF32 p) :: rest })
        else if method == "getHeight-D9Ej5fM" then
          .inl (some { st with pc := st.pc + 1, stack := .f32 (unpackLowF32 p) :: rest })
        else .inr none
      | none => .inr none
    | _ => .inr none
  else if cls == "androidx/compose/foundation/layout/SizeKt" then
    if method == "size-VpY3zN4" then
      match st.stack with
      | h :: w :: .ext (.modifier m) :: rest =>
        match w.asF32?, h.asF32? with
        | some wf, some hf =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$size-VpY3zN4$$inlined$debugInspectorInfo$1" wf hf
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement wf hf wf hf true insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "requiredSize-VpY3zN4" then
      match st.stack with
      | h :: w :: .ext (.modifier m) :: rest =>
        match w.asF32?, h.asF32? with
        | some wf, some hf =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$requiredSize-VpY3zN4$$inlined$debugInspectorInfo$1" wf hf
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement wf hf wf hf false insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "widthIn-VpY3zN4" then
      match st.stack with
      | maxW :: minW :: .ext (.modifier m) :: rest =>
        match minW.asF32?, maxW.asF32? with
        | some mn, some mx =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$widthIn-VpY3zN4$$inlined$debugInspectorInfo$1" mn mx
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement mn srDpUnspecified mx srDpUnspecified true insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "heightIn-VpY3zN4" then
      match st.stack with
      | maxH :: minH :: .ext (.modifier m) :: rest =>
        match minH.asF32?, maxH.asF32? with
        | some mn, some mx =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$heightIn-VpY3zN4$$inlined$debugInspectorInfo$1" mn mx
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement srDpUnspecified mn srDpUnspecified mx true insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "sizeIn-qDBjuR0" then
      match st.stack with
      | maxH :: maxW :: minH :: minW :: .ext (.modifier m) :: rest =>
        let res? : Option SrModifier := do
          let w1 ← minW.asF32?
          let h1 ← minH.asF32?
          let w2 ← maxW.asF32?
          let h2 ← maxH.asF32?
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug4 "androidx/compose/foundation/layout/SizeKt$sizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" w1 h1 w2 h2
            else .noInspectorInfo
          some (.combined m (.sizeElement w1 h1 w2 h2 true insp))
        match res? with
        | some mod' => .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier mod') :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "requiredWidthIn-VpY3zN4" then
      match st.stack with
      | maxW :: minW :: .ext (.modifier m) :: rest =>
        match minW.asF32?, maxW.asF32? with
        | some mn, some mx =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$requiredWidthIn-VpY3zN4$$inlined$debugInspectorInfo$1" mn mx
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement mn srDpUnspecified mx srDpUnspecified false insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "requiredHeightIn-VpY3zN4" then
      match st.stack with
      | maxH :: minH :: .ext (.modifier m) :: rest =>
        match minH.asF32?, maxH.asF32? with
        | some mn, some mx =>
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug2 "androidx/compose/foundation/layout/SizeKt$requiredHeightIn-VpY3zN4$$inlined$debugInspectorInfo$1" mn mx
            else .noInspectorInfo
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.sizeElement srDpUnspecified mn srDpUnspecified mx false insp))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else if method == "requiredSizeIn-qDBjuR0" then
      match st.stack with
      | maxH :: maxW :: minH :: minW :: .ext (.modifier m) :: rest =>
        let res? : Option SrModifier := do
          let w1 ← minW.asF32?
          let h1 ← minH.asF32?
          let w2 ← maxW.asF32?
          let h2 ← maxH.asF32?
          let insp := if st.heap.debugInspectorInfoEnabled then
            .debug4 "androidx/compose/foundation/layout/SizeKt$requiredSizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" w1 h1 w2 h2
            else .noInspectorInfo
          some (.combined m (.sizeElement w1 h1 w2 h2 false insp))
        match res? with
        | some mod' => .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier mod') :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "fillMaxWidth" then
      match st.stack with
      | frac :: .ext (.modifier m) :: rest =>
        match frac.asF32? with
        | some f =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (srFillModifier .horizontal m f)) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "fillMaxHeight" then
      match st.stack with
      | frac :: .ext (.modifier m) :: rest =>
        match frac.asF32? with
        | some f =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (srFillModifier .vertical m f)) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "fillMaxSize" then
      match st.stack with
      | frac :: .ext (.modifier m) :: rest =>
        match frac.asF32? with
        | some f =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (srFillModifier .both m f)) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "wrapContentWidth" then
      match st.stack with
      | unb :: .ext (.alignH a) :: .ext (.modifier m) :: rest =>
        match unb.asI32? with
        | some u =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.wrapContentElement (.width a (u != 0))))) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "wrapContentHeight" then
      match st.stack with
      | unb :: .ext (.alignV a) :: .ext (.modifier m) :: rest =>
        match unb.asI32? with
        | some u =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.wrapContentElement (.height a (u != 0))))) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "wrapContentSize" then
      match st.stack with
      | unb :: .ext (.align a) :: .ext (.modifier m) :: rest =>
        match unb.asI32? with
        | some u =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.wrapContentElement (.size a (u != 0))))) :: rest })
        | none => .inr none
      | _ => .inr none
    else if method == "defaultMinSize-VpY3zN4" then
      match st.stack with
      | minH :: minW :: .ext (.modifier m) :: rest =>
        match minW.asF32?, minH.asF32? with
        | some w, some h =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.modifier (.combined m (.unspecifiedConstraintsElement w h))) :: rest })
        | _, _ => .inr none
      | _ => .inr none
    else .inr none
  else .inr none

/-- Self-contained JVM hooks for `SizeKt`, `RangesKt`, and `RangesKt__RangesKt`. -/
def sizeRangesHooks : JvmHooks SizeRangesExt SizeRangesHeap where
  beqExt := srBeqExt
  isSubtypeOf subCls supCls :=
    if supCls == "kotlin/jvm/functions/Function1" && srIsDebugInspectorClass subCls then true
    else if supCls == "androidx/compose/ui/Modifier" &&
        (subCls == "androidx/compose/foundation/layout/SizeElement" ||
         subCls == "androidx/compose/foundation/layout/UnspecifiedConstraintsElement" ||
         subCls == "androidx/compose/foundation/layout/FillElement" ||
         subCls == "androidx/compose/foundation/layout/WrapContentElement") then true
    else if supCls == "kotlin/ranges/ClosedRange" &&
        (subCls == "kotlin/ranges/ComparableRange" ||
         subCls == "kotlin/ranges/ClosedDoubleRange" ||
         subCls == "kotlin/ranges/ClosedFloatRange") then true
    else if supCls == "kotlin/ranges/OpenEndRange" &&
        (subCls == "kotlin/ranges/ComparableOpenEndRange" ||
         subCls == "kotlin/ranges/OpenEndDoubleRange" ||
         subCls == "kotlin/ranges/OpenEndFloatRange") then true
    else if supCls == "kotlin/ranges/ClosedFloatingPointRange" &&
        (subCls == "kotlin/ranges/ClosedDoubleRange" ||
         subCls == "kotlin/ranges/ClosedFloatRange") then true
    else if subCls == "java/lang/IllegalArgumentException" &&
        (supCls == "java/lang/RuntimeException" ||
         supCls == "java/lang/Exception" ||
         supCls == "java/lang/Throwable") then true
    else if subCls == "kotlin/ranges/RangesKt" && supCls == "kotlin/ranges/RangesKt___RangesKt" then true
    else if subCls == "kotlin/ranges/RangesKt___RangesKt" && supCls == "kotlin/ranges/RangesKt__RangesKt" then true
    else defaultIsSubtypeOf subCls supCls
  checkCast := defaultCheckCast fun cls e =>
    match cls, e with
    | "androidx/compose/ui/Modifier", .modifier m => some (.ext (.modifier m))
    | "kotlin/jvm/functions/Function1", .inspectorInfo info => some (.ext (.inspectorInfo info))
    | "java/lang/Comparable", .comparable k => some (.ext (.comparable k))
    | "java/lang/Object", extVal => some (.ext extVal)
    | _, _ => none
  resolveStatic _st cls field _desc :=
    if cls == "androidx/compose/ui/unit/Dp" && field == "Companion" then
      some (.ext .dpCompanion)
    else if cls == "androidx/compose/foundation/layout/FillElement" && field == "Companion" then
      some (.ext .fillElementCompanion)
    else if cls == "androidx/compose/foundation/layout/WrapContentElement" && field == "Companion" then
      some (.ext .wrapContentElementCompanion)
    else if cls == "androidx/compose/ui/Alignment" && field == "Companion" then
      some (.ext .alignmentCompanion)
    else none
  stepNewClass st cls :=
    if srIsDebugInspectorClass cls then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("info", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/foundation/layout/SizeElement" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls
        [ ("minWidth", .f32 0.0), ("minHeight", .f32 0.0),
          ("maxWidth", .f32 0.0), ("maxHeight", .f32 0.0),
          ("enforceIncoming", .i32 0), ("inspectorInfo", .null) ])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "androidx/compose/foundation/layout/UnspecifiedConstraintsElement" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls
        [("minWidth", .f32 0.0), ("minHeight", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/ComparableRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .null), ("endInclusive", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/ComparableOpenEndRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .null), ("endExclusive", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/ClosedDoubleRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .f64 0.0), ("endInclusive", .f64 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/OpenEndDoubleRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .f64 0.0), ("endExclusive", .f64 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/ClosedFloatRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .f32 0.0), ("endInclusive", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "kotlin/ranges/OpenEndFloatRange" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("start", .f32 0.0), ("endExclusive", .f32 0.0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else if cls == "java/lang/IllegalArgumentException" then
      let (addr, h') := st.jvmHeap.allocFast (.instance cls [("detailMessage", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    else .inl (some { st with pc := st.pc + 1, stack := .allocRef cls :: st.stack })
  stepInvokeSpecial := srStepInvokeSpecial
  stepInvokeVirtual := srStepInvokeVirtual
  stepInvokeStatic := srStepInvokeStatic
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/Modifier", "then",
        "(Landroidx/compose/ui/Modifier;)Landroidx/compose/ui/Modifier;",
        other :: .ext (.modifier outer) :: rest =>
      match srAsModifier? st.jvmHeap other with
      | some inner =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (.combined outer inner)) :: rest })
      | none => .inr none
    | "kotlin/ranges/ClosedRange", "contains", "(Ljava/lang/Comparable;)Z",
        .ext (.comparable k) :: rangeVal :: rest =>
      match rangeVal with
      | .ext (.symClosedRange rid) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .i32 (if st.heap.closedContains rid k then 1 else 0) :: rest })
      | .heapRef addr =>
        match st.jvmHeap.objects.toList[addr]? with
        | some (.instance "kotlin/ranges/ComparableRange" fields) =>
          match (fields.find? (fun (f, _) => f == "start")).map Prod.snd,
                (fields.find? (fun (f, _) => f == "endInclusive")).map Prod.snd with
          | some (.ext (.comparable a)), some (.ext (.comparable b)) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := .i32 (if decide (a ≤ k ∧ k ≤ b) then 1 else 0) :: rest })
          | _, _ => .inr none
        | _ => .inr none
      | _ => .inr none
    | "kotlin/ranges/OpenEndRange", "contains", "(Ljava/lang/Comparable;)Z",
        .ext (.comparable k) :: rangeVal :: rest =>
      match rangeVal with
      | .ext (.symOpenEndRange rid) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .i32 (if st.heap.openEndContains rid k then 1 else 0) :: rest })
      | .heapRef addr =>
        match st.jvmHeap.objects.toList[addr]? with
        | some (.instance "kotlin/ranges/ComparableOpenEndRange" fields) =>
          match (fields.find? (fun (f, _) => f == "start")).map Prod.snd,
                (fields.find? (fun (f, _) => f == "endExclusive")).map Prod.snd with
          | some (.ext (.comparable a)), some (.ext (.comparable b)) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := .i32 (if decide (a ≤ k ∧ k < b) then 1 else 0) :: rest })
          | _, _ => .inr none
        | _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none

/-! ### Helper Lemmas for Fast Symbolic Stepping -/

private instance : HasDefaultIsZero sizeRangesHooks := ⟨rfl⟩

private theorem sr_equalsModeled_alignH (h : JvmHeap SizeRangesExt) (a : SrAlignH) :
    (JvmVal.ext (SizeRangesExt.alignH a)).equalsModeled h (fun e => srBeqExt e e) = true := by
  cases a <;> simp [JvmVal.equalsModeled, srBeqExt, srBeqAlignH]

private theorem sr_equalsModeled_alignV (h : JvmHeap SizeRangesExt) (a : SrAlignV) :
    (JvmVal.ext (SizeRangesExt.alignV a)).equalsModeled h (fun e => srBeqExt e e) = true := by
  cases a <;> simp [JvmVal.equalsModeled, srBeqExt, srBeqAlignV]

private theorem sr_equalsModeled_align (h : JvmHeap SizeRangesExt) (a : SrAlign) :
    (JvmVal.ext (SizeRangesExt.align a)).equalsModeled h (fun e => srBeqExt e e) = true := by
  cases a <;> simp [JvmVal.equalsModeled, srBeqExt, srBeqAlign]

private theorem sr_runJvmResFast_areEqual_alignH {f pc : Nat} {prog rest : List JvmInstr}
    {a b : SrAlignH} {srest : List (JvmVal SizeRangesExt)}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap} :
    runJvmResFast sizeRangesHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, .ext (.alignH b) :: .ext (.alignH a) :: srest, locs, jh, hp⟩ =
      runJvmResFast sizeRangesHooks f prog (pc + 1) rest
        ⟨pc + 1, .bool (srBeqAlignH a b) :: srest, locs, jh, hp⟩ :=
  runJvmResFast_step_of_stepInstr sizeRangesHooks rfl (by simp)
    (stepInstr_areEqual sizeRangesHooks (sr_equalsModeled_alignH jh a) (sr_equalsModeled_alignH jh b)) rfl

private theorem sr_runJvmResFast_areEqual_alignV {f pc : Nat} {prog rest : List JvmInstr}
    {a b : SrAlignV} {srest : List (JvmVal SizeRangesExt)}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap} :
    runJvmResFast sizeRangesHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, .ext (.alignV b) :: .ext (.alignV a) :: srest, locs, jh, hp⟩ =
      runJvmResFast sizeRangesHooks f prog (pc + 1) rest
        ⟨pc + 1, .bool (srBeqAlignV a b) :: srest, locs, jh, hp⟩ :=
  runJvmResFast_step_of_stepInstr sizeRangesHooks rfl (by simp)
    (stepInstr_areEqual sizeRangesHooks (sr_equalsModeled_alignV jh a) (sr_equalsModeled_alignV jh b)) rfl

private theorem sr_runJvmResFast_areEqual_align {f pc : Nat} {prog rest : List JvmInstr}
    {a b : SrAlign} {srest : List (JvmVal SizeRangesExt)}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap} :
    runJvmResFast sizeRangesHooks (f + 1) prog pc
        (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual"
          "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
        ⟨pc, .ext (.align b) :: .ext (.align a) :: srest, locs, jh, hp⟩ =
      runJvmResFast sizeRangesHooks f prog (pc + 1) rest
        ⟨pc + 1, .bool (srBeqAlign a b) :: srest, locs, jh, hp⟩ :=
  runJvmResFast_step_of_stepInstr sizeRangesHooks rfl (by simp)
    (stepInstr_areEqual sizeRangesHooks (sr_equalsModeled_align jh a) (sr_equalsModeled_align jh b)) rfl

/-- Generic 7-instruction Kotlin `$default` parameter block that replaces `targetSlot` with
`Dp.Unspecified` iff `(mask &&& bit) != 0`. -/
private theorem sr_default_dp_bit_mono {f pc maskSlot targetSlot : Nat} {bit mask : UInt32}
    {prog rest : List JvmInstr} {curVal : Float32} {retVal : JvmVal SizeRangesExt}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap}
    (hdrop : prog.drop (pc + 7) = rest)
    (hmask : locs maskSlot = .i32 mask)
    (hcur : locs targetSlot = .f32 curVal)
    (hstat : jh.getStatic? "androidx/compose/ui/unit/Dp" "Companion" = none)
    (hres : ∀ locs',
      locs' targetSlot = .f32 (if (mask &&& bit) == 0 then curVal else srDpUnspecified) →
      (∀ k, k ≠ targetSlot → locs' k = locs k) →
      ∀ f', f' ≥ f →
        ∃ endSt,
          runJvmResFast sizeRangesHooks f' prog (pc + 7) rest ⟨pc + 7, [], locs', jh, hp⟩ =
            some (retVal, endSt)) :
    ∃ endSt,
      runJvmResFast sizeRangesHooks (f + 7) prog pc
        (.iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 7) ::
         .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
         .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
         .fstore targetSlot :: rest)
        ⟨pc, [], locs, jh, hp⟩ = some (retVal, endSt) := by
  have hpre : runJvmResFast sizeRangesHooks (f + 7) prog pc
      (.iload maskSlot :: .iconst bit :: .iand :: .ifeq (pc + 7) ::
       .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
       .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
       .fstore targetSlot :: rest) ⟨pc, [], locs, jh, hp⟩ =
      runJvmResFast sizeRangesHooks (f + 4) prog (pc + 3)
        (.ifeq (pc + 7) ::
         .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
         .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
         .fstore targetSlot :: rest) ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩ := by
    have s1 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 6) (prog := prog) (pc := pc)
      (instr := .iload maskSlot) (rest := .iconst bit :: .iand :: .ifeq (pc + 7) ::
        .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
        .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
        .fstore targetSlot :: rest)
      (st := ⟨pc, [], locs, jh, hp⟩) (st' := ⟨pc + 1, [.i32 mask], locs, jh, hp⟩)
      rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 1) (locs maskSlot :: []) locs jh hp)) = _; rw [hmask]) rfl
    have s2 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 5) (prog := prog) (pc := pc + 1)
      (instr := .iconst bit) (rest := .iand :: .ifeq (pc + 7) ::
        .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
        .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
        .fstore targetSlot :: rest)
      (st := ⟨pc + 1, [.i32 mask], locs, jh, hp⟩) (st' := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩)
      rfl (by simp) rfl rfl
    have s3 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 4) (prog := prog) (pc := pc + 2)
      (instr := .iand) (rest := .ifeq (pc + 7) ::
        .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;" ::
        .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
        .fstore targetSlot :: rest)
      (st := ⟨pc + 2, [.i32 bit, .i32 mask], locs, jh, hp⟩) (st' := ⟨pc + 3, [.i32 (mask &&& bit)], locs, jh, hp⟩)
      rfl (by simp) rfl rfl
    exact s1.trans (s2.trans s3)
  rw [hpre]
  cases hbit : ((mask &&& bit) == 0)
  · rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hbit]
    have s4 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 2) (prog := prog) (pc := pc + 4)
      (instr := .getstatic "androidx/compose/ui/unit/Dp" "Companion" "Landroidx/compose/ui/unit/Dp$Companion;")
      (rest := .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F" ::
        .fstore targetSlot :: rest)
      (st := ⟨pc + 4, [], locs, jh, hp⟩) (st' := ⟨pc + 5, [.ext .dpCompanion], locs, jh, hp⟩)
      rfl (by simp)
      (by
        unfold stepInstr
        dsimp only
        rw [hstat]
        rfl) rfl
    have s5 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 1) (prog := prog) (pc := pc + 5)
      (instr := .invokevirtual "androidx/compose/ui/unit/Dp$Companion" "getUnspecified-D9Ej5fM" "()F")
      (rest := .fstore targetSlot :: rest)
      (st := ⟨pc + 5, [.ext .dpCompanion], locs, jh, hp⟩) (st' := ⟨pc + 6, [.f32 srDpUnspecified], locs, jh, hp⟩)
      rfl (by simp) rfl rfl
    have s6 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f) (prog := prog) (pc := pc + 6)
      (instr := .fstore targetSlot) (rest := rest)
      (st := ⟨pc + 6, [.f32 srDpUnspecified], locs, jh, hp⟩)
      (st' := ⟨pc + 7, [], setLocal locs targetSlot (.f32 srDpUnspecified), jh, hp⟩)
      rfl (by simp) rfl rfl
    rw [s4, s5, s6]
    exact hres (setLocal locs targetSlot (.f32 srDpUnspecified))
      (by simp [setLocal, hbit]) (fun k hk => by simp [setLocal, hk]) f (Nat.le_refl f)
  · rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hbit), hdrop]
    exact hres locs (by simp [hcur, hbit]) (fun _ _ => rfl) (f + 3) (by omega)

private theorem sr_tail_2f_ret {f pc : Nat} {prog : List JvmInstr} {cls method desc : String}
    {mod : SrModifier} {v1 v2 : Float32} {res : JvmVal SizeRangesExt}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap}
    (h0 : locs 0 = .ext (.modifier mod))
    (h1 : locs 1 = .f32 v1)
    (h2 : locs 2 = .f32 v2)
    (hinv : stepInstr sizeRangesHooks (.invokestatic cls method desc)
        ⟨pc + 3, [.f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩ =
        .inl (some ⟨pc + 4, [res], locs, jh, hp⟩)) :
    ∃ endSt,
      runJvmResFast sizeRangesHooks (f + 5) prog pc
        [.aload 0, .fload 1, .fload 2, .invokestatic cls method desc, .areturn]
        ⟨pc, [], locs, jh, hp⟩ = some (res, endSt) := by
  have s1 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 4) (prog := prog) (pc := pc)
    (instr := .aload 0) (rest := [.fload 1, .fload 2, .invokestatic cls method desc, .areturn])
    (st := ⟨pc, [], locs, jh, hp⟩) (st' := ⟨pc + 1, [.ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 1) (locs 0 :: []) locs jh hp)) = _; rw [h0]) rfl
  have s2 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 3) (prog := prog) (pc := pc + 1)
    (instr := .fload 1) (rest := [.fload 2, .invokestatic cls method desc, .areturn])
    (st := ⟨pc + 1, [.ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 2, [.f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 2) (locs 1 :: [.ext (.modifier mod)]) locs jh hp)) = _; rw [h1]) rfl
  have s3 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 2) (prog := prog) (pc := pc + 2)
    (instr := .fload 2) (rest := [.invokestatic cls method desc, .areturn])
    (st := ⟨pc + 2, [.f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 3, [.f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 3) (locs 2 :: [.f32 v1, .ext (.modifier mod)]) locs jh hp)) = _; rw [h2]) rfl
  have s4 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 1) (prog := prog) (pc := pc + 3)
    (instr := .invokestatic cls method desc) (rest := [.areturn])
    (st := ⟨pc + 3, [.f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 4, [res], locs, jh, hp⟩)
    rfl (by simp) hinv rfl
  refine ⟨⟨pc + 4, [res], locs, jh, hp⟩, ?_⟩
  rw [s1, s2, s3, s4]
  rfl

private theorem sr_tail_4f_ret {f pc : Nat} {prog : List JvmInstr} {cls method desc : String}
    {mod : SrModifier} {v1 v2 v3 v4 : Float32} {res : JvmVal SizeRangesExt}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap}
    (h0 : locs 0 = .ext (.modifier mod))
    (h1 : locs 1 = .f32 v1)
    (h2 : locs 2 = .f32 v2)
    (h3 : locs 3 = .f32 v3)
    (h4 : locs 4 = .f32 v4)
    (hinv : stepInstr sizeRangesHooks (.invokestatic cls method desc)
        ⟨pc + 5, [.f32 v4, .f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩ =
        .inl (some ⟨pc + 6, [res], locs, jh, hp⟩)) :
    ∃ endSt,
      runJvmResFast sizeRangesHooks (f + 7) prog pc
        [.aload 0, .fload 1, .fload 2, .fload 3, .fload 4, .invokestatic cls method desc, .areturn]
        ⟨pc, [], locs, jh, hp⟩ = some (res, endSt) := by
  have s1 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 6) (prog := prog) (pc := pc)
    (instr := .aload 0) (rest := [.fload 1, .fload 2, .fload 3, .fload 4, .invokestatic cls method desc, .areturn])
    (st := ⟨pc, [], locs, jh, hp⟩) (st' := ⟨pc + 1, [.ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 1) (locs 0 :: []) locs jh hp)) = _; rw [h0]) rfl
  have s2 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 5) (prog := prog) (pc := pc + 1)
    (instr := .fload 1) (rest := [.fload 2, .fload 3, .fload 4, .invokestatic cls method desc, .areturn])
    (st := ⟨pc + 1, [.ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 2, [.f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 2) (locs 1 :: [.ext (.modifier mod)]) locs jh hp)) = _; rw [h1]) rfl
  have s3 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 4) (prog := prog) (pc := pc + 2)
    (instr := .fload 2) (rest := [.fload 3, .fload 4, .invokestatic cls method desc, .areturn])
    (st := ⟨pc + 2, [.f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 3, [.f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 3) (locs 2 :: [.f32 v1, .ext (.modifier mod)]) locs jh hp)) = _; rw [h2]) rfl
  have s4 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 3) (prog := prog) (pc := pc + 3)
    (instr := .fload 3) (rest := [.fload 4, .invokestatic cls method desc, .areturn])
    (st := ⟨pc + 3, [.f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 4, [.f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 4) (locs 3 :: [.f32 v2, .f32 v1, .ext (.modifier mod)]) locs jh hp)) = _; rw [h3]) rfl
  have s5 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 2) (prog := prog) (pc := pc + 4)
    (instr := .fload 4) (rest := [.invokestatic cls method desc, .areturn])
    (st := ⟨pc + 4, [.f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 5, [.f32 v4, .f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    rfl (by simp) (by change Sum.inl (some (JvmState.mk (pc + 5) (locs 4 :: [.f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)]) locs jh hp)) = _; rw [h4]) rfl
  have s6 := runJvmResFast_step_of_stepInstr sizeRangesHooks (f := f + 1) (prog := prog) (pc := pc + 5)
    (instr := .invokestatic cls method desc) (rest := [.areturn])
    (st := ⟨pc + 5, [.f32 v4, .f32 v3, .f32 v2, .f32 v1, .ext (.modifier mod)], locs, jh, hp⟩)
    (st' := ⟨pc + 6, [res], locs, jh, hp⟩)
    rfl (by simp) hinv rfl
  refine ⟨⟨pc + 6, [res], locs, jh, hp⟩, ?_⟩
  rw [s1, s2, s3, s4, s5, s6]
  rfl

private theorem sr_runJvmResWithHandlersFast_ifne_branch {f pc target : Nat}
    {prog rest : List JvmInstr} {v : UInt32} {srest : List (JvmVal SizeRangesExt)}
    {locs : Nat → JvmVal SizeRangesExt} {jh : JvmHeap SizeRangesExt} {hp : SizeRangesHeap}
    (hne : (v == 0) = false) :
    runJvmResWithHandlersFast sizeRangesHooks [] (fun _ _ => none) (f + 1) prog pc
        (.ifne target :: rest) ⟨pc, .i32 v :: srest, locs, jh, hp⟩ =
      runJvmResWithHandlersFast sizeRangesHooks [] (fun _ _ => none) f prog target (prog.drop target)
        ⟨target, srest, locs, jh, hp⟩ := by
  conv => lhs; unfold runJvmResWithHandlersFast
  simp only [isBranchInstr, ↓reduceIte, dispatchBranch,
    HasDefaultIsZero.isZero?_eq (hooks := sizeRangesHooks), JvmVal.asI32?_i32, Option.map, hne,
    Bool.false_eq_true]

/-! ## Part 1: `androidx/compose/foundation/layout/SizeKt` (37 methods) -/

/-- 1/50: `SizeKt.width-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with
`minWidth = maxWidth = width`, `minHeight = maxHeight = Dp.Unspecified`, `enforceIncoming = true`,
and exact `InspectorInfo` depending on `isDebugInspectorInfoEnabled`. -/
theorem sizeKt_width_equiv (mod : SrModifier) (width : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$width-3ABfNKs$$inlined$debugInspectorInfo$1" width else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_width_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 width)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement width srDpUnspecified width srDpUnspecified true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 2/50: `SizeKt.height-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with
`minHeight = maxHeight = height`, `minWidth = maxWidth = Dp.Unspecified`, `enforceIncoming = true`. -/
theorem sizeKt_height_equiv (mod : SrModifier) (height : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$height-3ABfNKs$$inlined$debugInspectorInfo$1" height else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_height_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 height)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified height srDpUnspecified height true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 3/50: `SizeKt.size-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with all four bounds equal to
`size` and `enforceIncoming = true`. -/
theorem sizeKt_size_equiv (mod : SrModifier) (size : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$size-3ABfNKs$$inlined$debugInspectorInfo$1" size else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_size_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 size)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement size size size size true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 4/50: `SizeKt.size-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minWidth = maxWidth = width`, `minHeight = maxHeight = height`, `enforceIncoming = true`. -/
theorem sizeKt_size_1_equiv (mod : SrModifier) (width height : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$size-VpY3zN4$$inlined$debugInspectorInfo$1" width height else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_size_1_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 width), (2, .f32 height)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement width height width height true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 5/50: `SizeKt.size-6HolHcs(Modifier, DpSize)` unpacks `width` and `height` from the bit-packed
64-bit `DpSize` and delegates to `size-VpY3zN4`. -/
theorem sizeKt_size_2_equiv (mod : SrModifier) (dpSize : UInt64) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let w := unpackHighF32 dpSize
    let h := unpackLowF32 dpSize
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$size-VpY3zN4$$inlined$debugInspectorInfo$1" w h else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_size_2_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .i64 dpSize)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement w h w h true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 6/50: `SizeKt.widthIn-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minWidth = min`, `maxWidth = max`, `minHeight = maxHeight = Dp.Unspecified`, `enforceIncoming = true`. -/
theorem sizeKt_widthIn_equiv (mod : SrModifier) (minW maxW : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$widthIn-VpY3zN4$$inlined$debugInspectorInfo$1" minW maxW else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_widthIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement minW srDpUnspecified maxW srDpUnspecified true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 7/50: `SizeKt.widthIn-VpY3zN4$default` defaults `min` (`mask & 1`) and `max` (`mask & 2`) to
`Dp.Unspecified` before delegating to `widthIn-VpY3zN4`. -/
theorem sizeKt_widthIn_default_equiv (mod : SrModifier) (minW maxW : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMin := if (mask &&& 1) == 0 then minW else srDpUnspecified
    let effMax := if (mask &&& 2) == 0 then maxW else srDpUnspecified
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$widthIn-VpY3zN4$$inlined$debugInspectorInfo$1" effMin effMax else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_widthIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMin srDpUnspecified effMax srDpUnspecified true expectedInsp))), endSt) := by
  intro hp effMin effMax expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 30 SizeKt_widthIn_VpY3zN4_default_prog 0
        SizeKt_widthIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMin srDpUnspecified effMax srDpUnspecified true expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 23) (pc := 0) (maskSlot := 3) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minW) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 3) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := maxW) rfl (by rw [hrest1 3 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 5 := ⟨f2 - 5, by omega⟩
    exact sr_tail_2f_ret
      (by rw [hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest2 1 (by decide)]; exact h1) h2 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 8/50: `SizeKt.heightIn-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minHeight = min`, `maxHeight = max`, `minWidth = maxWidth = Dp.Unspecified`, `enforceIncoming = true`. -/
theorem sizeKt_heightIn_equiv (mod : SrModifier) (minH maxH : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$heightIn-VpY3zN4$$inlined$debugInspectorInfo$1" minH maxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_heightIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified minH srDpUnspecified maxH true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 9/50: `SizeKt.heightIn-VpY3zN4$default` defaults `min` (`mask & 1`) and `max` (`mask & 2`) to
`Dp.Unspecified` before delegating to `heightIn-VpY3zN4`. -/
theorem sizeKt_heightIn_default_equiv (mod : SrModifier) (minH maxH : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMin := if (mask &&& 1) == 0 then minH else srDpUnspecified
    let effMax := if (mask &&& 2) == 0 then maxH else srDpUnspecified
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$heightIn-VpY3zN4$$inlined$debugInspectorInfo$1" effMin effMax else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_heightIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified effMin srDpUnspecified effMax true expectedInsp))), endSt) := by
  intro hp effMin effMax expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 30 SizeKt_heightIn_VpY3zN4_default_prog 0
        SizeKt_heightIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified effMin srDpUnspecified effMax true expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 23) (pc := 0) (maskSlot := 3) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minH) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 3) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := maxH) rfl (by rw [hrest1 3 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 5 := ⟨f2 - 5, by omega⟩
    exact sr_tail_2f_ret
      (by rw [hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest2 1 (by decide)]; exact h1) h2 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 10/50: `SizeKt.sizeIn-qDBjuR0(Modifier, Dp, Dp, Dp, Dp)` chains a `SizeElement` with exact
`(minWidth, minHeight, maxWidth, maxHeight)` and `enforceIncoming = true`. -/
theorem sizeKt_sizeIn_equiv (mod : SrModifier) (minW minH maxW maxH : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug4 "androidx/compose/foundation/layout/SizeKt$sizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" minW minH maxW maxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_sizeIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement minW minH maxW maxH true expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 11/50: `SizeKt.sizeIn-qDBjuR0$default` defaults each of the four `Dp` bounds via bitmask
(`1, 2, 4, 8`) to `Dp.Unspecified` before delegating to `sizeIn-qDBjuR0`. -/
theorem sizeKt_sizeIn_default_equiv (mod : SrModifier) (minW minH maxW maxH : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMinW := if (mask &&& 1) == 0 then minW else srDpUnspecified
    let effMinH := if (mask &&& 2) == 0 then minH else srDpUnspecified
    let effMaxW := if (mask &&& 4) == 0 then maxW else srDpUnspecified
    let effMaxH := if (mask &&& 8) == 0 then maxH else srDpUnspecified
    let expectedInsp :=
      if debug then SrInspectorInfo.debug4 "androidx/compose/foundation/layout/SizeKt$sizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" effMinW effMinH effMaxW effMaxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 50 SizeKt_sizeIn_qDBjuR0_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH), (5, .i32 mask), (6, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMinW effMinH effMaxW effMaxH true expectedInsp))), endSt) := by
  intro hp effMinW effMinH effMaxW effMaxH expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 50 SizeKt_sizeIn_qDBjuR0_default_prog 0
        SizeKt_sizeIn_qDBjuR0_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH), (5, .i32 mask), (6, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMinW effMinH effMaxW effMaxH true expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 43) (pc := 0) (maskSlot := 5) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minW) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 5) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := minH) rfl (by rw [hrest1 5 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 7 := ⟨f2 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f2') (pc := 14) (maskSlot := 5) (targetSlot := 3)
      (bit := 4) (mask := mask) (curVal := maxW) rfl
      (by rw [hrest2 5 (by decide), hrest1 5 (by decide)]; rfl)
      (by rw [hrest2 3 (by decide), hrest1 3 (by decide)]; rfl) rfl
    intro locs3 h3 hrest3 f3 hf3
    obtain ⟨f3', rfl⟩ : ∃ d, f3 = d + 7 := ⟨f3 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f3') (pc := 21) (maskSlot := 5) (targetSlot := 4)
      (bit := 8) (mask := mask) (curVal := maxH) rfl
      (by rw [hrest3 5 (by decide), hrest2 5 (by decide), hrest1 5 (by decide)]; rfl)
      (by rw [hrest3 4 (by decide), hrest2 4 (by decide), hrest1 4 (by decide)]; rfl) rfl
    intro locs4 h4 hrest4 f4 hf4
    obtain ⟨f4', rfl⟩ : ∃ d, f4 = d + 7 := ⟨f4 - 7, by omega⟩
    exact sr_tail_4f_ret
      (by rw [hrest4 0 (by decide), hrest3 0 (by decide), hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest4 1 (by decide), hrest3 1 (by decide), hrest2 1 (by decide)]; exact h1)
      (by rw [hrest4 2 (by decide), hrest3 2 (by decide)]; exact h2)
      (by rw [hrest4 3 (by decide)]; exact h3) h4 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 12/50: `SizeKt.requiredWidth-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with
`minWidth = maxWidth = width`, `minHeight = maxHeight = Dp.Unspecified`, `enforceIncoming = false`. -/
theorem sizeKt_requiredWidth_equiv (mod : SrModifier) (width : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$requiredWidth-3ABfNKs$$inlined$debugInspectorInfo$1" width else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredWidth_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 width)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement width srDpUnspecified width srDpUnspecified false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 13/50: `SizeKt.requiredHeight-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with
`minHeight = maxHeight = height`, `minWidth = maxWidth = Dp.Unspecified`, `enforceIncoming = false`. -/
theorem sizeKt_requiredHeight_equiv (mod : SrModifier) (height : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$requiredHeight-3ABfNKs$$inlined$debugInspectorInfo$1" height else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredHeight_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 height)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified height srDpUnspecified height false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 14/50: `SizeKt.requiredSize-3ABfNKs(Modifier, Dp)` chains a `SizeElement` with all four bounds
equal to `size` and `enforceIncoming = false`. -/
theorem sizeKt_requiredSize_equiv (mod : SrModifier) (size : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug1 "androidx/compose/foundation/layout/SizeKt$requiredSize-3ABfNKs$$inlined$debugInspectorInfo$1" size else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredSize_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 size)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement size size size size false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 15/50: `SizeKt.requiredSize-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minWidth = maxWidth = width`, `minHeight = maxHeight = height`, `enforceIncoming = false`. -/
theorem sizeKt_requiredSize_1_equiv (mod : SrModifier) (width height : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredSize-VpY3zN4$$inlined$debugInspectorInfo$1" width height else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredSize_1_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 width), (2, .f32 height)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement width height width height false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 16/50: `SizeKt.requiredSize-6HolHcs(Modifier, DpSize)` unpacks `width` and `height` from the
bit-packed 64-bit `DpSize` and delegates to `requiredSize-VpY3zN4`. -/
theorem sizeKt_requiredSize_2_equiv (mod : SrModifier) (dpSize : UInt64) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let w := unpackHighF32 dpSize
    let h := unpackLowF32 dpSize
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredSize-VpY3zN4$$inlined$debugInspectorInfo$1" w h else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_requiredSize_2_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .i64 dpSize)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement w h w h false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 17/50: `SizeKt.requiredWidthIn-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minWidth = min`, `maxWidth = max`, `minHeight = maxHeight = Dp.Unspecified`, `enforceIncoming = false`. -/
theorem sizeKt_requiredWidthIn_equiv (mod : SrModifier) (minW maxW : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredWidthIn-VpY3zN4$$inlined$debugInspectorInfo$1" minW maxW else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredWidthIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement minW srDpUnspecified maxW srDpUnspecified false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 18/50: `SizeKt.requiredWidthIn-VpY3zN4$default` defaults `min` and `max` to `Dp.Unspecified`
and delegates to `requiredWidthIn-VpY3zN4`. -/
theorem sizeKt_requiredWidthIn_default_equiv (mod : SrModifier) (minW maxW : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMin := if (mask &&& 1) == 0 then minW else srDpUnspecified
    let effMax := if (mask &&& 2) == 0 then maxW else srDpUnspecified
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredWidthIn-VpY3zN4$$inlined$debugInspectorInfo$1" effMin effMax else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_requiredWidthIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMin srDpUnspecified effMax srDpUnspecified false expectedInsp))), endSt) := by
  intro hp effMin effMax expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 30 SizeKt_requiredWidthIn_VpY3zN4_default_prog 0
        SizeKt_requiredWidthIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 maxW),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMin srDpUnspecified effMax srDpUnspecified false expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 23) (pc := 0) (maskSlot := 3) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minW) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 3) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := maxW) rfl (by rw [hrest1 3 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 5 := ⟨f2 - 5, by omega⟩
    exact sr_tail_2f_ret
      (by rw [hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest2 1 (by decide)]; exact h1) h2 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 19/50: `SizeKt.requiredHeightIn-VpY3zN4(Modifier, Dp, Dp)` chains a `SizeElement` with
`minHeight = min`, `maxHeight = max`, `minWidth = maxWidth = Dp.Unspecified`, `enforceIncoming = false`. -/
theorem sizeKt_requiredHeightIn_equiv (mod : SrModifier) (minH maxH : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredHeightIn-VpY3zN4$$inlined$debugInspectorInfo$1" minH maxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredHeightIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified minH srDpUnspecified maxH false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 20/50: `SizeKt.requiredHeightIn-VpY3zN4$default` defaults `min` and `max` to `Dp.Unspecified`
and delegates to `requiredHeightIn-VpY3zN4`. -/
theorem sizeKt_requiredHeightIn_default_equiv (mod : SrModifier) (minH maxH : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMin := if (mask &&& 1) == 0 then minH else srDpUnspecified
    let effMax := if (mask &&& 2) == 0 then maxH else srDpUnspecified
    let expectedInsp := if debug then SrInspectorInfo.debug2 "androidx/compose/foundation/layout/SizeKt$requiredHeightIn-VpY3zN4$$inlined$debugInspectorInfo$1" effMin effMax else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_requiredHeightIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified effMin srDpUnspecified effMax false expectedInsp))), endSt) := by
  intro hp effMin effMax expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 30 SizeKt_requiredHeightIn_VpY3zN4_default_prog 0
        SizeKt_requiredHeightIn_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minH), (2, .f32 maxH),
          (3, .i32 mask), (4, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement srDpUnspecified effMin srDpUnspecified effMax false expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 23) (pc := 0) (maskSlot := 3) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minH) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 3) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := maxH) rfl (by rw [hrest1 3 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 5 := ⟨f2 - 5, by omega⟩
    exact sr_tail_2f_ret
      (by rw [hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest2 1 (by decide)]; exact h1) h2 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 21/50: `SizeKt.requiredSizeIn-qDBjuR0(Modifier, Dp, Dp, Dp, Dp)` chains a `SizeElement` with
exact `(minWidth, minHeight, maxWidth, maxHeight)` and `enforceIncoming = false`. -/
theorem sizeKt_requiredSizeIn_equiv (mod : SrModifier) (minW minH maxW maxH : Float32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let expectedInsp :=
      if debug then SrInspectorInfo.debug4 "androidx/compose/foundation/layout/SizeKt$requiredSizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" minW minH maxW maxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_requiredSizeIn_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement minW minH maxW maxH false expectedInsp))), endSt) := by
  cases debug <;> (dsimp only; jvm_prove)

/-- 22/50: `SizeKt.requiredSizeIn-qDBjuR0$default` defaults each of the four `Dp` bounds via
bitmask (`1, 2, 4, 8`) to `Dp.Unspecified` before delegating to `requiredSizeIn-qDBjuR0`. -/
theorem sizeKt_requiredSizeIn_default_equiv (mod : SrModifier) (minW minH maxW maxH : Float32)
    (mask : UInt32) (debug : Bool) :
    let hp : SizeRangesHeap := { debugInspectorInfoEnabled := debug }
    let effMinW := if (mask &&& 1) == 0 then minW else srDpUnspecified
    let effMinH := if (mask &&& 2) == 0 then minH else srDpUnspecified
    let effMaxW := if (mask &&& 4) == 0 then maxW else srDpUnspecified
    let effMaxH := if (mask &&& 8) == 0 then maxH else srDpUnspecified
    let expectedInsp :=
      if debug then SrInspectorInfo.debug4 "androidx/compose/foundation/layout/SizeKt$requiredSizeIn-qDBjuR0$$inlined$debugInspectorInfo$1" effMinW effMinH effMaxW effMaxH else .noInspectorInfo
    ∃ endSt,
      runJvmRes sizeRangesHooks 50 SizeKt_requiredSizeIn_qDBjuR0_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH), (5, .i32 mask), (6, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMinW effMinH effMaxW effMaxH false expectedInsp))), endSt) := by
  intro hp effMinW effMinH effMaxW effMaxH expectedInsp
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 50 SizeKt_requiredSizeIn_qDBjuR0_default_prog 0
        SizeKt_requiredSizeIn_qDBjuR0_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .f32 maxW), (4, .f32 maxH), (5, .i32 mask), (6, .null)] {} hp) =
        some (.ext (.modifier (.combined mod
          (.sizeElement effMinW effMinH effMaxW effMaxH false expectedInsp))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 43) (pc := 0) (maskSlot := 5) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minW) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 5) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := minH) rfl (by rw [hrest1 5 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 7 := ⟨f2 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f2') (pc := 14) (maskSlot := 5) (targetSlot := 3)
      (bit := 4) (mask := mask) (curVal := maxW) rfl
      (by rw [hrest2 5 (by decide), hrest1 5 (by decide)]; rfl)
      (by rw [hrest2 3 (by decide), hrest1 3 (by decide)]; rfl) rfl
    intro locs3 h3 hrest3 f3 hf3
    obtain ⟨f3', rfl⟩ : ∃ d, f3 = d + 7 := ⟨f3 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f3') (pc := 21) (maskSlot := 5) (targetSlot := 4)
      (bit := 8) (mask := mask) (curVal := maxH) rfl
      (by rw [hrest3 5 (by decide), hrest2 5 (by decide), hrest1 5 (by decide)]; rfl)
      (by rw [hrest3 4 (by decide), hrest2 4 (by decide), hrest1 4 (by decide)]; rfl) rfl
    intro locs4 h4 hrest4 f4 hf4
    obtain ⟨f4', rfl⟩ : ∃ d, f4 = d + 7 := ⟨f4 - 7, by omega⟩
    exact sr_tail_4f_ret
      (by rw [hrest4 0 (by decide), hrest3 0 (by decide), hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest4 1 (by decide), hrest3 1 (by decide), hrest2 1 (by decide)]; exact h1)
      (by rw [hrest4 2 (by decide), hrest3 2 (by decide)]; exact h2)
      (by rw [hrest4 3 (by decide)]; exact h3) h4 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 23/50: `SizeKt.fillMaxWidth(Modifier, Float)` chains `FillWholeMaxWidth` when `fraction == 1.0f`
and `FillElement.Companion.width(fraction)` otherwise. -/
theorem sizeKt_fillMaxWidth_equiv (mod : SrModifier) (fraction : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_fillMaxWidth_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction)] srSizeKtHeap) =
        some (.ext (.modifier (srFillModifier .horizontal mod fraction)), endSt) := by
  by_cases hlt : fraction < srOneF32
  · have hdec : decide (fraction < srOneF32) = true := decide_eq_true hlt
    have hlt' : fraction < Float32.ofBits 1065353216 := hlt
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
    simp only [hdec, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    simp only [hlt', ↓reduceIte]
    jvm_auto_step
  · have hdec : decide (fraction < srOneF32) = false := decide_eq_false hlt
    have hlt' : ¬fraction < Float32.ofBits 1065353216 := hlt
    cases heq : (fraction == srOneF32)
    · have heq' : (fraction == Float32.ofBits 1065353216) = false := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · have heq' : (fraction == Float32.ofBits 1065353216) = true := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', ↓reduceIte]
      jvm_auto_step

/-- 24/50: `SizeKt.fillMaxWidth$default` defaults `fraction` to `1.0f` when `mask & 1 ≠ 0`
and delegates to `SizeKt.fillMaxWidth`. -/
theorem sizeKt_fillMaxWidth_default_equiv (mod : SrModifier) (fraction : Float32) (mask : UInt32) :
    let effFrac := if (mask &&& 1) == 0 then fraction else srOneF32
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_fillMaxWidth_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction), (2, .i32 mask), (3, .null)]) =
        some (.ext (.modifier (srFillModifier .horizontal mod effFrac)), endSt) := by
  intro effFrac
  cases hm : ((mask &&& 1) == 0)
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm)]
    dsimp only [SizeKt_fillMaxWidth_default_prog, List.drop]
    jvm_auto_step

/-- 25/50: `SizeKt.fillMaxHeight(Modifier, Float)` chains `FillWholeMaxHeight` when `fraction == 1.0f`
and `FillElement.Companion.height(fraction)` otherwise. -/
theorem sizeKt_fillMaxHeight_equiv (mod : SrModifier) (fraction : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_fillMaxHeight_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction)] srSizeKtHeap) =
        some (.ext (.modifier (srFillModifier .vertical mod fraction)), endSt) := by
  by_cases hlt : fraction < srOneF32
  · have hdec : decide (fraction < srOneF32) = true := decide_eq_true hlt
    have hlt' : fraction < Float32.ofBits 1065353216 := hlt
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
    simp only [hdec, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    simp only [hlt', ↓reduceIte]
    jvm_auto_step
  · have hdec : decide (fraction < srOneF32) = false := decide_eq_false hlt
    have hlt' : ¬fraction < Float32.ofBits 1065353216 := hlt
    cases heq : (fraction == srOneF32)
    · have heq' : (fraction == Float32.ofBits 1065353216) = false := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · have heq' : (fraction == Float32.ofBits 1065353216) = true := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', ↓reduceIte]
      jvm_auto_step

/-- 26/50: `SizeKt.fillMaxHeight$default` defaults `fraction` to `1.0f` when `mask & 1 ≠ 0`
and delegates to `SizeKt.fillMaxHeight`. -/
theorem sizeKt_fillMaxHeight_default_equiv (mod : SrModifier) (fraction : Float32) (mask : UInt32) :
    let effFrac := if (mask &&& 1) == 0 then fraction else srOneF32
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_fillMaxHeight_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction), (2, .i32 mask), (3, .null)]) =
        some (.ext (.modifier (srFillModifier .vertical mod effFrac)), endSt) := by
  intro effFrac
  cases hm : ((mask &&& 1) == 0)
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm)]
    dsimp only [SizeKt_fillMaxHeight_default_prog, List.drop]
    jvm_auto_step

/-- 27/50: `SizeKt.fillMaxSize(Modifier, Float)` chains `FillWholeMaxSize` when `fraction == 1.0f`
and `FillElement.Companion.size(fraction)` otherwise. -/
theorem sizeKt_fillMaxSize_equiv (mod : SrModifier) (fraction : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_fillMaxSize_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction)] srSizeKtHeap) =
        some (.ext (.modifier (srFillModifier .both mod fraction)), endSt) := by
  by_cases hlt : fraction < srOneF32
  · have hdec : decide (fraction < srOneF32) = true := decide_eq_true hlt
    have hlt' : fraction < Float32.ofBits 1065353216 := hlt
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
    simp only [hdec, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    simp only [hlt', ↓reduceIte]
    jvm_auto_step
  · have hdec : decide (fraction < srOneF32) = false := decide_eq_false hlt
    have hlt' : ¬fraction < Float32.ofBits 1065353216 := hlt
    cases heq : (fraction == srOneF32)
    · have heq' : (fraction == Float32.ofBits 1065353216) = false := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.false_eq_true, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · have heq' : (fraction == Float32.ofBits 1065353216) = true := heq
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srFillModifier, srSizeKtHeap]
      simp only [hdec, heq, Bool.not_false, Bool.true_and, ↓reduceIte]
      jvm_auto_step
      simp only [hlt', heq', ↓reduceIte]
      jvm_auto_step

/-- 28/50: `SizeKt.fillMaxSize$default` defaults `fraction` to `1.0f` when `mask & 1 ≠ 0`
and delegates to `SizeKt.fillMaxSize`. -/
theorem sizeKt_fillMaxSize_default_equiv (mod : SrModifier) (fraction : Float32) (mask : UInt32) :
    let effFrac := if (mask &&& 1) == 0 then fraction else srOneF32
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_fillMaxSize_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 fraction), (2, .i32 mask), (3, .null)]) =
        some (.ext (.modifier (srFillModifier .both mod effFrac)), endSt) := by
  intro effFrac
  cases hm : ((mask &&& 1) == 0)
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effFrac]
    simp only [hm, ↓reduceIte]
    jvm_auto_step
    rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm)]
    dsimp only [SizeKt_fillMaxSize_default_prog, List.drop]
    jvm_auto_step

/-- 29/50: `SizeKt.wrapContentWidth(Modifier, Alignment.Horizontal, Boolean)` chains a
`WrapContentElement` with exact `(align, unbounded)` across both cached fast-paths
(`CenterHorizontally`/`Start` when `!unbounded`) and the general factory path. -/
theorem sizeKt_wrapContentWidth_equiv (mod : SrModifier) (align : SrAlignH) (unbounded : Bool) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_wrapContentWidth_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.alignH align)),
          (2, .i32 (if unbounded then 1 else 0))] srSizeKtHeap) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.width align unbounded)))), endSt) := by
  cases align with
  | centerHorizontally => cases unbounded <;> jvm_prove
  | start => cases unbounded <;> jvm_prove
  | custom _ =>
    cases unbounded
    all_goals
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srSizeKtHeap]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide,
        show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_alignH]
      dsimp only [srBeqAlignH]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_alignH]
      dsimp only [srBeqAlignH]
      jvm_auto_step

/-- 30/50: `SizeKt.wrapContentWidth$default` defaults `align` to `CenterHorizontally` (`mask & 1`)
and `unbounded` to `false` (`mask & 2`) before delegating to `wrapContentWidth`. -/
theorem sizeKt_wrapContentWidth_default_equiv (mod : SrModifier) (align : SrAlignH)
    (unbounded : Bool) (mask : UInt32) :
    let effAlign := if (mask &&& 1) == 0 then align else .centerHorizontally
    let effUnb := if (mask &&& 2) == 0 then unbounded else false
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_wrapContentWidth_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.alignH align)),
          (2, .i32 (if unbounded then 1 else 0)), (3, .i32 mask), (4, .null)]) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.width effAlign effUnb)))), endSt) := by
  intro effAlign effUnb
  cases hm1 : ((mask &&& 1) == 0) <;> cases hm2 : ((mask &&& 2) == 0) <;> cases unbounded
  all_goals
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effAlign, effUnb]
    simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm1]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm1)]
         dsimp only [SizeKt_wrapContentWidth_default_prog, List.drop]
         jvm_auto_step)
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm2]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm2)]
         dsimp only [SizeKt_wrapContentWidth_default_prog, List.drop]
         jvm_auto_step)

/-- 31/50: `SizeKt.wrapContentHeight(Modifier, Alignment.Vertical, Boolean)` chains a
`WrapContentElement` with exact `(align, unbounded)` across cached fast-paths
(`CenterVertically`/`Top` when `!unbounded`) and the general factory path. -/
theorem sizeKt_wrapContentHeight_equiv (mod : SrModifier) (align : SrAlignV) (unbounded : Bool) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_wrapContentHeight_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.alignV align)),
          (2, .i32 (if unbounded then 1 else 0))] srSizeKtHeap) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.height align unbounded)))), endSt) := by
  cases align with
  | centerVertically => cases unbounded <;> jvm_prove
  | top => cases unbounded <;> jvm_prove
  | custom _ =>
    cases unbounded
    all_goals
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srSizeKtHeap]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide,
        show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_alignV]
      dsimp only [srBeqAlignV]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_alignV]
      dsimp only [srBeqAlignV]
      jvm_auto_step

/-- 32/50: `SizeKt.wrapContentHeight$default` defaults `align` to `CenterVertically` (`mask & 1`)
and `unbounded` to `false` (`mask & 2`) before delegating to `wrapContentHeight`. -/
theorem sizeKt_wrapContentHeight_default_equiv (mod : SrModifier) (align : SrAlignV)
    (unbounded : Bool) (mask : UInt32) :
    let effAlign := if (mask &&& 1) == 0 then align else .centerVertically
    let effUnb := if (mask &&& 2) == 0 then unbounded else false
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_wrapContentHeight_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.alignV align)),
          (2, .i32 (if unbounded then 1 else 0)), (3, .i32 mask), (4, .null)]) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.height effAlign effUnb)))), endSt) := by
  intro effAlign effUnb
  cases hm1 : ((mask &&& 1) == 0) <;> cases hm2 : ((mask &&& 2) == 0) <;> cases unbounded
  all_goals
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effAlign, effUnb]
    simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm1]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm1)]
         dsimp only [SizeKt_wrapContentHeight_default_prog, List.drop]
         jvm_auto_step)
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm2]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm2)]
         dsimp only [SizeKt_wrapContentHeight_default_prog, List.drop]
         jvm_auto_step)

/-- 33/50: `SizeKt.wrapContentSize(Modifier, Alignment, Boolean)` chains a `WrapContentElement`
with exact `(align, unbounded)` across cached fast-paths (`Center`/`TopStart` when `!unbounded`)
and the general factory path. -/
theorem sizeKt_wrapContentSize_equiv (mod : SrModifier) (align : SrAlign) (unbounded : Bool) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 40 SizeKt_wrapContentSize_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.align align)),
          (2, .i32 (if unbounded then 1 else 0))] srSizeKtHeap) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.size align unbounded)))), endSt) := by
  cases align with
  | center => cases unbounded <;> jvm_prove
  | topStart => cases unbounded <;> jvm_prove
  | custom _ =>
    cases unbounded
    all_goals
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srSizeKtHeap]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 2 by decide,
        show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_align]
      dsimp only [srBeqAlign]
      jvm_auto_step
      simp only [setLocal, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
      rw [sr_runJvmResFast_areEqual_align]
      dsimp only [srBeqAlign]
      jvm_auto_step

/-- 34/50: `SizeKt.wrapContentSize$default` defaults `align` to `Center` (`mask & 1`) and
`unbounded` to `false` (`mask & 2`) before delegating to `wrapContentSize`. -/
theorem sizeKt_wrapContentSize_default_equiv (mod : SrModifier) (align : SrAlign)
    (unbounded : Bool) (mask : UInt32) :
    let effAlign := if (mask &&& 1) == 0 then align else .center
    let effUnb := if (mask &&& 2) == 0 then unbounded else false
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_wrapContentSize_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .ext (.align align)),
          (2, .i32 (if unbounded then 1 else 0)), (3, .i32 mask), (4, .null)]) =
        some (.ext (.modifier (.combined mod
          (.wrapContentElement (.size effAlign effUnb)))), endSt) := by
  intro effAlign effUnb
  cases hm1 : ((mask &&& 1) == 0) <;> cases hm2 : ((mask &&& 2) == 0) <;> cases unbounded
  all_goals
    jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, effAlign, effUnb]
    simp only [hm1, hm2, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm1]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm1)]
         dsimp only [SizeKt_wrapContentSize_default_prog, List.drop]
         jvm_auto_step)
    first
      | (rw [runJvmResFast_ifeq_fallthrough sizeRangesHooks hm2]; jvm_auto_step)
      | (rw [runJvmResFast_ifeq_branch sizeRangesHooks (beq_iff_eq.mp hm2)]
         dsimp only [SizeKt_wrapContentSize_default_prog, List.drop]
         jvm_auto_step)

/-- 35/50: `SizeKt.defaultMinSize-VpY3zN4(Modifier, Dp, Dp)` chains an
`UnspecifiedConstraintsElement` with exact `(minWidth, minHeight)`. -/
theorem sizeKt_defaultMinSize_equiv (mod : SrModifier) (minW minH : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 SizeKt_defaultMinSize_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH)]) =
        some (.ext (.modifier (.combined mod
          (.unspecifiedConstraintsElement minW minH))), endSt) := by
  jvm_prove

/-- 36/50: `SizeKt.defaultMinSize-VpY3zN4$default` defaults `minWidth` (`mask & 1`) and
`minHeight` (`mask & 2`) to `Dp.Unspecified` before delegating to `defaultMinSize-VpY3zN4`. -/
theorem sizeKt_defaultMinSize_default_equiv (mod : SrModifier) (minW minH : Float32) (mask : UInt32) :
    let effMinW := if (mask &&& 1) == 0 then minW else srDpUnspecified
    let effMinH := if (mask &&& 2) == 0 then minH else srDpUnspecified
    ∃ endSt,
      runJvmRes sizeRangesHooks 30 SizeKt_defaultMinSize_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .i32 mask), (4, .null)]) =
        some (.ext (.modifier (.combined mod
          (.unspecifiedConstraintsElement effMinW effMinH))), endSt) := by
  intro effMinW effMinH
  have hfast : ∃ endSt,
      runJvmResFast sizeRangesHooks 30 SizeKt_defaultMinSize_VpY3zN4_default_prog 0
        SizeKt_defaultMinSize_VpY3zN4_default_prog
        (srInitState [(0, .ext (.modifier mod)), (1, .f32 minW), (2, .f32 minH),
          (3, .i32 mask), (4, .null)]) =
        some (.ext (.modifier (.combined mod
          (.unspecifiedConstraintsElement effMinW effMinH))), endSt) := by
    dsimp only [srInitState, initJvmState, List.foldl]
    apply sr_default_dp_bit_mono (f := 23) (pc := 0) (maskSlot := 3) (targetSlot := 1)
      (bit := 1) (mask := mask) (curVal := minW) rfl rfl rfl rfl
    intro locs1 h1 hrest1 f1 hf1
    obtain ⟨f1', rfl⟩ : ∃ d, f1 = d + 7 := ⟨f1 - 7, by omega⟩
    apply sr_default_dp_bit_mono (f := f1') (pc := 7) (maskSlot := 3) (targetSlot := 2)
      (bit := 2) (mask := mask) (curVal := minH) rfl (by rw [hrest1 3 (by decide)]; rfl)
      (by rw [hrest1 2 (by decide)]; rfl) rfl
    intro locs2 h2 hrest2 f2 hf2
    obtain ⟨f2', rfl⟩ : ∃ d, f2 = d + 5 := ⟨f2 - 5, by omega⟩
    exact sr_tail_2f_ret
      (by rw [hrest2 0 (by decide), hrest1 0 (by decide)]; rfl)
      (by rw [hrest2 1 (by decide)]; exact h1) h2 rfl
  obtain ⟨endSt, h⟩ := hfast
  exact ⟨endSt, runJvmRes_of_runJvmResFast0 sizeRangesHooks _ _ _ _ rfl h⟩

/-- 37/50: `SizeKt.<clinit>()` populates all 9 cached `FillElement` and `WrapContentElement`
static fields (`srSizeKtStatics`) and returns `Unit`. -/
theorem sizeKt_clinit_equiv :
    ∃ endSt,
      runJvmRes sizeRangesHooks 60 SizeKt_clinit_prog (srInitState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.statics = srSizeKtStatics := by
  jvm_prove

/-! ## Part 2: `kotlin/ranges/RangesKt` (1 method) & `kotlin/ranges/RangesKt__RangesKt` (12 methods) -/

/-- 38/50: `RangesKt.<init>()` delegates to `RangesKt___RangesKt.<init>()` and returns `Unit`. -/
theorem rangesKt_init_equiv :
    let h0 : JvmHeap SizeRangesExt := { objects := #[.instance "kotlin/ranges/RangesKt" []] }
    ∃ endSt,
      runJvmRes sizeRangesHooks 10 RangesKt_init_prog (srInitState [(0, .heapRef 0)] h0) =
        some (.unit, endSt) := by
  intro h0
  jvm_prove

/-- 39/50: `RangesKt__RangesKt.rangeTo(Comparable, Comparable)` checks non-null parameters and
allocates a `ComparableRange` with exact `(start, endInclusive)`. -/
theorem rangesKt_rangeTo_comparable_equiv (a b : Int) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_rangeTo_prog
        (srInitState [(0, .ext (.comparable a)), (1, .ext (.comparable b))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.ext (.comparable a)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endInclusive" = some (.ext (.comparable b)) := by
  jvm_prove

/-- 40/50: `RangesKt__RangesKt.rangeUntil(Comparable, Comparable)` checks non-null parameters and
allocates a `ComparableOpenEndRange` with exact `(start, endExclusive)`. -/
theorem rangesKt_rangeUntil_comparable_equiv (a b : Int) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_rangeUntil_prog
        (srInitState [(0, .ext (.comparable a)), (1, .ext (.comparable b))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.ext (.comparable a)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endExclusive" = some (.ext (.comparable b)) := by
  jvm_prove

/-- 41/50: `RangesKt__RangesKt.rangeTo(Double, Double)` allocates a `ClosedDoubleRange` with exact
`(start, endInclusive)` (double slots 0 and 2). -/
theorem rangesKt_rangeTo_double_equiv (a b : Float) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 15 RangesKt__RangesKt_rangeTo_1_prog
        (srInitState [(0, .f64 a), (2, .f64 b)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.f64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endInclusive" = some (.f64 b) := by
  jvm_prove

/-- 42/50: `RangesKt__RangesKt.rangeUntil(Double, Double)` allocates an `OpenEndDoubleRange` with
exact `(start, endExclusive)` (double slots 0 and 2). -/
theorem rangesKt_rangeUntil_double_equiv (a b : Float) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 15 RangesKt__RangesKt_rangeUntil_1_prog
        (srInitState [(0, .f64 a), (2, .f64 b)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.f64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endExclusive" = some (.f64 b) := by
  jvm_prove

/-- 43/50: `RangesKt__RangesKt.rangeTo(Float, Float)` allocates a `ClosedFloatRange` with exact
`(start, endInclusive)`. -/
theorem rangesKt_rangeTo_float_equiv (a b : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 15 RangesKt__RangesKt_rangeTo_2_prog
        (srInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.f32 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endInclusive" = some (.f32 b) := by
  jvm_prove

/-- 44/50: `RangesKt__RangesKt.rangeUntil(Float, Float)` allocates an `OpenEndFloatRange` with
exact `(start, endExclusive)`. -/
theorem rangesKt_rangeUntil_float_equiv (a b : Float32) :
    ∃ endSt,
      runJvmRes sizeRangesHooks 15 RangesKt__RangesKt_rangeUntil_2_prog
        (srInitState [(0, .f32 a), (1, .f32 b)]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "start" = some (.f32 a) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "endExclusive" = some (.f32 b) := by
  jvm_prove

/-- 45/50: `RangesKt__RangesKt.contains(ClosedRange, Comparable?)` returns `false (0)` for `null`
and delegates to `ClosedRange.contains` for non-null `Comparable`. -/
theorem rangesKt_contains_closed_equiv (rid : Nat) (pred : Nat → Int → Bool) (v : Option Int) :
    let hp : SizeRangesHeap := { closedContains := pred }
    let expected : UInt32 := match v with | none => 0 | some k => if pred rid k then 1 else 0
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_contains_prog
        (srInitState [(0, .ext (.symClosedRange rid)), (1, srOptComparable v)] {} hp) =
        some (.i32 expected, endSt) := by
  cases v with
  | none => dsimp only; jvm_prove
  | some k =>
    cases hpred : pred rid k
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, ↓reduceIte]
      jvm_auto_step

/-- 46/50: `RangesKt__RangesKt.contains(ClosedRange, Object?)` returns `false (0)` for `null`,
casts non-null operands to `Comparable`, and delegates to `ClosedRange.contains`. -/
theorem rangesKt_contains_closed_any_equiv (rid : Nat) (pred : Nat → Int → Bool) (v : Option Int) :
    let hp : SizeRangesHeap := { closedContains := pred }
    let expected : UInt32 := match v with | none => 0 | some k => if pred rid k then 1 else 0
    ∃ endSt,
      runJvmRes sizeRangesHooks 25 RangesKt__RangesKt_contains_1_prog
        (srInitState [(0, .ext (.symClosedRange rid)), (1, srOptComparable v)] {} hp) =
        some (.i32 expected, endSt) := by
  cases v with
  | none => dsimp only; jvm_prove
  | some k =>
    cases hpred : pred rid k
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, ↓reduceIte]
      jvm_auto_step

/-- 47/50: `RangesKt__RangesKt.contains(OpenEndRange, Comparable?)` returns `false (0)` for `null`
and delegates to `OpenEndRange.contains` for non-null `Comparable`. -/
theorem rangesKt_contains_openEnd_equiv (rid : Nat) (pred : Nat → Int → Bool) (v : Option Int) :
    let hp : SizeRangesHeap := { openEndContains := pred }
    let expected : UInt32 := match v with | none => 0 | some k => if pred rid k then 1 else 0
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_contains_2_prog
        (srInitState [(0, .ext (.symOpenEndRange rid)), (1, srOptComparable v)] {} hp) =
        some (.i32 expected, endSt) := by
  cases v with
  | none => dsimp only; jvm_prove
  | some k =>
    cases hpred : pred rid k
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, ↓reduceIte]
      jvm_auto_step

/-- 48/50: `RangesKt__RangesKt.contains(OpenEndRange, Object?)` returns `false (0)` for `null`,
casts non-null operands to `Comparable`, and delegates to `OpenEndRange.contains`. -/
theorem rangesKt_contains_openEnd_any_equiv (rid : Nat) (pred : Nat → Int → Bool) (v : Option Int) :
    let hp : SizeRangesHeap := { openEndContains := pred }
    let expected : UInt32 := match v with | none => 0 | some k => if pred rid k then 1 else 0
    ∃ endSt,
      runJvmRes sizeRangesHooks 25 RangesKt__RangesKt_contains_3_prog
        (srInitState [(0, .ext (.symOpenEndRange rid)), (1, srOptComparable v)] {} hp) =
        some (.i32 expected, endSt) := by
  cases v with
  | none => dsimp only; jvm_prove
  | some k =>
    cases hpred : pred rid k
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step
    · dsimp only
      jvm_to_fast
      dsimp only [srInitState, initJvmState, List.foldl, srOptComparable]
      simp only [hpred, ↓reduceIte]
      jvm_auto_step
      dsimp only
      simp only [hpred, ↓reduceIte]
      jvm_auto_step

/-- 49a/50: `RangesKt__RangesKt.checkStepIsPositive(true, step)` succeeds and returns `Unit` when
`isPositive != 0` and `step` is non-null. -/
theorem rangesKt_checkStepIsPositive_positive_equiv (isPositive : UInt32) (hpos : isPositive ≠ 0)
    (stepRepr : String) :
    ∃ endSt,
      runJvmResWithHandlers sizeRangesHooks [] (fun _ _ => none) 15
        RangesKt__RangesKt_checkStepIsPositive_prog
        (srInitState [(0, .i32 isPositive), (1, .ext (.numberVal stepRepr))]) =
        some (.returned .unit, endSt) := by
  have hbeq : (isPositive == 0) = false := beq_false_of_ne hpos
  jvm_to_fast
  dsimp only [srInitState, initJvmState, List.foldl]
  jvm_auto_step
  simp only [setLocal, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]
  rw [sr_runJvmResWithHandlersFast_ifne_branch hbeq]
  dsimp only [RangesKt__RangesKt_checkStepIsPositive_prog, List.drop]
  jvm_auto_step

/-- 49b/50: `RangesKt__RangesKt.checkStepIsPositive(false, step)` throws `IllegalArgumentException`
with exact message `"Step must be positive, was: " ++ stepRepr ++ "."` when `isPositive == 0`
(i.e. `step <= 0`). -/
theorem rangesKt_checkStepIsPositive_nonPositive_equiv (stepRepr : String) :
    ∃ endSt,
      runJvmResWithHandlers sizeRangesHooks [] (fun _ _ => none) 30
        RangesKt__RangesKt_checkStepIsPositive_prog
        (srInitState [(0, .i32 0), (1, .ext (.numberVal stepRepr))]) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
        some (.str ("Step must be positive, was: " ++ stepRepr ++ ".")) := by
  jvm_prove

/-- 49c/50: `RangesKt__RangesKt.checkStepIsPositive` applied to a boxed `Int` step (`step <= 0` vs
`step > 0`) returns `Unit` iff `step > 0` and otherwise throws `IllegalArgumentException` with the
exact decimal representation of `step`. -/
theorem rangesKt_checkStepIsPositive_boxedInt_equiv (step : UInt32) :
    let isPos : Bool := (0#32).slt step.toBitVec
    if isPos then
      ∃ endSt,
        runJvmResWithHandlers sizeRangesHooks [] (fun _ _ => none) 15
          RangesKt__RangesKt_checkStepIsPositive_prog
          (srInitState [(0, .i32 1), (1, .boxedInt step)]) =
          some (.returned .unit, endSt)
    else
      ∃ endSt,
        runJvmResWithHandlers sizeRangesHooks [] (fun _ _ => none) 30
          RangesKt__RangesKt_checkStepIsPositive_prog
          (srInitState [(0, .i32 0), (1, .boxedInt step)]) =
          some (.thrown (.heapRef 0), endSt) ∧
        endSt.jvmHeap.readField? (.heapRef 0) "detailMessage" =
          some (.str ("Step must be positive, was: " ++ i32ToDecimalString step ++ ".")) := by
  intro isPos
  cases isPos
  · simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_prove
  · simp only [↓reduceIte]
    jvm_prove

/-- 50/50: `RangesKt__RangesKt.<init>()` delegates to `Object.<init>()` and returns `Unit`. -/
theorem rangesKt_impl_init_equiv :
    let h0 : JvmHeap SizeRangesExt := { objects := #[.instance "kotlin/ranges/RangesKt__RangesKt" []] }
    ∃ endSt,
      runJvmRes sizeRangesHooks 10 RangesKt__RangesKt_init_prog (srInitState [(0, .heapRef 0)] h0) =
        some (.unit, endSt) := by
  intro h0
  jvm_prove

/-! ### Compositional End-to-End Corollaries -/

/-- End-to-end `ComparableRange` membership: constructing `a..b` via `RangesKt__RangesKt.rangeTo`
and querying `RangesKt__RangesKt.contains` with `k` yields `1` iff `a ≤ k ∧ k ≤ b`. -/
theorem rangesKt_rangeTo_then_contains_equiv (a b k : Int) :
    let hRange : JvmHeap SizeRangesExt :=
      { objects := #[.instance "kotlin/ranges/ComparableRange"
          [("start", .ext (.comparable a)), ("endInclusive", .ext (.comparable b))]] }
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_contains_prog
        (srInitState [(0, .heapRef 0), (1, .ext (.comparable k))] hRange) =
        some (.i32 (if decide (a ≤ k ∧ k ≤ b) then 1 else 0), endSt) := by
  intro hRange
  cases h : decide (a ≤ k ∧ k ≤ b)
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, hRange]
    simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    dsimp only
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, hRange]
    simp only [↓reduceIte]
    jvm_auto_step
    dsimp only
    simp only [h, ↓reduceIte]
    jvm_auto_step

/-- End-to-end `ComparableOpenEndRange` membership: constructing `a..<b` via
`RangesKt__RangesKt.rangeUntil` and querying `RangesKt__RangesKt.contains` with `k` yields `1` iff
`a ≤ k ∧ k < b`. -/
theorem rangesKt_rangeUntil_then_contains_equiv (a b k : Int) :
    let hRange : JvmHeap SizeRangesExt :=
      { objects := #[.instance "kotlin/ranges/ComparableOpenEndRange"
          [("start", .ext (.comparable a)), ("endExclusive", .ext (.comparable b))]] }
    ∃ endSt,
      runJvmRes sizeRangesHooks 20 RangesKt__RangesKt_contains_2_prog
        (srInitState [(0, .heapRef 0), (1, .ext (.comparable k))] hRange) =
        some (.i32 (if decide (a ≤ k ∧ k < b) then 1 else 0), endSt) := by
  intro hRange
  cases h : decide (a ≤ k ∧ k < b)
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, hRange]
    simp only [Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
    dsimp only
    simp only [h, Bool.false_eq_true, ↓reduceIte]
    jvm_auto_step
  · jvm_to_fast
    dsimp only [srInitState, initJvmState, List.foldl, hRange]
    simp only [↓reduceIte]
    jvm_auto_step
    dsimp only
    simp only [h, ↓reduceIte]
    jvm_auto_step

end ExternalDeps.KotlinJvmVerification

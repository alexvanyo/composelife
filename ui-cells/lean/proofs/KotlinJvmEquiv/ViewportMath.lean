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

import Jvm.Proofs
import JvmSemantics
import SelectionDropJvmSemantics
import KotlinJvmBytecode
import models.ViewportMathModel
import theorems.ViewportMathModelTheorems

namespace UiCells.KotlinJvmVerification
open UiCells.KotlinJvmBytecode
open UiCells.Model
open UiCells.SelectionDropJvmSemantics (ieeeFloat32Compare ieeeFloat32HashCode)

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

/-- Typed boxed value extensions for `ViewportMath` JVM verification:
    distinct `boxedIntOffset`, `boxedOffset`, and `boxedFloat` prevent cross-type cast confusion
    and reject unboxed primitive `.f32` values for reference types (`Comparable`/`Number`). -/
inductive VpExt where
  | boxedIntOffset (v : UInt64)
  | boxedOffset (v : UInt64)
  | boxedFloat (f : Float32)
  deriving DecidableEq, Repr, Inhabited

abbrev VpVal := Jvm.JvmVal VpExt
abbrev VpState := Jvm.JvmState VpExt Unit

def initVpState (slots : List (Nat × VpVal)) (jh : Jvm.JvmHeap VpExt := {}) : VpState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def anchorsCls : String := "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d"
private def vpImplCls : String := "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl"
private def vpCls : String := "com/alexvanyo/composelife/ui/cells/CellWindowViewport"
private def surrCls : String := "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate"
private def trackCls : String := "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState"

private def ucIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == vpImplCls && sup == "com/alexvanyo/composelife/ui/cells/CellWindowViewportState") ||
  (sub == "MutableState" && sup == "androidx/compose/runtime/State") ||
  (sub == "MutableFloatState" && sup == "androidx/compose/runtime/FloatState") ||
  (sub == "FloatRange" && sup == "kotlin/ranges/ClosedRange") ||
  sup == "java/lang/Object"

def ucGetField? (h : Jvm.JvmHeap VpExt) (addr : Nat) (cls field : String) : Option VpVal :=
  match h.get? addr with
  | some obj => obj.getField? ucIsSubtype cls field
  | none => none

private def ucSetField? (h : Jvm.JvmHeap VpExt) (addr : Nat) (cls field : String) (v : VpVal) :
    Option (Jvm.JvmHeap VpExt) :=
  match h.get? addr with
  | some obj =>
    match obj.setField ucIsSubtype cls field v with
    | some obj' => some (h.set addr obj')
    | none => none
  | none => none

def packI32Pair (x y : Int32) : UInt64 :=
  (x.toUInt32.toUInt64 <<< 32) ||| y.toUInt32.toUInt64

def unpackI32X (p : UInt64) : Int32 := (p >>> 32).toUInt32.toInt32
def unpackI32Y (p : UInt64) : Int32 := p.toUInt32.toInt32

def packFloatPair (x y : Float32) : UInt64 :=
  ((UInt64.ofBitVec (x.toBits.toBitVec.signExtend 64)) <<< 32) |||
    ((UInt64.ofBitVec (y.toBits.toBitVec.signExtend 64)) &&& 4294967295)

/-- Exact IEEE-754 componentwise `Offset.minus-MK-Hz9U`. -/
def vpOffsetMinusExact (a b : UInt64) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  let bx := Float32.ofBits (b >>> 32).toUInt32
  let by_ := Float32.ofBits b.toUInt32
  packFloatPair (ax - bx) (ay - by_)

/-- Exact IEEE-754 componentwise `Offset.times-tuRUvjQ`. -/
def vpOffsetTimesExact (a : UInt64) (s : Float32) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  packFloatPair (ax * s) (ay * s)

/-- Exact IEEE-754 componentwise `Offset.div-tuRUvjQ`. -/
def vpOffsetDivExact (a : UInt64) (s : Float32) : UInt64 :=
  let ax := Float32.ofBits (a >>> 32).toUInt32
  let ay := Float32.ofBits a.toUInt32
  packFloatPair (ax / s) (ay / s)

/-- Exact IEEE-754 `IntOffsetKt.round-k-4lQ0M` via `UiCells.Model.offsetRoundToIntOffset?`
    (rounding both `Float32` lanes with Kotlin `Float.roundToInt()` / Java `Math.round(float)`,
    failing closed with `none` on `NaN`, matching `CellWindowEquiv.lean` and
    `SelectingBoxOverlaysBase.lean`). -/
def vpOffsetRoundExact (a : UInt64) : Option UInt64 :=
  UiCells.Model.offsetRoundToIntOffset? a

def vpFormatFloat32 (f : Float32) : String :=
  "Float#" ++ toString f.toBits

def allocFloatRange (h : Jvm.JvmHeap VpExt) (lo hi : Float32) : Nat × Jvm.JvmHeap VpExt :=
  h.alloc (.instance "FloatRange" [("lo", .f32 lo), ("hi", .f32 hi)])

def allocMutableState (h : Jvm.JvmHeap VpExt) (v : VpVal) : Nat × Jvm.JvmHeap VpExt :=
  h.alloc (.instance "MutableState" [("value", v)])

def allocMutableFloatState (h : Jvm.JvmHeap VpExt) (v : Float32) : Nat × Jvm.JvmHeap VpExt :=
  h.alloc (.instance "MutableFloatState" [("value", .f32 v)])

/-- Base (non-recursive) hooks for `GridDraggableAnchors2d`, `MutableCellWindowViewportStateImpl`,
    and `TrackingCellWindowViewportState`. -/
def mkViewportBaseHooks
    (winTopLeft : UInt64 := 0)
    (offsetMinus : UInt64 → UInt64 → UInt64 := fun a b => a - b)
    (offsetTimes : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetDiv : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetRound : UInt64 → Option UInt64 := fun a => some a)
    (winHash : UInt32 := 7)
    (winEq : Bool := true) :
    Jvm.JvmHooks VpExt Unit where
  isSubtypeOf := ucIsSubtype
  beqExt a b :=
    match a, b with
    | .boxedIntOffset x, .boxedIntOffset y => x == y
    | .boxedOffset x, .boxedOffset y => x == y
    | .boxedFloat x, .boxedFloat y => (x.isNaN && y.isNaN) || x.toBits == y.toBits
    | _, _ => false
  formatConcatArgExt _ _ v :=
    match v with
    | .f32 f => some (vpFormatFloat32 f)
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => true
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => true
    | "java/lang/Float", .ext (.boxedFloat _) => true
    | "java/lang/Comparable", .ext (.boxedFloat _) => true
    | "java/lang/Number", .ext (.boxedFloat _) => true
    | "java/lang/Object", .ext _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "java/lang/Float", .ext (.boxedFloat _) => some v
    | "java/lang/Comparable", .ext (.boxedFloat _) => some v
    | "java/lang/Number", .ext (.boxedFloat _) => some v
    | "java/lang/Object", .ext _ => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/geometry/Offset", "Companion" =>
      some (.allocRef "androidx/compose/ui/geometry/Offset$Companion")
    | "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion", "$$INSTANCE" =>
      some (.allocRef "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion")
    | _, _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      match recv with
      | .null => .inr none
      | _ =>
        if recv.isRef then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V", _ :: recv :: rest =>
      match recv with
      | .null => .inr none
      | _ =>
        if recv.isRef then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: recv :: rest =>
      if marker.isNull && recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate", "<init>",
        "(JFLkotlin/ranges/ClosedRange;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        marker :: rng :: sc :: off :: .heapRef addr :: rest =>
      if !marker.isNull then .inr none
      else
        match ucSetField? st.jvmHeap addr surrCls "offset" off with
        | some h1 =>
          match ucSetField? h1 addr surrCls "scale" sc with
          | some h2 =>
            match ucSetField? h2 addr surrCls "scaleRange" rng with
            | some h3 => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
            | none => .inr none
          | none => .inr none
        | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "java/lang/Number", "floatValue", "()F", .ext (.boxedFloat f) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J", .ext (.boxedOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getZero-F1C5BW0", "()J",
        .allocRef "androidx/compose/ui/geometry/Offset$Companion" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 0 :: rest })
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate", "getOffset-F1C5BW0", "()J",
        .heapRef addr :: rest =>
      match ucGetField? st.jvmHeap addr surrCls "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate", "getScale", "()F",
        .heapRef addr :: rest =>
      match ucGetField? st.jvmHeap addr surrCls "scale" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate", "getScaleRange",
        "()Lkotlin/ranges/ClosedRange;", .heapRef addr :: rest =>
      match ucGetField? st.jvmHeap addr surrCls "scaleRange" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/State", "getValue", "()Ljava/lang/Object;", .heapRef sAddr :: rest =>
      match ucGetField? st.jvmHeap sAddr "MutableState" "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableState", "setValue", "(Ljava/lang/Object;)V",
        v :: .heapRef sAddr :: rest =>
      match ucSetField? st.jvmHeap sAddr "MutableState" "value" v with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "androidx/compose/runtime/FloatState", "getFloatValue", "()F", .heapRef sAddr :: rest =>
      match ucGetField? st.jvmHeap sAddr "MutableFloatState" "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/MutableFloatState", "setFloatValue", "(F)V",
        v :: .heapRef sAddr :: rest =>
      match ucSetField? st.jvmHeap sAddr "MutableFloatState" "value" v with
      | some h' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "kotlin/ranges/ClosedRange", "isEmpty", "()Z", .heapRef rAddr :: rest =>
      match ucGetField? st.jvmHeap rAddr "FloatRange" "lo", ucGetField? st.jvmHeap rAddr "FloatRange" "hi" with
      | some (.f32 lo), some (.f32 hi) =>
        let emp : UInt32 := if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then 1 else 0
        .inl (some { st with pc := st.pc + 1, stack := .i32 emp :: rest })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackI32X p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackI32Y p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb =>
        let sum := packI32Pair (unpackI32X pa + unpackI32X pb) (unpackI32Y pa + unpackI32Y pb)
        .inl (some { st with pc := st.pc + 1, stack := .i64 sum :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffsetKt", "round-k-4lQ0M", "(J)J", v :: rest =>
      match v.asI64? with
      | some p =>
        match offsetRound p with
        | some r => .inl (some { st with pc := st.pc + 1, stack := .i64 r :: rest })
        | none => .inr none
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "minus-MK-Hz9U", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb => .inl (some { st with pc := st.pc + 1, stack := .i64 (offsetMinus pa pb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "times-tuRUvjQ", "(JF)J", s :: a :: rest =>
      match a.asI64?, s.asF32? with
      | some pa, some fs => .inl (some { st with pc := st.pc + 1, stack := .i64 (offsetTimes pa fs) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "div-tuRUvjQ", "(JF)J", s :: a :: rest =>
      match a.asI64?, s.asF32? with
      | some pa, some fs => .inl (some { st with pc := st.pc + 1, stack := .i64 (offsetDiv pa fs) :: rest })
      | _, _ => .inr none
    | "java/lang/Float", "valueOf", "(F)Ljava/lang/Float;", x :: rest =>
      match x.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
      | none => .inr none
    | "java/lang/Float", "hashCode", "(F)I", x :: rest =>
      match x.asF32? with
      | some f => .inl (some { st with pc := st.pc + 1, stack := .i32 (ieeeFloat32HashCode f) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (ieeeFloat32Compare va vb) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "getTopLeft-nOcc-ac", "(Landroidx/compose/ui/unit/IntRect;)J",
        recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i64 winTopLeft :: rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "toString-impl", "(Landroidx/compose/ui/unit/IntRect;)Ljava/lang/String;",
        recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .str "CW" :: rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "hashCode-impl", "(Landroidx/compose/ui/unit/IntRect;)I",
        recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i32 winHash :: rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "equals-impl0",
        "(Landroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/unit/IntRect;)Z",
        b :: a :: rest =>
      if a.isRef && !a.isNull && b.isRef && !b.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if winEq then 1 else 0) :: rest })
      else .inr none
    | "androidx/compose/runtime/SnapshotStateKt", "mutableStateOf$default",
        "(Ljava/lang/Object;Landroidx/compose/runtime/SnapshotMutationPolicy;ILjava/lang/Object;)Landroidx/compose/runtime/MutableState;",
        handler :: .i32 mask :: _ :: v :: rest =>
      if handler.isNull && (mask &&& 2) != 0 then
        let (addr, h') := allocMutableState st.jvmHeap v
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      else .inr none
    | "androidx/compose/runtime/PrimitiveSnapshotStateKt", "mutableFloatStateOf",
        "(F)Landroidx/compose/runtime/MutableFloatState;", v :: rest =>
      match v.asF32? with
      | some vf =>
        let (addr, h') := allocMutableFloatState st.jvmHeap vf
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "kotlin/ranges/RangesKt", "rangeTo", "(FF)Lkotlin/ranges/ClosedFloatingPointRange;",
        hi :: lo :: rest =>
      match lo.asF32?, hi.asF32? with
      | some vlo, some vhi =>
        let (addr, h') := allocFloatRange st.jvmHeap vlo vhi
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlin/ranges/RangesKt", "coerceIn",
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;",
        .heapRef rAddr :: .ext (.boxedFloat x) :: rest =>
      match ucGetField? st.jvmHeap rAddr "FloatRange" "lo", ucGetField? st.jvmHeap rAddr "FloatRange" "hi" with
      | some (.f32 lo), some (.f32 hi) =>
        if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then .inr none
        else
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat (coerceInFloatRange x { lo := lo, hi := hi })) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt", "getScale",
        "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;)F", .heapRef addr :: rest =>
      match ucGetField? st.jvmHeap addr vpImplCls "_scale$delegate" with
      | some (.heapRef sAddr) =>
        match ucGetField? st.jvmHeap sAddr "MutableFloatState" "value" with
        | some (.f32 f) => .inl (some { st with pc := st.pc + 1, stack := .f32 f :: rest })
        | _ => .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/ui/cells/CellWindowViewportStateKt", "getOffset",
        "(Lcom/alexvanyo/composelife/ui/cells/CellWindowViewportState;)J", .heapRef addr :: rest =>
      match ucGetField? st.jvmHeap addr vpImplCls "_offset$delegate" with
      | some (.heapRef sAddr) =>
        match ucGetField? st.jvmHeap sAddr "MutableState" "value" with
        | some (.ext (.boxedOffset v)) => .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _ => .inr none
      | _ => .inr none
    | _, _, _, _ => .inr none

/-- Fuel-bounded recursive hooks dispatching ALL `GridDraggableAnchors2d` and
    `MutableCellWindowViewportStateImpl` constructors, setters, getters, and bridge methods directly to their
    real lifted JVM bytecode programs (no hand-coded stubs bypassing `require` or clamping logic). -/
def mkViewportHooksDepth (depth : Nat)
    (winTopLeft : UInt64 := 0)
    (offsetMinus : UInt64 → UInt64 → UInt64 := fun a b => a - b)
    (offsetTimes : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetDiv : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetRound : UInt64 → Option UInt64 := fun a => some a)
    (winHash : UInt32 := 7)
    (winEq : Bool := true) :
    Jvm.JvmHooks VpExt Unit :=
  let base := mkViewportBaseHooks winTopLeft offsetMinus offsetTimes offsetDiv offsetRound winHash winEq
  match depth with
  | 0 => base
  | d + 1 =>
    let sub := mkViewportHooksDepth d winTopLeft offsetMinus offsetTimes offsetDiv offsetRound winHash winEq
    let callVoid (st : VpState) (fuel : Nat) (prog : List Jvm.JvmInstr)
        (slots : List (Nat × VpVal)) (rest : List VpVal) : Option VpState ⊕ Option VpVal :=
      match Jvm.runJvmRes sub fuel prog (initVpState slots st.jvmHeap) with
      | some (_, endSt) => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    let callVal (st : VpState) (fuel : Nat) (prog : List Jvm.JvmInstr)
        (slots : List (Nat × VpVal)) (rest : List VpVal) : Option VpState ⊕ Option VpVal :=
      match Jvm.runJvmRes sub fuel prog (initVpState slots st.jvmHeap) with
      | some (res, endSt) => .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    { base with
      stepInvokeSpecial := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "<init>",
            "(FLandroidx/compose/ui/unit/IntRect;)V", win :: px :: recv :: rest =>
          callVoid st 25 GridDraggableAnchors2d_init_prog [(0, recv), (1, px), (2, win)] rest
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "<init>",
            "(FLandroidx/compose/ui/unit/IntRect;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            m :: win :: px :: recv :: rest =>
          callVoid st 25 GridDraggableAnchors2d_init_1_prog [(0, recv), (1, px), (2, win), (3, m)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "<init>",
            "(JFLkotlin/ranges/ClosedRange;)V", rng :: sc :: off :: recv :: rest =>
          callVoid st 40 MutableCellWindowViewportStateImpl_init_prog
            [(0, recv), (1, off), (3, sc), (4, rng)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "<init>",
            "(JFLkotlin/ranges/ClosedRange;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
            m :: mask :: rng :: sc :: off :: recv :: rest =>
          callVoid st 40 MutableCellWindowViewportStateImpl_init_1_prog
            [(0, recv), (1, off), (3, sc), (4, rng), (5, mask), (6, m)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "<init>",
            "(Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;)V",
            surr :: recv :: rest =>
          callVoid st 40 MutableCellWindowViewportStateImpl_init_2_prog [(0, recv), (1, surr)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "<init>",
            "(JFLkotlin/ranges/ClosedRange;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
            m :: rng :: sc :: off :: recv :: rest =>
          callVoid st 40 MutableCellWindowViewportStateImpl_init_4_prog
            [(0, recv), (1, off), (3, sc), (4, rng), (5, m)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "get_offset-F1C5BW0",
            "()J", recv :: rest =>
          callVal st 25 MutableCellWindowViewportStateImpl_get_offset_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "set_offset-k-4lQ0M",
            "(J)V", v :: recv :: rest =>
          callVoid st 25 MutableCellWindowViewportStateImpl_set_offset_prog [(0, recv), (1, v)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "get_scaleRange",
            "()Lkotlin/ranges/ClosedRange;", recv :: rest =>
          callVal st 25 MutableCellWindowViewportStateImpl_get_scaleRange_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "set_scaleRange",
            "(Lkotlin/ranges/ClosedRange;)V", r :: recv :: rest =>
          callVoid st 25 MutableCellWindowViewportStateImpl_set_scaleRange_prog [(0, recv), (1, r)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "get_scale",
            "()F", recv :: rest =>
          callVal st 25 MutableCellWindowViewportStateImpl_get_scale_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "set_scale",
            "(F)V", f :: recv :: rest =>
          callVoid st 25 MutableCellWindowViewportStateImpl_set_scale_prog [(0, recv), (1, f)] rest
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "<init>",
            "(JF)V", sc :: off :: recv :: rest =>
          callVoid st 20 CellWindowViewport_init_prog [(0, recv), (1, off), (3, sc)] rest
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "<init>",
            "(JFLkotlin/jvm/internal/DefaultConstructorMarker;)V",
            marker :: sc :: off :: recv :: rest =>
          if marker.isNull then
            callVoid st 25 CellWindowViewport_init_1_prog [(0, recv), (1, off), (3, sc), (4, marker)] rest
          else .inr none
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "getSurrogate",
            "()Lcom/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl$Surrogate;",
            recv :: rest =>
          callVal st 30 MutableCellWindowViewportStateImpl_getSurrogate_prog [(0, recv)] rest
        | _, _, _, _ => base.stepInvokeSpecial st cls method desc
      stepInvokeVirtual := fun st cls method desc =>
        match cls, method, desc, st.stack with
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "positionOf-LwL6lJo", "(J)J",
            a :: recv :: rest =>
          callVal st 100 GridDraggableAnchors2d_positionOf_prog [(0, recv), (1, a)] rest
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "hasPositionFor--gyyYBs", "(J)Z",
            a :: recv :: rest =>
          callVal st 20 GridDraggableAnchors2d_hasPositionFor_prog [(0, recv), (1, a)] rest
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "closestAnchor-wUy82Zw", "(J)J",
            p :: recv :: rest =>
          callVal st 40 GridDraggableAnchors2d_closestAnchor_prog [(0, recv), (1, p)] rest
        | "com/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d", "copy-oxMBog8",
            "(FLandroidx/compose/ui/unit/IntRect;)Lcom/alexvanyo/composelife/ui/cells/GridDraggableAnchors2d;",
            win :: px :: recv :: rest =>
          callVal st 25 GridDraggableAnchors2d_copy_prog [(0, recv), (1, px), (2, win)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "getScaleRange",
            "()Lkotlin/ranges/ClosedRange;", recv :: rest =>
          callVal st 20 MutableCellWindowViewportStateImpl_getScaleRange_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "setScaleRange",
            "(Lkotlin/ranges/ClosedRange;)V", r :: recv :: rest =>
          callVoid st 40 MutableCellWindowViewportStateImpl_setScaleRange_prog [(0, recv), (1, r)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "setScale",
            "(F)V", f :: recv :: rest =>
          callVoid st 30 MutableCellWindowViewportStateImpl_setScale_prog [(0, recv), (1, f)] rest
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "getOffset-F1C5BW0", "()J",
            recv :: rest =>
          callVal st 10 CellWindowViewport_getOffset_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/CellWindowViewport", "getScale", "()F",
            recv :: rest =>
          callVal st 10 CellWindowViewport_getScale_prog [(0, recv)] rest
        | "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl", "setOffset-k-4lQ0M",
            "(J)V", v :: recv :: rest =>
          callVoid st 25 MutableCellWindowViewportStateImpl_setOffset_prog [(0, recv), (1, v)] rest
        | _, _, _, _ => base.stepInvokeVirtual st cls method desc }

/-- Full hooks for `GridDraggableAnchors2d`, `MutableCellWindowViewportStateImpl`,
    and `TrackingCellWindowViewportState` with real lifted bytecode dispatch (`depth = 8`). -/
def mkViewportHooks
    (winTopLeft : UInt64 := 0)
    (offsetMinus : UInt64 → UInt64 → UInt64 := fun a b => a - b)
    (offsetTimes : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetDiv : UInt64 → Float32 → UInt64 := fun a _ => a)
    (offsetRound : UInt64 → Option UInt64 := fun a => some a)
    (winHash : UInt32 := 7)
    (winEq : Bool := true) :
    Jvm.JvmHooks VpExt Unit :=
  mkViewportHooksDepth 8 winTopLeft offsetMinus offsetTimes offsetDiv offsetRound winHash winEq

abbrev viewportHooks : Jvm.JvmHooks VpExt Unit := mkViewportHooks

/-! ### GridDraggableAnchors2d (17 programs) -/

/-- Expected packed `Offset` returned by `GridDraggableAnchors2d.positionOf(anchor)`. -/
def expectedGridPositionOf
    (winTopLeft : UInt64) (offsetMinus : UInt64 → UInt64 → UInt64) (offsetTimes : UInt64 → Float32 → UInt64)
    (px : Float32) (anchor : UInt64) : UInt64 :=
  let aOff := packFloatPair (Jvm.i32ToFloat32 (unpackI32X anchor).toUInt32) (Jvm.i32ToFloat32 (unpackI32Y anchor).toUInt32)
  let wOff := packFloatPair (Jvm.i32ToFloat32 (unpackI32X winTopLeft).toUInt32) (Jvm.i32ToFloat32 (unpackI32Y winTopLeft).toUInt32)
  offsetTimes (offsetMinus aOff wOff) px

theorem gridDraggableAnchors2d_core_equiv (px : Float32) (anchor pos winTopLeft : UInt64)
    (offsetDiv : UInt64 → Float32 → UInt64) (offsetRound : UInt64 → UInt64) :
    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls [])
     ∃ endSt, Jvm.runJvmRes viewportHooks 25 GridDraggableAnchors2d_init_prog
       (initVpState [(0, .heapRef p.1), (1, .f32 px), (2, .allocRef "W")] p.2) = some (.unit, endSt) ∧
       ucGetField? endSt.jvmHeap p.1 anchorsCls "scaledCellPixelSize" = some (.f32 px) ∧
       ucGetField? endSt.jvmHeap p.1 anchorsCls "cellWindow" = some (.allocRef "W") ∧
       ucGetField? endSt.jvmHeap p.1 anchorsCls "size" = some (.i32 2147483647)) ∧
    Jvm.runJvm viewportHooks 10 GridDraggableAnchors2d_hasPositionFor_prog
      (initVpState [(0, .allocRef "A"), (1, .i64 anchor)]) = some (.i32 1) ∧
    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
       [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W"), ("size", .i32 2147483647)])
     Jvm.runJvm viewportHooks 10 GridDraggableAnchors2d_getSize_prog
       (initVpState [(0, .heapRef p.1)] p.2) = some (.i32 2147483647)) ∧
    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
       [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W"), ("size", .i32 2147483647)])
     Jvm.runJvm viewportHooks 10 GridDraggableAnchors2d_component1_prog
       (initVpState [(0, .heapRef p.1)] p.2) = some (.f32 px)) ∧
    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
       [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W"), ("size", .i32 2147483647)])
     Jvm.runJvm viewportHooks 10 GridDraggableAnchors2d_component2_prog
       (initVpState [(0, .heapRef p.1)] p.2) = some (.allocRef "W")) ∧
    (let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
       [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W")])
     let r := offsetRound (offsetDiv pos px)
     Jvm.runJvm (mkViewportHooks (winTopLeft := winTopLeft) (offsetDiv := offsetDiv)
       (offsetRound := fun a => some (offsetRound a))) 25
       GridDraggableAnchors2d_closestAnchor_prog
       (initVpState [(0, .heapRef p.1), (1, .i64 pos)] p.2) =
       some (.i64 (packI32Pair (unpackI32X r + unpackI32X winTopLeft) (unpackI32Y r + unpackI32Y winTopLeft)))) :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact coordinate verification of `GridDraggableAnchors2d.positionOf`, real bridge dispatch for
    `positionOf_1` / `hasPositionFor_1` / `closestAnchor_1`, `copy` / `copy$default`, real `toString`,
    canonical `hashCode`, `equals`, `init_1`, and `<clinit>`. -/
theorem gridDraggableAnchors2d_positionOf_and_bridges_equiv (px : Float32) (anchor pos winTopLeft : UInt64)
    (offsetMinus : UInt64 → UInt64 → UInt64) (offsetTimes : UInt64 → Float32 → UInt64)
    (offsetDiv : UInt64 → Float32 → UInt64) (offsetRound : UInt64 → UInt64) :
    let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
      [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W")])
    let hooks := mkViewportHooks
      (winTopLeft := winTopLeft) (offsetMinus := offsetMinus) (offsetTimes := offsetTimes)
      (offsetDiv := offsetDiv) (offsetRound := fun a => some (offsetRound a))
    let expPos := expectedGridPositionOf winTopLeft offsetMinus offsetTimes px anchor
    let rClosest := offsetRound (offsetDiv pos px)
    let expClosest := packI32Pair (unpackI32X rClosest + unpackI32X winTopLeft)
      (unpackI32Y rClosest + unpackI32Y winTopLeft)
    Jvm.runJvm hooks 100 GridDraggableAnchors2d_positionOf_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 anchor)] p.2) = some (.i64 expPos) ∧
    Jvm.runJvm hooks 20 GridDraggableAnchors2d_positionOf_1_prog
      (initVpState [(0, .heapRef p.1), (1, .ext (.boxedIntOffset anchor))] p.2) = some (.i64 expPos) ∧
    Jvm.runJvm hooks 20 GridDraggableAnchors2d_hasPositionFor_1_prog
      (initVpState [(0, .heapRef p.1), (1, .ext (.boxedIntOffset anchor))] p.2) = some (.i32 1) ∧
    Jvm.runJvm hooks 20 GridDraggableAnchors2d_closestAnchor_1_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 pos)] p.2) = some (.ext (.boxedIntOffset expClosest)) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 20 GridDraggableAnchors2d_copy_prog
      (initVpState [(0, .heapRef p.1), (1, .f32 px), (2, .allocRef "W")] p.2) = some (.heapRef 1, endSt) ∧
      ucGetField? endSt.jvmHeap 1 anchorsCls "scaledCellPixelSize" = some (.f32 px) ∧
      ucGetField? endSt.jvmHeap 1 anchorsCls "cellWindow" = some (.allocRef "W")) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 GridDraggableAnchors2d_copy_oxMBog8_default_prog
      (initVpState [(0, .heapRef p.1), (1, .f32 0.0), (2, .null), (3, .i32 3)] p.2) = some (.heapRef 1, endSt) ∧
      ucGetField? endSt.jvmHeap 1 anchorsCls "scaledCellPixelSize" = some (.f32 px) ∧
      ucGetField? endSt.jvmHeap 1 anchorsCls "cellWindow" = some (.allocRef "W")) ∧
    Jvm.runJvm viewportHooks 20 GridDraggableAnchors2d_toString_prog
      (initVpState [(0, .heapRef p.1)] p.2) =
      some (.str ("GridDraggableAnchors2d(scaledCellPixelSize=" ++ vpFormatFloat32 px ++ ", cellWindow=CW)")) ∧
    Jvm.runJvm viewportHooks 20 GridDraggableAnchors2d_hashCode_prog
      (initVpState [(0, .heapRef p.1)] p.2) = some (.i32 (ieeeFloat32HashCode px * 31 + 7)) ∧
    Jvm.runJvm viewportHooks 20 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef p.1), (1, .heapRef p.1)] p.2) = some (.i32 1) ∧
    (let pe := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls [])
     ∃ endSt, Jvm.runJvmRes viewportHooks 15 GridDraggableAnchors2d_init_1_prog
       (initVpState [(0, .heapRef pe.1), (1, .f32 px), (2, .allocRef "W")] pe.2) = some (.unit, endSt) ∧
       ucGetField? endSt.jvmHeap pe.1 anchorsCls "scaledCellPixelSize" = some (.f32 px)) ∧
    Jvm.runJvm viewportHooks 10 GridDraggableAnchors2d_clinit_prog (initVpState []) = some .unit :=
  ⟨rfl, rfl, rfl, rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
   by change some (Jvm.JvmVal.str _) = some (Jvm.JvmVal.str _); congr 2,
   rfl, rfl, ⟨_, rfl, rfl⟩, rfl⟩

/-- `GridDraggableAnchors2d.equals` across `null`, wrong type, distinct equal/unequal instances,
    signed zero distinction (`-0.0 ≠ +0.0`), canonical NaN equality, and window mismatch. -/
theorem gridDraggableAnchors2d_equals_full_equiv :
    let mk2 (p1 p2 : Float32) : Jvm.JvmHeap VpExt :=
      { objects := #[
          .instance anchorsCls [("scaledCellPixelSize", .f32 p1), ("cellWindow", .allocRef "W1")],
          .instance anchorsCls [("scaledCellPixelSize", .f32 p2), ("cellWindow", .allocRef "W2")]] }
    let jhWrong : Jvm.JvmHeap VpExt :=
      { objects := #[
          .instance anchorsCls [("scaledCellPixelSize", .f32 1.0), ("cellWindow", .allocRef "W1")],
          .instance "java/lang/Object" []] }
    Jvm.runJvm viewportHooks 25 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .null)] (mk2 1.0 1.0)) = some (.i32 0) ∧
    Jvm.runJvm viewportHooks 25 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)] jhWrong) = some (.i32 0) ∧
    Jvm.runJvm viewportHooks 35 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)] (mk2 12.0 12.0)) = some (.i32 1) ∧
    Jvm.runJvm viewportHooks 35 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)] (mk2 12.0 16.0)) = some (.i32 0) ∧
    Jvm.runJvm viewportHooks 35 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)]
        (mk2 (Float32.ofBits 0x80000000) (Float32.ofBits 0x00000000))) = some (.i32 0) ∧
    Jvm.runJvm viewportHooks 35 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)]
        (mk2 (Float32.ofBits 0x7fc00000) (Float32.ofBits 0x7fc00001))) = some (.i32 1) ∧
    Jvm.runJvm (mkViewportHooks (winEq := false)) 35 GridDraggableAnchors2d_equals_prog
      (initVpState [(0, .heapRef 0), (1, .heapRef 1)] (mk2 12.0 12.0)) = some (.i32 0) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Cast-confusion guard: casting a boxed `Offset` to `IntOffset` in `positionOf_1` fails closed (`none`). -/
theorem gridDraggableAnchors2d_offset_cast_fails_closed (px : Float32) (v : UInt64) :
    let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
      [("scaledCellPixelSize", .f32 px), ("cellWindow", .allocRef "W")])
    Jvm.runJvm viewportHooks 20 GridDraggableAnchors2d_positionOf_1_prog
      (initVpState [(0, .heapRef p.1), (1, .ext (.boxedOffset v))] p.2) = none := rfl

/-- **Exact Rounding vs Floor Distinguishing Witness for `GridDraggableAnchors2d.closestAnchor` (W3-C4)**:
    Executes the REAL lifted `GridDraggableAnchors2d_closestAnchor_prog` bytecode under exact
    IEEE-754 division (`vpOffsetDivExact`) and Kotlin `Float.roundToInt()` (`vpOffsetRoundExact`):
    1. At `pos = (6.0f, 6.0f)`, `scale = 10.0f` (`0.6f`), `winTopLeft = (0, 0)`:
       `GridDraggableAnchors2d.closestAnchor` returns `IntOffset(1, 1)` (matching `gridHandleClosest 0 10 6 = 1`),
       strictly distinguishing it from floor-division `cellTileAtPixel 0 10 6 = 0`!
    2. At `pos = (16.0f, -4.0f)`, `scale = 10.0f` (`(1.6f, -0.4f)`), `winTopLeft = (3, -2)`:
       `GridDraggableAnchors2d.closestAnchor` returns `IntOffset(5, -2)` (matching
       `(gridHandleClosest 3 10 16, gridHandleClosest (-2) 10 (-4))`), whereas floor division
       gives `(cellTileAtPixel 3 10 16, cellTileAtPixel (-2) 10 (-4)) = (4, -3)`!
    3. At `pos = (4.0f, -6.0f)`, `scale = 10.0f` (`(0.4f, -0.6f)`), `winTopLeft = (0, 0)`:
       `GridDraggableAnchors2d.closestAnchor` returns `IntOffset(0, -1)`! -/
theorem gridDraggableAnchors2d_closestAnchor_exact_rounding_witness :
    let tenF : Float32 := Float32.ofBits 0x41200000   -- 10.0f
    let p := ({} : Jvm.JvmHeap VpExt).alloc (.instance anchorsCls
      [("scaledCellPixelSize", .f32 tenF), ("cellWindow", .allocRef "W")])
    let hooks0 := mkViewportHooks
      (winTopLeft := packI32Pair 0 0)
      (offsetDiv := vpOffsetDivExact) (offsetRound := vpOffsetRoundExact)
    let hooksShift := mkViewportHooks
      (winTopLeft := packI32Pair 3 (-2))
      (offsetDiv := vpOffsetDivExact) (offsetRound := vpOffsetRoundExact)
    let pos06 := packFloatPair (Float32.ofBits 0x40c00000) (Float32.ofBits 0x40c00000) -- (6.0f, 6.0f) -> (0.6f, 0.6f)
    let pos16m04 := packFloatPair (Float32.ofBits 0x41800000) (Float32.ofBits 0xc0800000) -- (16.0f, -4.0f) -> (1.6f, -0.4f)
    let pos04m06 := packFloatPair (Float32.ofBits 0x40800000) (Float32.ofBits 0xc0c00000) -- (4.0f, -6.0f) -> (0.4f, -0.6f)
    let posNaN := packFloatPair (Float32.ofBits 0x7fc00000) (Float32.ofBits 0x40c00000)   -- (NaN, 6.0f) fails closed
    Jvm.runJvm hooks0 25 GridDraggableAnchors2d_closestAnchor_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 pos06)] p.2) = some (.i64 (packI32Pair 1 1)) ∧
    gridHandleClosest 0 10 6 = 1 ∧
    cellTileAtPixel 0 10 6 = 0 ∧
    Jvm.runJvm hooksShift 25 GridDraggableAnchors2d_closestAnchor_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 pos16m04)] p.2) = some (.i64 (packI32Pair 5 (-2))) ∧
    gridHandleClosest 3 10 16 = 5 ∧ gridHandleClosest (-2) 10 (-4) = -2 ∧
    cellTileAtPixel 3 10 16 = 4 ∧ cellTileAtPixel (-2) 10 (-4) = -3 ∧
    Jvm.runJvm hooks0 25 GridDraggableAnchors2d_closestAnchor_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 pos04m06)] p.2) = some (.i64 (packI32Pair 0 (-1))) ∧
    Jvm.runJvm hooks0 25 GridDraggableAnchors2d_closestAnchor_prog
      (initVpState [(0, .heapRef p.1), (1, .i64 posNaN)] p.2) = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### MutableCellWindowViewportStateImpl (21 programs) & TrackingCellWindowViewportState -/

private theorem vp_setScaleRange_subSetScale (oldLo oldHi newLo newHi curScale : Float32)
    (hemp : ({ lo := newLo, hi := newHi } : FloatRangeModel).isEmpty = false) :
    let p0 := allocFloatRange {} oldLo oldHi
    let p1 := allocFloatRange p0.2 newLo newHi
    let p2 := allocMutableState p1.2 (.heapRef p0.1)
    let p3 := allocMutableFloatState p2.2 curScale
    let p4 := p3.2.alloc (.instance vpImplCls
      [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
    let hAfterRng := (ucSetField? p4.2 p2.1 "MutableState" "value" (.heapRef p1.1)).getD p4.2
    Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
      (initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng) =
    some (.unit,
      { initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng with
        pc := 10, stack := [],
        jvmHeap := (ucSetField? hAfterRng p3.1 "MutableFloatState" "value"
          (.f32 (coerceInFloatRange curScale { lo := newLo, hi := newHi }))).getD hAfterRng }) := by
  dsimp only
  let p0 := allocFloatRange {} oldLo oldHi
  let p1 := allocFloatRange p0.2 newLo newHi
  let p2 := allocMutableState p1.2 (.heapRef p0.1)
  let p3 := allocMutableFloatState p2.2 curScale
  let p4 := p3.2.alloc (.instance vpImplCls
    [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
  let hAfterRng := (ucSetField? p4.2 p2.1 "MutableState" "value" (.heapRef p1.1)).getD p4.2
  have h0to6' :
      Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
        (initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng) =
      Jvm.runJvmRes (mkViewportHooksDepth 7) 24 MutableCellWindowViewportStateImpl_setScale_prog
        { initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng with
          pc := 6, stack := [.heapRef p1.1, .ext (.boxedFloat curScale), .heapRef p4.1] } := rfl
  have hs6 : Jvm.stepInstr (mkViewportHooksDepth 7)
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn"
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;")
      { initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng with
        pc := 6, stack := [.heapRef p1.1, .ext (.boxedFloat curScale), .heapRef p4.1] } =
      if ({ lo := newLo, hi := newHi } : FloatRangeModel).isEmpty then .inr none
      else .inl (some
        { initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng with
          pc := 7
          stack := [.ext (.boxedFloat (coerceInFloatRange curScale { lo := newLo, hi := newHi })), .heapRef p4.1] }) := rfl
  rw [h0to6', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 7) 23 _ _ _ rfl rfl, hs6, hemp]
  rfl

/-- Universal symbolic verification of the `MutableCellWindowViewportStateImpl.setScaleRange` bug fix
    across ALL `(oldLo oldHi newLo newHi curScale : Float32)`:
    - rejects ANY empty new range (`newLo > newHi` or either bound `NaN`) by throwing `IllegalArgumentException` (`none`);
    - accepts ANY non-empty new range, updating `_scaleRange$delegate` and re-clamping `curScale` via `coerceInFloatRange`. -/
theorem mutableViewport_setScaleRange_symbolic (oldLo oldHi newLo newHi curScale : Float32) :
    let p0 := allocFloatRange {} oldLo oldHi
    let p1 := allocFloatRange p0.2 newLo newHi
    let p2 := allocMutableState p1.2 (.heapRef p0.1)
    let p3 := allocMutableFloatState p2.2 curScale
    let p4 := p3.2.alloc (.instance vpImplCls
      [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
    (let rng : FloatRangeModel := { lo := newLo, hi := newHi }
     if rng.isEmpty then
       Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
         (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = none
     else
       ∃ endSt,
         Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
           (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = some (.unit, endSt) ∧
         ucGetField? endSt.jvmHeap p2.1 "MutableState" "value" = some (.heapRef p1.1) ∧
         ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" =
           some (.f32 (coerceInFloatRange curScale rng))) := by
  dsimp only
  let p0 := allocFloatRange {} oldLo oldHi
  let p1 := allocFloatRange p0.2 newLo newHi
  let p2 := allocMutableState p1.2 (.heapRef p0.1)
  let p3 := allocMutableFloatState p2.2 curScale
  let p4 := p3.2.alloc (.instance vpImplCls
    [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
  let st0 := initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2
  have h0to4 : Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog st0 =
      Jvm.runJvmRes viewportHooks 36 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { st0 with pc := 4, stack := [.heapRef p1.1] } := rfl
  have hstep4 : Jvm.stepInstr viewportHooks
      (.invokeinterface "kotlin/ranges/ClosedRange" "isEmpty" "()Z")
      { st0 with pc := 4, stack := [.heapRef p1.1] } =
      .inl (some
        { st0 with
          pc := 5
          stack := [.i32 (if ({ lo := newLo, hi := newHi } : FloatRangeModel).isEmpty then 1 else 0)] }) := rfl
  cases hemp : ({ lo := newLo, hi := newHi } : FloatRangeModel).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change ∃ endSt, Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog st0 =
        some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p2.1 "MutableState" "value" = some (.heapRef p1.1) ∧
      ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" =
        some (.f32 (coerceInFloatRange curScale { lo := newLo, hi := newHi }))
    rw [h0to4, Jvm.runJvmRes_nonbranch viewportHooks 35 _ _ _ rfl rfl, hstep4, hemp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let hAfterRng := (ucSetField? p4.2 p2.1 "MutableState" "value" (.heapRef p1.1)).getD p4.2
    have h5to27 : Jvm.runJvmRes viewportHooks 35 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { st0 with pc := 5, stack := [.i32 0] } =
        Jvm.runJvmRes viewportHooks 24 MutableCellWindowViewportStateImpl_setScaleRange_prog
          { st0 with pc := 27, stack := [.f32 curScale, .heapRef p4.1], jvmHeap := hAfterRng } := rfl
    rw [h5to27]
    have hstep27 : Jvm.stepInstr viewportHooks
        (.invokevirtual "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" "setScale" "(F)V")
        { st0 with pc := 27, stack := [.f32 curScale, .heapRef p4.1], jvmHeap := hAfterRng } =
        Sum.inl (some
          { st0 with
            pc := 28
            stack := []
            jvmHeap := (ucSetField? hAfterRng p3.1 "MutableFloatState" "value"
              (.f32 (coerceInFloatRange curScale { lo := newLo, hi := newHi }))).getD hAfterRng }) := by
      change (match Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
          (initVpState [(0, .heapRef p4.1), (1, .f32 curScale)] hAfterRng) with
        | some (_, endSt) => Sum.inl (some { st0 with pc := 28, stack := [], jvmHeap := endSt.jvmHeap })
        | none => Sum.inr none) = _
      rw [vp_setScaleRange_subSetScale oldLo oldHi newLo newHi curScale hemp]
    rw [Jvm.runJvmRes_nonbranch viewportHooks 23 _ _ _ rfl rfl, hstep27]
    exact ⟨_, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    change Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog st0 = none
    rw [h0to4, Jvm.runJvmRes_nonbranch viewportHooks 35 _ _ _ rfl rfl, hstep4, hemp]
    rfl

theorem mutableViewport_setScaleRange_bugfix_equiv :
    -- Valid existing range [0.5, 2.0], attempting to set empty new range [2.0, 0.5] MUST throw (return none)!
    (let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
     let p1 := allocFloatRange p0.2 (2.0 : Float32) (0.5 : Float32)
     let p2 := allocMutableState p1.2 (.heapRef p0.1)
     let p3 := allocMutableFloatState p2.2 (1.0 : Float32)
     let p4 := p3.2.alloc (.instance vpImplCls
       [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
     Jvm.runJvm viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
       (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = none) ∧
    -- NaN lower bound [NaN, 2.0] MUST be rejected as empty (return none)!
    (let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
     let p1 := allocFloatRange p0.2 (Float32.ofBits 0x7fc00000) (2.0 : Float32)
     let p2 := allocMutableState p1.2 (.heapRef p0.1)
     let p3 := allocMutableFloatState p2.2 (1.0 : Float32)
     let p4 := p3.2.alloc (.instance vpImplCls
       [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
     Jvm.runJvm viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
       (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = none) ∧
    -- NaN upper bound [0.5, NaN] MUST be rejected as empty (return none)!
    (let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
     let p1 := allocFloatRange p0.2 (0.5 : Float32) (Float32.ofBits 0x7fc00000)
     let p2 := allocMutableState p1.2 (.heapRef p0.1)
     let p3 := allocMutableFloatState p2.2 (1.0 : Float32)
     let p4 := p3.2.alloc (.instance vpImplCls
       [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
     Jvm.runJvm viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
       (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = none) ∧
    -- Valid new range [2.0, 4.0] succeeds and re-clamps scale upward: 1.0 -> 2.0!
    (let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
     let p1 := allocFloatRange p0.2 (2.0 : Float32) (4.0 : Float32)
     let p2 := allocMutableState p1.2 (.heapRef p0.1)
     let p3 := allocMutableFloatState p2.2 (1.0 : Float32)
     let p4 := p3.2.alloc (.instance vpImplCls
       [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
     ∃ endSt,
       Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
         (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = some (.unit, endSt) ∧
       ucGetField? endSt.jvmHeap p2.1 "MutableState" "value" = some (.heapRef p1.1) ∧
       ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" = some (.f32 (2.0 : Float32))) ∧
    -- Valid new range [0.5, 2.0] succeeds and re-clamps scale downward: 3.0 -> 2.0!
    (let p0 := allocFloatRange {} (0.5 : Float32) (4.0 : Float32)
     let p1 := allocFloatRange p0.2 (0.5 : Float32) (2.0 : Float32)
     let p2 := allocMutableState p1.2 (.heapRef p0.1)
     let p3 := allocMutableFloatState p2.2 (3.0 : Float32)
     let p4 := p3.2.alloc (.instance vpImplCls
       [("_scaleRange$delegate", .heapRef p2.1), ("_scale$delegate", .heapRef p3.1)])
     ∃ endSt,
       Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
         (initVpState [(0, .heapRef p4.1), (1, .heapRef p1.1)] p4.2) = some (.unit, endSt) ∧
       ucGetField? endSt.jvmHeap p2.1 "MutableState" "value" = some (.heapRef p1.1) ∧
       ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" = some (.f32 (2.0 : Float32))) :=
  ⟨rfl, rfl, rfl, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Symbolic `setScale` verification for arbitrary `x` and non-empty `FloatRangeModel` (`lo`, `hi`). -/
theorem mutableViewport_setScale_clamps_equiv (x lo hi : Float32)
    (hne : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = false) :
    let p0 := allocFloatRange {} lo hi
    let p1 := allocMutableState p0.2 (.heapRef p0.1)
    let p2 := allocMutableFloatState p1.2 (1.0 : Float32)
    let p3 := p2.2.alloc (.instance vpImplCls
      [("_scaleRange$delegate", .heapRef p1.1), ("_scale$delegate", .heapRef p2.1)])
    ∃ endSt,
      Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog
        (initVpState [(0, .heapRef p3.1), (1, .f32 x)] p3.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p2.1 "MutableFloatState" "value" =
        some (.f32 (coerceInFloatRange x { lo := lo, hi := hi })) := by
  dsimp only
  let p0 := allocFloatRange {} lo hi
  let p1 := allocMutableState p0.2 (.heapRef p0.1)
  let p2 := allocMutableFloatState p1.2 (1.0 : Float32)
  let p3 := p2.2.alloc (.instance vpImplCls
    [("_scaleRange$delegate", .heapRef p1.1), ("_scale$delegate", .heapRef p2.1)])
  let st0 := initVpState [(0, .heapRef p3.1), (1, .f32 x)] p3.2
  have h0to6 : Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog st0 =
      Jvm.runJvmRes viewportHooks 24 MutableCellWindowViewportStateImpl_setScale_prog
        { st0 with pc := 6, stack := [.heapRef p0.1, .ext (.boxedFloat x), .heapRef p3.1] } := rfl
  let st7 : VpState :=
    { st0 with pc := 7, stack := [.ext (.boxedFloat (coerceInFloatRange x { lo := lo, hi := hi })), .heapRef p3.1] }
  have hstep6 : Jvm.stepInstr viewportHooks
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn"
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;")
      { st0 with pc := 6, stack := [.heapRef p0.1, .ext (.boxedFloat x), .heapRef p3.1] } =
      if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then .inr none else .inl (some st7) := rfl
  change ∃ endSt, Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog st0 =
      some (.unit, endSt) ∧ ucGetField? endSt.jvmHeap p2.1 "MutableFloatState" "value" =
      some (.f32 (coerceInFloatRange x { lo := lo, hi := hi }))
  rw [h0to6, Jvm.runJvmRes_nonbranch viewportHooks 23 _ _ _ rfl rfl, hstep6, hne]
  exact ⟨_, rfl, rfl⟩

/-- Soundness trap: `setScale` traps (`none`, matching Kotlin `RangesKt.coerceIn` throwing
    `IllegalArgumentException`) whenever the backing `FloatRangeModel` is empty (`lo > hi` or `NaN`). -/
theorem mutableViewport_setScale_emptyRange_traps (x lo hi : Float32)
    (hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = true) :
    let p0 := allocFloatRange {} lo hi
    let p1 := allocMutableState p0.2 (.heapRef p0.1)
    let p2 := allocMutableFloatState p1.2 (1.0 : Float32)
    let p3 := p2.2.alloc (.instance vpImplCls
      [("_scaleRange$delegate", .heapRef p1.1), ("_scale$delegate", .heapRef p2.1)])
    Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog
      (initVpState [(0, .heapRef p3.1), (1, .f32 x)] p3.2) = none := by
  dsimp only
  let p0 := allocFloatRange {} lo hi
  let p1 := allocMutableState p0.2 (.heapRef p0.1)
  let p2 := allocMutableFloatState p1.2 (1.0 : Float32)
  let p3 := p2.2.alloc (.instance vpImplCls
    [("_scaleRange$delegate", .heapRef p1.1), ("_scale$delegate", .heapRef p2.1)])
  let st0 := initVpState [(0, .heapRef p3.1), (1, .f32 x)] p3.2
  have h0to6 : Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog st0 =
      Jvm.runJvmRes viewportHooks 24 MutableCellWindowViewportStateImpl_setScale_prog
        { st0 with pc := 6, stack := [.heapRef p0.1, .ext (.boxedFloat x), .heapRef p3.1] } := rfl
  let st7 : VpState :=
    { st0 with pc := 7, stack := [.ext (.boxedFloat (coerceInFloatRange x { lo := lo, hi := hi })), .heapRef p3.1] }
  have hstep6 : Jvm.stepInstr viewportHooks
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn"
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;")
      { st0 with pc := 6, stack := [.heapRef p0.1, .ext (.boxedFloat x), .heapRef p3.1] } =
      if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then .inr none else .inl (some st7) := rfl
  change Jvm.runJvmRes viewportHooks 30 MutableCellWindowViewportStateImpl_setScale_prog st0 = none
  rw [h0to6, Jvm.runJvmRes_nonbranch viewportHooks 23 _ _ _ rfl rfl, hstep6, hemp]
  rfl

/-- Read the current offset value from a `MutableCellWindowViewportStateImpl` heap instance via `_offset$delegate`. -/
def vpReadOffset? (h : Jvm.JvmHeap VpExt) (addr : Nat) : Option VpVal :=
  match ucGetField? h addr vpImplCls "_offset$delegate" with
  | some (.heapRef d) => ucGetField? h d "MutableState" "value"
  | _ => none

/-- Read the current scale value from a `MutableCellWindowViewportStateImpl` heap instance via `_scale$delegate`. -/
def vpReadScale? (h : Jvm.JvmHeap VpExt) (addr : Nat) : Option VpVal :=
  match ucGetField? h addr vpImplCls "_scale$delegate" with
  | some (.heapRef d) => ucGetField? h d "MutableFloatState" "value"
  | _ => none

/-- Read the current `scaleRange` ref from a `MutableCellWindowViewportStateImpl` heap instance via `_scaleRange$delegate`. -/
def vpReadScaleRange? (h : Jvm.JvmHeap VpExt) (addr : Nat) : Option VpVal :=
  match ucGetField? h addr vpImplCls "_scaleRange$delegate" with
  | some (.heapRef d) => ucGetField? h d "MutableState" "value"
  | _ => none

theorem mutableViewport_init_default_equiv :
    let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
    let p1 := p0.2.alloc (.instance vpImplCls [])
    ∃ endSt,
      Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_1_prog
        (initVpState [(0, .heapRef p1.1), (1, .i64 0), (3, .f32 0.0), (4, .null), (5, .i32 7), (6, .null)] p1.2) =
        some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p1.1 = some (.ext (.boxedOffset 0)) ∧
      vpReadScale? endSt.jvmHeap p1.1 = some (.f32 (1.0 : Float32)) :=
  ⟨_, rfl, rfl, rfl⟩

private def vpInitHPre27 (off : UInt64) (sc lo hi : Float32) : Jvm.JvmHeap VpExt :=
  { objects := #[
      .instance "FloatRange" [("lo", .f32 lo), ("hi", .f32 hi)],
      .instance vpImplCls [
        ("_scale$delegate", .heapRef 4),
        ("_scaleRange$delegate", .heapRef 3),
        ("_offset$delegate", .heapRef 2)
      ],
      .instance "MutableState" [("value", .ext (.boxedOffset off))],
      .instance "MutableState" [("value", .heapRef 0)],
      .instance "MutableFloatState" [("value", .f32 sc)]
    ] }

private def vpInitHPostScale (off : UInt64) (sc lo hi : Float32) : Jvm.JvmHeap VpExt :=
  { objects := #[
      .instance "FloatRange" [("lo", .f32 lo), ("hi", .f32 hi)],
      .instance vpImplCls [
        ("_scale$delegate", .heapRef 4),
        ("_scaleRange$delegate", .heapRef 3),
        ("_offset$delegate", .heapRef 2)
      ],
      .instance "MutableState" [("value", .ext (.boxedOffset off))],
      .instance "MutableState" [("value", .heapRef 0)],
      .instance "MutableFloatState" [("value", .f32 (coerceInFloatRange sc { lo := lo, hi := hi }))]
    ] }

private theorem vp_init_subSetScale6 (off : UInt64) (sc lo hi : Float32)
    (hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = false) :
    Jvm.runJvmRes (mkViewportHooksDepth 6) 30 MutableCellWindowViewportStateImpl_setScale_prog
      (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi)) =
    some (.unit,
      { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi) with
        pc := 10, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
  have h0to6' :
      Jvm.runJvmRes (mkViewportHooksDepth 6) 30 MutableCellWindowViewportStateImpl_setScale_prog
        (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi)) =
      Jvm.runJvmRes (mkViewportHooksDepth 6) 24 MutableCellWindowViewportStateImpl_setScale_prog
        { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi) with
          pc := 6, stack := [.heapRef 0, .ext (.boxedFloat sc), .heapRef 1] } := rfl
  have hs6 : Jvm.stepInstr (mkViewportHooksDepth 6)
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn"
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;")
      { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi) with
        pc := 6, stack := [.heapRef 0, .ext (.boxedFloat sc), .heapRef 1] } =
      if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then .inr none
      else .inl (some
        { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi) with
          pc := 7, stack := [.ext (.boxedFloat (coerceInFloatRange sc { lo := lo, hi := hi })), .heapRef 1] }) := rfl
  rw [h0to6', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 6) 23 _ _ _ rfl rfl, hs6, hemp]
  rfl

private theorem vp_init_subSetScale7 (off : UInt64) (sc lo hi : Float32)
    (hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = false) :
    Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
      (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi)) =
    some (.unit,
      { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi) with
        pc := 10, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
  have h0to6' :
      Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
        (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi)) =
      Jvm.runJvmRes (mkViewportHooksDepth 7) 24 MutableCellWindowViewportStateImpl_setScale_prog
        { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi) with
          pc := 6, stack := [.heapRef 0, .ext (.boxedFloat sc), .heapRef 1] } := rfl
  have hs6 : Jvm.stepInstr (mkViewportHooksDepth 7)
      (.invokestatic "kotlin/ranges/RangesKt" "coerceIn"
        "(Ljava/lang/Comparable;Lkotlin/ranges/ClosedRange;)Ljava/lang/Comparable;")
      { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi) with
        pc := 6, stack := [.heapRef 0, .ext (.boxedFloat sc), .heapRef 1] } =
      if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then .inr none
      else .inl (some
        { initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi) with
          pc := 7, stack := [.ext (.boxedFloat (coerceInFloatRange sc { lo := lo, hi := hi })), .heapRef 1] }) := rfl
  rw [h0to6', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 7) 23 _ _ _ rfl rfl, hs6, hemp]
  rfl

private theorem vp_init_subSetScaleRange (off : UInt64) (sc lo hi : Float32)
    (hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = false) :
    Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
      (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) =
    some (.unit,
      { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
        pc := 28, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
  have h0to4' :
      Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
        (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) =
      Jvm.runJvmRes (mkViewportHooksDepth 7) 36 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 4, stack := [.heapRef 0] } := rfl
  have hs4 : Jvm.stepInstr (mkViewportHooksDepth 7)
      (.invokeinterface "kotlin/ranges/ClosedRange" "isEmpty" "()Z")
      { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
        pc := 4, stack := [.heapRef 0] } =
      .inl (some
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 5, stack := [.i32 (if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then 1 else 0)] }) := rfl
  rw [h0to4', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 7) 35 _ _ _ rfl rfl, hs4, hemp]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h5to27' :
      Jvm.runJvmRes (mkViewportHooksDepth 7) 35 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 5, stack := [.i32 0] } =
      Jvm.runJvmRes (mkViewportHooksDepth 7) 24 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 27, stack := [.f32 sc, .heapRef 1] } := rfl
  have hs27 : Jvm.stepInstr (mkViewportHooksDepth 7)
      (.invokevirtual "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" "setScale" "(F)V")
      { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
        pc := 27, stack := [.f32 sc, .heapRef 1] } =
      .inl (some
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 28, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
    change (match Jvm.runJvmRes (mkViewportHooksDepth 6) 30 MutableCellWindowViewportStateImpl_setScale_prog
        (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPre27 off sc lo hi)) with
      | some (_, endSt) => Sum.inl (some
          { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
            pc := 28, stack := [], jvmHeap := endSt.jvmHeap })
      | none => Sum.inr none) = _
    rw [vp_init_subSetScale6 off sc lo hi hemp]
  rw [h5to27', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 7) 23 _ _ _ rfl rfl, hs27]
  rfl

private theorem vp_init_subTrap (off : UInt64) (sc lo hi : Float32)
    (hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty = true) :
    Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
      (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) = none := by
  have h0to4' :
      Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
        (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) =
      Jvm.runJvmRes (mkViewportHooksDepth 7) 36 MutableCellWindowViewportStateImpl_setScaleRange_prog
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 4, stack := [.heapRef 0] } := rfl
  have hs4 : Jvm.stepInstr (mkViewportHooksDepth 7)
      (.invokeinterface "kotlin/ranges/ClosedRange" "isEmpty" "()Z")
      { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
        pc := 4, stack := [.heapRef 0] } =
      .inl (some
        { initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi) with
          pc := 5, stack := [.i32 (if ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty then 1 else 0)] }) := rfl
  rw [h0to4', Jvm.runJvmRes_nonbranch (mkViewportHooksDepth 7) 35 _ _ _ rfl rfl, hs4, hemp]
  rfl

private theorem vp_init_0to27 (off : UInt64) (sc lo hi : Float32) :
    let p0 := allocFloatRange {} lo hi
    let p1 := p0.2.alloc (.instance vpImplCls [])
    let st0 := initVpState [(0, .heapRef p1.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef p0.1)] p1.2
    Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog st0 =
      Jvm.runJvmRes viewportHooks 13 MutableCellWindowViewportStateImpl_init_prog
        { st0 with pc := 27, stack := [.heapRef 0, .heapRef 1], jvmHeap := vpInitHPre27 off sc lo hi } := rfl

/-- Universal symbolic verification of `MutableCellWindowViewportStateImpl.<init>` over arbitrary
    `(off : UInt64) (sc lo hi : Float32)`: traps on ANY empty range (`lo > hi` or `NaN`), and
    on ANY non-empty range stores `offset = off`, `scaleRange = [lo, hi]`, and `scale = coerceIn(sc, [lo, hi])`. -/
theorem mutableViewport_init_primary_symbolic (off : UInt64) (sc lo hi : Float32) :
    let p0 := allocFloatRange {} lo hi
    let p1 := p0.2.alloc (.instance vpImplCls [])
    let rng : FloatRangeModel := { lo := lo, hi := hi }
    if rng.isEmpty then
      Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog
        (initVpState [(0, .heapRef p1.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef p0.1)] p1.2) = none
    else
      ∃ endSt,
        Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog
          (initVpState [(0, .heapRef p1.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef p0.1)] p1.2) =
          some (.unit, endSt) ∧
        vpReadOffset? endSt.jvmHeap p1.1 = some (.ext (.boxedOffset off)) ∧
        vpReadScaleRange? endSt.jvmHeap p1.1 = some (.heapRef p0.1) ∧
        vpReadScale? endSt.jvmHeap p1.1 = some (.f32 (coerceInFloatRange sc rng)) := by
  dsimp only
  let p0 := allocFloatRange {} lo hi
  let p1 := p0.2.alloc (.instance vpImplCls [])
  let st0 := initVpState [(0, .heapRef p1.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef p0.1)] p1.2
  cases hemp : ({ lo := lo, hi := hi } : FloatRangeModel).isEmpty
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hstep27 : Jvm.stepInstr viewportHooks
        (.invokevirtual "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" "setScaleRange" "(Lkotlin/ranges/ClosedRange;)V")
        { st0 with pc := 27, stack := [.heapRef 0, .heapRef 1], jvmHeap := vpInitHPre27 off sc lo hi } =
        Sum.inl (some { st0 with pc := 28, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
      change (match Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
          (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) with
        | some (_, endSt) => Sum.inl (some { st0 with pc := 28, stack := [], jvmHeap := endSt.jvmHeap })
        | none => Sum.inr none) = _
      rw [vp_init_subSetScaleRange off sc lo hi hemp]
    have hstep30 : Jvm.stepInstr viewportHooks
        (.invokevirtual "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" "setScale" "(F)V")
        { st0 with pc := 30, stack := [.f32 sc, .heapRef 1], jvmHeap := vpInitHPostScale off sc lo hi } =
        Sum.inl (some { st0 with pc := 31, stack := [], jvmHeap := vpInitHPostScale off sc lo hi }) := by
      change (match Jvm.runJvmRes (mkViewportHooksDepth 7) 30 MutableCellWindowViewportStateImpl_setScale_prog
          (initVpState [(0, .heapRef 1), (1, .f32 sc)] (vpInitHPostScale off sc lo hi)) with
        | some (_, endSt) => Sum.inl (some { st0 with pc := 31, stack := [], jvmHeap := endSt.jvmHeap })
        | none => Sum.inr none) = _
      rw [vp_init_subSetScale7 off sc lo hi hemp]
    change ∃ endSt, Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog st0 =
        some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap 1 = some (.ext (.boxedOffset off)) ∧
      vpReadScaleRange? endSt.jvmHeap 1 = some (.heapRef 0) ∧
      vpReadScale? endSt.jvmHeap 1 = some (.f32 (coerceInFloatRange sc { lo := lo, hi := hi }))
    rw [vp_init_0to27 off sc lo hi, Jvm.runJvmRes_nonbranch viewportHooks 12 _ _ _ rfl rfl, hstep27]
    dsimp only
    have h28to30 : Jvm.runJvmRes viewportHooks 12 MutableCellWindowViewportStateImpl_init_prog
        { st0 with pc := 28, stack := [], jvmHeap := vpInitHPostScale off sc lo hi } =
        Jvm.runJvmRes viewportHooks 10 MutableCellWindowViewportStateImpl_init_prog
          { st0 with pc := 30, stack := [.f32 sc, .heapRef 1], jvmHeap := vpInitHPostScale off sc lo hi } := rfl
    rw [h28to30, Jvm.runJvmRes_nonbranch viewportHooks 9 _ _ _ rfl rfl, hstep30]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    have hstep27 : Jvm.stepInstr viewportHooks
        (.invokevirtual "com/alexvanyo/composelife/ui/cells/MutableCellWindowViewportStateImpl" "setScaleRange" "(Lkotlin/ranges/ClosedRange;)V")
        { st0 with pc := 27, stack := [.heapRef 0, .heapRef 1], jvmHeap := vpInitHPre27 off sc lo hi } = Sum.inr none := by
      change (match Jvm.runJvmRes (mkViewportHooksDepth 7) 40 MutableCellWindowViewportStateImpl_setScaleRange_prog
          (initVpState [(0, .heapRef 1), (1, .heapRef 0)] (vpInitHPre27 off sc lo hi)) with
        | some (_, endSt) => Sum.inl (some { st0 with pc := 28, stack := [], jvmHeap := endSt.jvmHeap })
        | none => Sum.inr none) = Sum.inr none
      rw [vp_init_subTrap off sc lo hi hemp]
    change Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog st0 = none
    rw [vp_init_0to27 off sc lo hi, Jvm.runJvmRes_nonbranch viewportHooks 12 _ _ _ rfl rfl, hstep27]

set_option maxHeartbeats 400000 in
theorem mutableViewport_init_primary_equiv (off : UInt64) (sc : Float32) :
    let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
    let p1 := p0.2.alloc (.instance vpImplCls [])
    let pEmpty := allocFloatRange {} (2.0 : Float32) (0.5 : Float32)
    let pEmptySelf := pEmpty.2.alloc (.instance vpImplCls [])
    (∃ endSt,
      Jvm.runJvmRes viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog
        (initVpState [(0, .heapRef p1.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef p0.1)] p1.2) =
        some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p1.1 = some (.ext (.boxedOffset off)) ∧
      vpReadScaleRange? endSt.jvmHeap p1.1 = some (.heapRef p0.1) ∧
      vpReadScale? endSt.jvmHeap p1.1 =
        some (.f32 (coerceInFloatRange sc { lo := (0.5 : Float32), hi := (2.0 : Float32) }))) ∧
    Jvm.runJvm viewportHooks 40 MutableCellWindowViewportStateImpl_init_prog
      (initVpState [(0, .heapRef pEmptySelf.1), (1, .i64 off), (3, .f32 sc), (4, .heapRef pEmpty.1)] pEmptySelf.2) =
      none :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem mutableViewport_inits_and_delegates_equiv (off offNew : UInt64) (sc scNew : Float32) :
    let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
    let p1 := allocMutableState p0.2 (.ext (.boxedOffset off))
    let p2 := allocMutableState p1.2 (.heapRef p0.1)
    let p3 := allocMutableFloatState p2.2 sc
    let p4 := p3.2.alloc (.instance vpImplCls
      [("_offset$delegate", .heapRef p1.1), ("_scaleRange$delegate", .heapRef p2.1),
       ("_scale$delegate", .heapRef p3.1)])
    let p5 := p4.2.alloc (.instance surrCls [("offset", .i64 offNew), ("scale", .f32 scNew), ("scaleRange", .heapRef p0.1)])
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_init_2_prog
      (initVpState [(0, .heapRef p4.1), (1, .heapRef p5.1)] p5.2) = some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p4.1 = some (.ext (.boxedOffset offNew)) ∧
      vpReadScale? endSt.jvmHeap p4.1 =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) })) ∧
      vpReadScaleRange? endSt.jvmHeap p4.1 = some (.heapRef p0.1)) ∧
    Jvm.runJvm viewportHooks 25 MutableCellWindowViewportStateImpl_get_offset_prog
      (initVpState [(0, .heapRef p4.1)] p5.2) = some (.i64 off) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_set_offset_prog
      (initVpState [(0, .heapRef p4.1), (1, .i64 offNew)] p5.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p1.1 "MutableState" "value" = some (.ext (.boxedOffset offNew))) ∧
    Jvm.runJvm viewportHooks 25 MutableCellWindowViewportStateImpl_get_scaleRange_prog
      (initVpState [(0, .heapRef p4.1)] p5.2) = some (.heapRef p0.1) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_set_scaleRange_prog
      (initVpState [(0, .heapRef p4.1), (1, .heapRef p0.1)] p5.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p2.1 "MutableState" "value" = some (.heapRef p0.1)) ∧
    Jvm.runJvm viewportHooks 15 MutableCellWindowViewportStateImpl_getScaleRange_prog
      (initVpState [(0, .heapRef p4.1)] p5.2) = some (.heapRef p0.1) ∧
    Jvm.runJvm viewportHooks 25 MutableCellWindowViewportStateImpl_get_scale_prog
      (initVpState [(0, .heapRef p4.1)] p5.2) = some (.f32 sc) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_set_scale_prog
      (initVpState [(0, .heapRef p4.1), (1, .f32 scNew)] p5.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" = some (.f32 scNew)) :=
  ⟨⟨_, rfl, rfl, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩, rfl, ⟨_, rfl, rfl⟩, rfl, rfl, ⟨_, rfl, rfl⟩⟩

private def vpSurrogateHeap (off offNew : UInt64) (sc scNew : Float32) : Jvm.JvmHeap VpExt :=
  { objects := #[
      .instance "FloatRange" [("lo", .f32 0.5), ("hi", .f32 2.0)],
      .instance "MutableState" [("value", .ext (.boxedOffset off))],
      .instance "MutableState" [("value", .heapRef 0)],
      .instance "MutableFloatState" [("value", .f32 sc)],
      .instance vpImplCls
        [("_offset$delegate", .heapRef 1), ("_scaleRange$delegate", .heapRef 2),
         ("_scale$delegate", .heapRef 3)],
      .instance vpCls [("offset", .i64 offNew), ("scale", .f32 scNew)],
      .instance surrCls [("offset", .i64 offNew), ("scale", .f32 scNew), ("scaleRange", .heapRef 0)]] }

private theorem vp_part_getViewport (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ a endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_getCellWindowViewport_prog
      (initVpState [(0, .heapRef 4)] h6) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a vpCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a vpCls "scale" = some (.f32 sc) :=
  ⟨7, _, rfl, rfl, rfl⟩

private theorem vp_part_setViewport (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_setCellWindowViewport_prog
      (initVpState [(0, .heapRef 4), (1, .heapRef 5)] h6) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap 1 "MutableState" "value" = some (.ext (.boxedOffset offNew)) ∧
      ucGetField? endSt.jvmHeap 3 "MutableFloatState" "value" =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) })) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem vp_part_setOffset (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_setOffset_prog
      (initVpState [(0, .heapRef 4), (1, .i64 offNew)] h6) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap 1 "MutableState" "value" = some (.ext (.boxedOffset offNew)) :=
  ⟨_, rfl, rfl⟩

private theorem vp_part_getSurrogate (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ a endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_getSurrogate_prog
      (initVpState [(0, .heapRef 4)] h6) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a surrCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a surrCls "scale" = some (.f32 sc) ∧
      ucGetField? endSt.jvmHeap a surrCls "scaleRange" = some (.heapRef 0) :=
  ⟨7, _, rfl, rfl, rfl, rfl⟩

private theorem vp_part_init3 (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_3_prog
      (initVpState [(0, .heapRef 4)] h6) = some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap 4 = some (.ext (.boxedOffset 0)) ∧
      vpReadScale? endSt.jvmHeap 4 = some (.f32 (1.0 : Float32)) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem vp_part_init4 (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_4_prog
      (initVpState [(0, .heapRef 4), (1, .i64 offNew), (3, .f32 scNew), (4, .heapRef 0)] h6) =
        some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap 4 = some (.ext (.boxedOffset offNew)) ∧
      vpReadScale? endSt.jvmHeap 4 =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) })) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem vp_part_accessSurrogate (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ a endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_access_getSurrogate_prog
      (initVpState [(0, .heapRef 4)] h6) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a surrCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a surrCls "scale" = some (.f32 sc) :=
  ⟨7, _, rfl, rfl, rfl⟩

private theorem vp_part_init5 (off offNew : UInt64) (sc scNew : Float32) :
    let h6 := vpSurrogateHeap off offNew sc scNew
    ∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_5_prog
      (initVpState [(0, .heapRef 4), (1, .heapRef 6)] h6) = some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap 4 = some (.ext (.boxedOffset offNew)) ∧
      vpReadScale? endSt.jvmHeap 4 =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) })) :=
  ⟨_, rfl, rfl, rfl⟩

private theorem vp_part_clinits :
    Jvm.runJvm viewportHooks 15 MutableCellWindowViewportStateImpl_clinit_prog (initVpState []) = some .unit ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 TrackingCellWindowViewportState_clinit_prog (initVpState []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? trackCls "Companion" =
        some (.allocRef "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion")) :=
  ⟨rfl, ⟨_, rfl, rfl⟩⟩

theorem mutableViewport_viewport_and_surrogate_equiv (off offNew : UInt64) (sc scNew : Float32) :
    let p0 := allocFloatRange {} (0.5 : Float32) (2.0 : Float32)
    let p1 := allocMutableState p0.2 (.ext (.boxedOffset off))
    let p2 := allocMutableState p1.2 (.heapRef p0.1)
    let p3 := allocMutableFloatState p2.2 sc
    let p4 := p3.2.alloc (.instance vpImplCls
      [("_offset$delegate", .heapRef p1.1), ("_scaleRange$delegate", .heapRef p2.1),
       ("_scale$delegate", .heapRef p3.1)])
    let p5 := p4.2.alloc (.instance vpCls [("offset", .i64 offNew), ("scale", .f32 scNew)])
    let p6 := p5.2.alloc (.instance surrCls [("offset", .i64 offNew), ("scale", .f32 scNew), ("scaleRange", .heapRef p0.1)])
    (∃ a endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_getCellWindowViewport_prog
      (initVpState [(0, .heapRef p4.1)] p6.2) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a vpCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a vpCls "scale" = some (.f32 sc)) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_setCellWindowViewport_prog
      (initVpState [(0, .heapRef p4.1), (1, .heapRef p5.1)] p6.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p1.1 "MutableState" "value" = some (.ext (.boxedOffset offNew)) ∧
      ucGetField? endSt.jvmHeap p3.1 "MutableFloatState" "value" =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) }))) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_setOffset_prog
      (initVpState [(0, .heapRef p4.1), (1, .i64 offNew)] p6.2) = some (.unit, endSt) ∧
      ucGetField? endSt.jvmHeap p1.1 "MutableState" "value" = some (.ext (.boxedOffset offNew))) ∧
    (∃ a endSt, Jvm.runJvmRes viewportHooks 25 MutableCellWindowViewportStateImpl_getSurrogate_prog
      (initVpState [(0, .heapRef p4.1)] p6.2) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a surrCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a surrCls "scale" = some (.f32 sc) ∧
      ucGetField? endSt.jvmHeap a surrCls "scaleRange" = some (.heapRef p0.1)) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_3_prog
      (initVpState [(0, .heapRef p4.1)] p6.2) = some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p4.1 = some (.ext (.boxedOffset 0)) ∧
      vpReadScale? endSt.jvmHeap p4.1 = some (.f32 (1.0 : Float32))) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_4_prog
      (initVpState [(0, .heapRef p4.1), (1, .i64 offNew), (3, .f32 scNew), (4, .heapRef p0.1)] p6.2) =
        some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p4.1 = some (.ext (.boxedOffset offNew)) ∧
      vpReadScale? endSt.jvmHeap p4.1 =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) }))) ∧
    (∃ a endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_access_getSurrogate_prog
      (initVpState [(0, .heapRef p4.1)] p6.2) = some (.heapRef a, endSt) ∧
      ucGetField? endSt.jvmHeap a surrCls "offset" = some (.i64 off) ∧
      ucGetField? endSt.jvmHeap a surrCls "scale" = some (.f32 sc)) ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 MutableCellWindowViewportStateImpl_init_5_prog
      (initVpState [(0, .heapRef p4.1), (1, .heapRef p6.1)] p6.2) = some (.unit, endSt) ∧
      vpReadOffset? endSt.jvmHeap p4.1 = some (.ext (.boxedOffset offNew)) ∧
      vpReadScale? endSt.jvmHeap p4.1 =
        some (.f32 (coerceInFloatRange scNew { lo := (0.5 : Float32), hi := (2.0 : Float32) }))) ∧
    Jvm.runJvm viewportHooks 15 MutableCellWindowViewportStateImpl_clinit_prog (initVpState []) = some .unit ∧
    (∃ endSt, Jvm.runJvmRes viewportHooks 15 TrackingCellWindowViewportState_clinit_prog (initVpState []) =
      some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? trackCls "Companion" =
        some (.allocRef "com/alexvanyo/composelife/ui/cells/TrackingCellWindowViewportState$Companion")) :=
  ⟨vp_part_getViewport off offNew sc scNew,
   vp_part_setViewport off offNew sc scNew,
   vp_part_setOffset off offNew sc scNew,
   vp_part_getSurrogate off offNew sc scNew,
   vp_part_init3 off offNew sc scNew,
   vp_part_init4 off offNew sc scNew,
   vp_part_accessSurrogate off offNew sc scNew,
   vp_part_init5 off offNew sc scNew,
   vp_part_clinits.1,
   vp_part_clinits.2⟩

end UiCells.KotlinJvmVerification

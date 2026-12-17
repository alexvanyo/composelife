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
import KotlinJvmBytecode
import models.CellStateModel
import theorems.CellStateModelTheorems

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Algorithm.KotlinModel

set_option maxRecDepth 2000

/-- Typed extension distinguishing boxed Compose `IntOffset` from `java.lang.Long` (`.boxedLong`). -/
inductive CellStateExt where
  | boxedIntOffset (v : UInt64)
  deriving DecidableEq, Repr, Inhabited

def beqCellStateExt : CellStateExt → CellStateExt → Bool
  | .boxedIntOffset a, .boxedIntOffset b => a == b

abbrev CsVal := Jvm.JvmVal CellStateExt
private abbrev CsState := Jvm.JvmState CellStateExt Unit

/-- Construct a boxed `androidx/compose/ui/unit/IntOffset` JVM value. -/
abbrev csBoxIntOffset (p : UInt64) : CsVal :=
  .ext (.boxedIntOffset p)

private def initCsState (slots : List (Nat × CsVal)) (jh : Jvm.JvmHeap CellStateExt := {}) : CsState :=
  Jvm.initJvmState slots (.i32 0) () jh

private def csCls : String := "com/alexvanyo/composelife/model/CellState"
private def csImplCls : String := "com/alexvanyo/composelife/model/CellStateImpl"
private def intRectCls : String := "androidx/compose/ui/unit/IntRect"

private def csIsSubtype (sub sup : String) : Bool :=
  sub == sup ||
  (sub == csImplCls && sup == csCls) ||
  (sub == "java/util/Set" && (sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  (sub == "java/util/ArrayList" && (sup == "java/util/List" || sup == "java/util/Collection" || sup == "java/lang/Iterable")) ||
  (sub == "java/util/List" && (sup == "java/lang/Iterable" || sup == "java/util/Collection")) ||
  sup == "java/lang/Object"

private def csHasInstanceType (h : Jvm.JvmHeap CellStateExt) (addr : Nat) (cls : String) : Bool :=
  match h.get? addr with
  | some (.instance objCls _) => objCls == cls || csIsSubtype objCls cls
  | _ => false

def csGetField? (h : Jvm.JvmHeap CellStateExt) (addr : Nat) (cls field : String) : Option CsVal :=
  match h.get? addr with
  | some obj => obj.getField? csIsSubtype cls field
  | none => none

private def csSetHeapAt (h : Jvm.JvmHeap CellStateExt) (addr : Nat) (obj : Jvm.HeapObj CellStateExt) : Jvm.JvmHeap CellStateExt :=
  { h with objects := Array.mk (h.objects.toList.set addr obj) }

private def csSetField (h : Jvm.JvmHeap CellStateExt) (addr : Nat) (cls field : String) (v : CsVal) : Jvm.JvmHeap CellStateExt :=
  match h.get? addr with
  | some obj =>
    match obj.setField csIsSubtype cls field v with
    | some obj' => csSetHeapAt h addr obj'
    | none => h
  | none => h

def allocCsCol (h : Jvm.JvmHeap CellStateExt) (cls : String) (elems : Array CsVal) : Nat × Jvm.JvmHeap CellStateExt :=
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" elems)
  h1.alloc (.instance cls [("arr", .heapRef arrAddr)])

def getCsCol? (h : Jvm.JvmHeap CellStateExt) (colAddr : Nat) : Option (Array CsVal) :=
  match csGetField? h colAddr "java/lang/Object" "arr" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

private def setCsCol (h : Jvm.JvmHeap CellStateExt) (colAddr : Nat) (elems : Array CsVal) : Jvm.JvmHeap CellStateExt :=
  match csGetField? h colAddr "java/lang/Object" "arr" with
  | some (.heapRef arrAddr) => csSetHeapAt h arrAddr (.objArray "java/lang/Object" elems)
  | _ => h

/-- Fail-closed structural equality for `Set`/`Collection` hooks in `CellState`: guarded by
`JvmVal.equalsModeled` so unmodeled heap instances fail closed (`none`). -/
private def csValEq? (jh : Jvm.JvmHeap CellStateExt) (a b : CsVal) : Option Bool :=
  if a.equalsModeled jh (fun e => beqCellStateExt e e) &&
     b.equalsModeled jh (fun e => beqCellStateExt e e) then
    some (Jvm.JvmVal.beqVal beqCellStateExt a b)
  else
    none

private def listContainsValAux? (jh : Jvm.JvmHeap CellStateExt) : List CsVal → CsVal → Option Bool
  | [], _ => some false
  | x :: xs, v =>
    match csValEq? jh x v with
    | some true => some true
    | some false => listContainsValAux? jh xs v
    | none => none

private def listContainsVal? (jh : Jvm.JvmHeap CellStateExt) (xs : List CsVal) (v : CsVal) : Option Bool :=
  if !v.equalsModeled jh (fun e => beqCellStateExt e e) then none
  else listContainsValAux? jh xs v

private def arrayContainsVal? (jh : Jvm.JvmHeap CellStateExt) (arr : Array CsVal) (v : CsVal) : Option Bool :=
  listContainsVal? jh arr.toList v

private def listFilterNeqValAux? (jh : Jvm.JvmHeap CellStateExt) : List CsVal → CsVal → Option (List CsVal)
  | [], _ => some []
  | x :: xs, v =>
    match csValEq? jh x v, listFilterNeqValAux? jh xs v with
    | some true, some rest => some rest
    | some false, some rest => some (x :: rest)
    | _, _ => none

private def listFilterNeqVal? (jh : Jvm.JvmHeap CellStateExt) (xs : List CsVal) (v : CsVal) : Option (List CsVal) :=
  if !v.equalsModeled jh (fun e => beqCellStateExt e e) then none
  else listFilterNeqValAux? jh xs v

private def listUnionValsAux? (jh : Jvm.JvmHeap CellStateExt) (acc : List CsVal) : List CsVal → Option (List CsVal)
  | [] => some acc
  | x :: xs =>
    match listContainsVal? jh acc x with
    | some true => listUnionValsAux? jh acc xs
    | some false => listUnionValsAux? jh (acc ++ [x]) xs
    | none => none

private def arrayUnionVals? (jh : Jvm.JvmHeap CellStateExt) (a b : Array CsVal) : Option (Array CsVal) :=
  (listUnionValsAux? jh a.toList b.toList).map Array.mk

private def listSubValsAux? (jh : Jvm.JvmHeap CellStateExt) (b : List CsVal) : List CsVal → Option (List CsVal)
  | [] => some []
  | x :: xs =>
    match listContainsVal? jh b x, listSubValsAux? jh b xs with
    | some true, some rest => some rest
    | some false, some rest => some (x :: rest)
    | _, _ => none

private def arraySubVals? (jh : Jvm.JvmHeap CellStateExt) (a b : Array CsVal) : Option (Array CsVal) :=
  (listSubValsAux? jh b.toList a.toList).map Array.mk

private def listContainsAllAux? (jh : Jvm.JvmHeap CellStateExt) (a : List CsVal) : List CsVal → Option Bool
  | [] => some true
  | x :: xs =>
    match listContainsVal? jh a x, listContainsAllAux? jh a xs with
    | some true, some r => some r
    | some false, some _ => some false
    | _, _ => none

private def arrayContainsAll? (jh : Jvm.JvmHeap CellStateExt) (a b : Array CsVal) : Option Bool :=
  listContainsAllAux? jh a.toList b.toList

private def arrayDedupVals? (jh : Jvm.JvmHeap CellStateExt) (a : Array CsVal) : Option (Array CsVal) :=
  (listUnionValsAux? jh [] a.toList).map Array.mk

/-- Format a Compose `IntOffset` (`UInt64`) as `"(x, y)"`, matching `IntOffset.toString()`. -/
def formatCellOffset (p : UInt64) : String :=
  "(" ++ Jvm.i32ToDecimalString (cellOffsetX p).toUInt32 ++ ", " ++
    Jvm.i32ToDecimalString (cellOffsetY p).toUInt32 ++ ")"

private def formatCsVal : CsVal → Option String
  | .ext (.boxedIntOffset p) => some (formatCellOffset p)
  | .str s => some s
  | .null => some "null"
  | .i32 n | .boxedInt n => some (Jvm.i32ToDecimalString n)
  | .i64 n | .boxedLong n => some (Jvm.i64ToDecimalString n)
  | _ => none

private def joinCsStrings (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinCsStrings sep xs

private def formatCsVals : List CsVal → Option (List String)
  | [] => some []
  | x :: xs =>
    match formatCsVal x, formatCsVals xs with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- Format a JVM `Set<IntOffset>` collection on the heap as `"[elem1, elem2, ...]"`. -/
def formatCsSet (elems : Array CsVal) : Option String :=
  (formatCsVals elems.toList).map fun ss => "[" ++ joinCsStrings ", " ss ++ "]"

/-- Kernel-reducible `checkcast` for non-heapRef values (avoids `Jvm.defaultIsSubtypeOf` / `String.startsWith`). -/
private def csCheckCastNonHeap (cls : String) (v : CsVal) : Option CsVal :=
  match v with
  | .null => some .null
  | .ext (.boxedIntOffset _) =>
    if cls == "androidx/compose/ui/unit/IntOffset" || cls == "java/lang/Object" then some v else none
  | .boxedLong _ =>
    if cls == "java/lang/Long" || cls == "java/lang/Number" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | .pair _ _ =>
    if cls == "kotlin/Pair" || cls == "java/lang/Object" ||
       cls == "java/io/Serializable" then some v else none
  | .boxedInt _ =>
    if cls == "java/lang/Integer" || cls == "java/lang/Number" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | .boxedBool _ =>
    if cls == "java/lang/Boolean" || cls == "java/lang/Object" ||
       cls == "java/io/Serializable" || cls == "java/lang/Comparable" then some v else none
  | .str _ =>
    if cls == "java/lang/String" || cls == "java/lang/CharSequence" ||
       cls == "java/lang/Object" || cls == "java/io/Serializable" ||
       cls == "java/lang/Comparable" then some v else none
  | _ => if cls == "java/lang/Object" && v.isRef then some v else none

/-- Core hooks for `CellState`, `CellStateKt`, and `CellStateImpl`, parameterized by an optional
`CellState.offsetBy--gyyYBs` dispatcher so `mkCellStateHooks` can execute lifted `CellState_offsetBy_prog`. -/
def mkCellStateCoreHooks
    (hashCodeFn : CsVal → UInt32 := fun _ => 0)
    (windowPointsFn : CsVal → Array UInt64 := fun _ => #[])
    (offsetByDispatch :
      Option (CsState → UInt64 → Nat → List CsVal → Sum (Option CsState) (Option CsVal)) := none) :
    Jvm.JvmHooks CellStateExt Unit where
  beqExt := beqCellStateExt
  isSubtypeOf := csIsSubtype
  formatConcatArgExt jh _hp v :=
    match v with
    | .heapRef addr =>
      match getCsCol? jh addr with
      | some elems => formatCsSet elems
      | none => none
    | _ => none
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => true
    | "kotlin/Pair", .pair _ _ => true
    | "java/lang/String", .str _ => true
    | "java/lang/Object", .ext (.boxedIntOffset _)
    | "java/lang/Object", .boxedLong _
    | "java/lang/Object", .pair _ _
    | "java/lang/Object", .str _
    | "java/lang/Object", .boxedInt _
    | "java/lang/Object", .boxedBool _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast := csCheckCastNonHeap
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/unit/IntRect", "Companion" =>
      some (.allocRef "androidx/compose/ui/unit/IntRect$Companion")
    | _, _ => none
  stepNewClass st cls :=
    match cls with
    | "java/util/ArrayList" =>
      let (addr, h') := allocCsCol st.jvmHeap "java/util/ArrayList" #[]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
    | _ =>
      let (addr, h') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellState", "<init>", "()V", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr csCls then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellState$Companion", "<init>",
        "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", .null :: .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "com/alexvanyo/composelife/model/CellState$Companion" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "com/alexvanyo/composelife/model/CellStateImpl", "<init>", "(Ljava/util/Set;)V",
        .heapRef sAddr :: .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr csImplCls && csHasInstanceType st.jvmHeap sAddr "java/util/Set" then
        let h' := csSetField st.jvmHeap addr csImplCls "aliveCells" (.heapRef sAddr)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "java/util/ArrayList", "<init>", "(I)V", cap :: .heapRef addr :: rest =>
      match cap.asI32? with
      | some c =>
        if !c.toBitVec.slt 0#32 && csHasInstanceType st.jvmHeap addr "java/util/ArrayList" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | none => .inr none
    | "java/util/ArrayList", "<init>", "()V", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/ArrayList" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "androidx/compose/ui/unit/IntRect", "<init>", "(IIII)V",
        b :: r :: t :: l :: .heapRef addr :: rest =>
      match l.asI32?, t.asI32?, r.asI32?, b.asI32? with
      | some vl, some vt, some vr, some vb =>
        if csHasInstanceType st.jvmHeap addr intRectCls then
          let h4 := csSetHeapAt st.jvmHeap addr (.instance intRectCls
            [("bottom", .i32 vb), ("right", .i32 vr), ("top", .i32 vt), ("left", .i32 vl)])
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h4 })
        else .inr none
      | _, _, _, _ => .inr none
    | "java/util/NoSuchElementException", "<init>", "()V", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/NoSuchElementException" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/model/CellState", "getAliveCells", "()Ljava/util/Set;",
        .heapRef addr :: rest
    | "com/alexvanyo/composelife/model/CellStateImpl", "getAliveCells", "()Ljava/util/Set;",
        .heapRef addr :: rest =>
      match csGetField? st.jvmHeap addr csCls "aliveCells" with
      | some s => .inl (some { st with pc := st.pc + 1, stack := s :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/CellState", "offsetBy--gyyYBs",
        "(J)Lcom/alexvanyo/composelife/model/CellState;", delta :: .heapRef addr :: rest =>
      match offsetByDispatch, delta.asI64? with
      | some dispatch, some vd => dispatch st vd addr rest
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/unit/IntRect$Companion", "getZero", "()Landroidx/compose/ui/unit/IntRect;",
        .allocRef "androidx/compose/ui/unit/IntRect$Companion" :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance intRectCls
        [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/lang/Object", "hashCode", "()I", v :: rest =>
      if v.isRef && !v.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (hashCodeFn v) :: rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/util/Set", "isEmpty", "()Z", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/Set" then
        match getCsCol? st.jvmHeap addr with
        | some elems =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems.isEmpty then 1 else 0) :: rest })
        | none => .inr none
      else .inr none
    | "java/util/Set", "size", "()I", .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/Set" then
        match getCsCol? st.jvmHeap addr with
        | some elems =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
        | none => .inr none
      else .inr none
    | "java/util/Set", "contains", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/Set" then
        match getCsCol? st.jvmHeap addr with
        | some elems =>
          match arrayContainsVal? st.jvmHeap elems elem with
          | some found =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if found then 1 else 0) :: rest })
          | none => .inr none
        | none => .inr none
      else .inr none
    | "java/util/Set", "containsAll", "(Ljava/util/Collection;)Z",
        .heapRef otherAddr :: .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr "java/util/Set" &&
         csHasInstanceType st.jvmHeap otherAddr "java/util/Collection" then
        match getCsCol? st.jvmHeap addr, getCsCol? st.jvmHeap otherAddr with
        | some a, some b =>
          match arrayContainsAll? st.jvmHeap a b with
          | some ok =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if ok then 1 else 0) :: rest })
          | none => .inr none
        | _, _ => .inr none
      else .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr with
      | some elems =>
        if csHasInstanceType st.jvmHeap addr "java/util/Set" then
          match arrayContainsVal? st.jvmHeap elems elem with
          | some true =>
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
          | some false =>
            let h' := setCsCol st.jvmHeap addr (Array.mk (elems.toList ++ [elem]))
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
          | none => .inr none
        else if csHasInstanceType st.jvmHeap addr "java/util/List" then
          let h' := setCsCol st.jvmHeap addr (Array.mk (elems.toList ++ [elem]))
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
        else .inr none
      | none => .inr none
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .heapRef colAddr :: rest =>
      if (getCsCol? st.jvmHeap colAddr).isSome then
        let (itAddr, h') := st.jvmHeap.alloc (.instance "Iterator" [("col", .heapRef colAddr), ("idx", .i32 0)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef itAddr :: rest, jvmHeap := h' })
      else .inr none
    | "java/util/Iterator", "hasNext", "()Z", .heapRef itAddr :: rest =>
      match csGetField? st.jvmHeap itAddr "Iterator" "col", csGetField? st.jvmHeap itAddr "Iterator" "idx" with
      | some (.heapRef colAddr), some (.i32 idx) =>
        match getCsCol? st.jvmHeap colAddr with
        | some elems =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if idx.toNat < elems.size then 1 else 0) :: rest })
        | none => .inr none
      | _, _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef itAddr :: rest =>
      match csGetField? st.jvmHeap itAddr "Iterator" "col", csGetField? st.jvmHeap itAddr "Iterator" "idx" with
      | some (.heapRef colAddr), some (.i32 idx) =>
        match getCsCol? st.jvmHeap colAddr with
        | some elems =>
          match elems[idx.toNat]? with
          | some elem =>
            let h' := csSetHeapAt st.jvmHeap itAddr (.instance "Iterator" [("col", .heapRef colAddr), ("idx", .i32 (idx + 1))])
            .inl (some { st with pc := st.pc + 1, stack := elem :: rest, jvmHeap := h' })
          | none => .inr none
        | none => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", v :: _ =>
      if v.asI64?.isSome then .inl (some { st with pc := st.pc + 1 }) else .inr none
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (cellOffsetX p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (cellOffsetY p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := csBoxIntOffset p :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "plus-qkQi6aY", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb => .inl (some { st with pc := st.pc + 1, stack := .i64 (addCellOffset pa pb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffset", "minus-qkQi6aY", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some pa, some pb => .inl (some { st with pc := st.pc + 1, stack := .i64 (subCellOffset pa pb) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/geometry/OffsetExtensionsKt", "toIntOffset", "(Lkotlin/Pair;)J",
        .pair (.boxedInt x) (.boxedInt y) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (packCellOffset x.toInt32 y.toInt32) :: rest })
    | "com/alexvanyo/composelife/model/CellWindow", "constructor-impl",
        "(Landroidx/compose/ui/unit/IntRect;)Landroidx/compose/ui/unit/IntRect;", .heapRef addr :: _ =>
      if csHasInstanceType st.jvmHeap addr intRectCls then
        .inl (some { st with pc := st.pc + 1 })
      else .inr none
    | "com/alexvanyo/composelife/model/CellWindow", "containedPoints-impl",
        "(Landroidx/compose/ui/unit/IntRect;)Ljava/util/List;", .heapRef winAddr :: rest =>
      if csHasInstanceType st.jvmHeap winAddr intRectCls then
        let (addr, h') := allocCsCol st.jvmHeap "java/util/List"
          (Array.mk ((windowPointsFn (.heapRef winAddr)).toList.map csBoxIntOffset))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      else .inr none
    | "kotlin/collections/SetsKt", "emptySet", "()Ljava/util/Set;", rest =>
      let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" #[]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "kotlin/collections/SetsKt", "plus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        elem :: .heapRef setAddr :: rest =>
      match getCsCol? st.jvmHeap setAddr with
      | some elems =>
        match arrayContainsVal? st.jvmHeap elems elem with
        | some found =>
          let next := if found then elems else Array.mk (elems.toList ++ [elem])
          let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" next
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "kotlin/collections/SetsKt", "minus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        elem :: .heapRef setAddr :: rest =>
      match getCsCol? st.jvmHeap setAddr with
      | some elems =>
        match listFilterNeqVal? st.jvmHeap elems.toList elem with
        | some filtered =>
          let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" (Array.mk filtered)
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "union", "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef bAddr :: .heapRef aAddr :: rest =>
      match getCsCol? st.jvmHeap aAddr, getCsCol? st.jvmHeap bAddr with
      | some a, some b =>
        match arrayUnionVals? st.jvmHeap a b with
        | some u =>
          let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" u
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "subtract", "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef bAddr :: .heapRef aAddr :: rest =>
      match getCsCol? st.jvmHeap aAddr, getCsCol? st.jvmHeap bAddr with
      | some a, some b =>
        match arraySubVals? st.jvmHeap a b with
        | some s =>
          let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" s
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I",
        defVal :: .heapRef colAddr :: rest =>
      match defVal.asI32?, getCsCol? st.jvmHeap colAddr with
      | some _, some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "toSet", "(Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef colAddr :: rest =>
      match getCsCol? st.jvmHeap colAddr with
      | some elems =>
        match arrayDedupVals? st.jvmHeap elems with
        | some dedup =>
          let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" dedup
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/model/CellStateKt", "CellState",
        "(Ljava/util/Set;)Lcom/alexvanyo/composelife/model/CellState;", .heapRef setAddr :: rest =>
      if csHasInstanceType st.jvmHeap setAddr "java/util/Set" then
        let (addr, h') := st.jvmHeap.alloc (.instance csImplCls [("aliveCells", .heapRef setAddr)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      else .inr none
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .heapRef bAddr :: .heapRef aAddr :: rest =>
      match csGetField? st.jvmHeap aAddr csCls "aliveCells", csGetField? st.jvmHeap bAddr csCls "aliveCells" with
      | some (.heapRef sA), some (.heapRef sB) =>
        match getCsCol? st.jvmHeap sA, getCsCol? st.jvmHeap sB with
        | some elemsA, some elemsB =>
          match arrayContainsAll? st.jvmHeap elemsA elemsB with
          | some ok =>
            let eq := elemsA.size == elemsB.size && ok
            .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
          | none => .inr none
        | _, _ => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none

/-- Base hooks without `CellState.offsetBy` virtual dispatch (used to execute lifted `CellState_offsetBy_prog`). -/
def mkCellStateBaseHooks
    (hashCodeFn : CsVal → UInt32 := fun _ => 0)
    (windowPointsFn : CsVal → Array UInt64 := fun _ => #[]) :
    Jvm.JvmHooks CellStateExt Unit :=
  mkCellStateCoreHooks hashCodeFn windowPointsFn none

/-- Dispatch `CellState.offsetBy--gyyYBs` to lifted `CellState_offsetBy_prog` under `mkCellStateBaseHooks`. -/
private def csOffsetByDispatch
    (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (st : CsState) (vd : UInt64) (addr : Nat) (rest : List CsVal) :
    Sum (Option CsState) (Option CsVal) :=
  match csGetField? st.jvmHeap addr csCls "aliveCells" with
  | some (.heapRef setAddr) =>
    match getCsCol? st.jvmHeap setAddr with
    | some elems =>
      match Jvm.runJvmRes (mkCellStateBaseHooks hashCodeFn windowPointsFn)
          (25 * elems.size + 40) CellState_offsetBy_prog
          (initCsState [(0, .heapRef addr), (1, .i64 vd)] st.jvmHeap) with
      | some (res, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := res :: rest, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | none => .inr none
  | _ => .inr none

/-- Full hooks for `CellState`, `CellStateKt`, and `CellStateImpl`, dispatching
`CellState.offsetBy--gyyYBs` directly to lifted `CellState_offsetBy_prog`. -/
def mkCellStateHooks
    (hashCodeFn : CsVal → UInt32 := fun _ => 0)
    (windowPointsFn : CsVal → Array UInt64 := fun _ => #[]) :
    Jvm.JvmHooks CellStateExt Unit :=
  mkCellStateCoreHooks hashCodeFn windowPointsFn (some (csOffsetByDispatch hashCodeFn windowPointsFn))

abbrev cellStateHooks : Jvm.JvmHooks CellStateExt Unit := mkCellStateHooks

private instance (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (offDisp : Option (CsState → UInt64 → Nat → List CsVal → Sum (Option CsState) (Option CsVal))) :
    Jvm.HasDefaultIsZero (mkCellStateCoreHooks hashCodeFn windowPointsFn offDisp) where
  isZero?_eq := rfl

private instance : Jvm.HasDefaultIsZero cellStateHooks where
  isZero?_eq := rfl

private instance (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64) :
    Jvm.HasDefaultIsZero (mkCellStateHooks hashCodeFn windowPointsFn) where
  isZero?_eq := rfl

private instance (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64) :
    Jvm.HasDefaultIsZero (mkCellStateBaseHooks hashCodeFn windowPointsFn) where
  isZero?_eq := rfl

/-! ### Helper lemmas for collections, IntOffset arithmetic, and JVM stepping -/

private theorem csHooks_iteZ (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (v : CsVal) (t e : Option CsVal) :
    (mkCellStateHooks hashCodeFn windowPointsFn).iteZero? v t e =
      match (mkCellStateHooks hashCodeFn windowPointsFn).isZero? v with
      | some true => t | some false => e | none => none := by
  dsimp only [mkCellStateHooks, mkCellStateCoreHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem csHooks_iteNZ (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (v : CsVal) (t e : Option CsVal) :
    (mkCellStateHooks hashCodeFn windowPointsFn).iteNonZero? v t e =
      match (mkCellStateHooks hashCodeFn windowPointsFn).isZero? v with
      | some true => e | some false => t | none => none := by
  dsimp only [mkCellStateHooks, mkCellStateCoreHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem csValEq?_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (a b : UInt64) :
    csValEq? jh (csBoxIntOffset a) (csBoxIntOffset b) = some (a == b) := by
  simp [csValEq?, Jvm.JvmVal.equalsModeled, Jvm.JvmVal.beqVal, beqCellStateExt]

private theorem listContainsVal?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (xs : List UInt64) (p : UInt64) :
    listContainsVal? jh (xs.map csBoxIntOffset) (csBoxIntOffset p) = some (xs.contains p) := by
  have hmod : (csBoxIntOffset p).equalsModeled jh (fun e => beqCellStateExt e e) = true := by
    simp [Jvm.JvmVal.equalsModeled, beqCellStateExt]
  simp only [listContainsVal?, hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listContainsValAux?, csValEq?_boxIntOffset, List.contains_cons]
    have hcomm : (x == p) = (p == x) := by
      by_cases h : x = p
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    rw [hcomm]
    cases (p == x)
    · simpa using ih
    · rfl

private theorem arrayContainsVal?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (xs : List UInt64) (p : UInt64) :
    arrayContainsVal? jh (Array.mk (xs.map csBoxIntOffset)) (csBoxIntOffset p) = some (xs.contains p) :=
  listContainsVal?_map_boxIntOffset jh xs p

private theorem listFilterNeqVal?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (xs : List UInt64) (p : UInt64) :
    listFilterNeqVal? jh (xs.map csBoxIntOffset) (csBoxIntOffset p) =
      some ((xs.filter (· != p)).map csBoxIntOffset) := by
  have hmod : (csBoxIntOffset p).equalsModeled jh (fun e => beqCellStateExt e e) = true := by
    simp [Jvm.JvmVal.equalsModeled, beqCellStateExt]
  simp only [listFilterNeqVal?, hmod, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listFilterNeqValAux?, csValEq?_boxIntOffset, ih, List.filter_cons, bne]
    cases (x == p) <;> simp

private theorem listUnionValsAux?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (acc b : List UInt64) :
    listUnionValsAux? jh (acc.map csBoxIntOffset) (b.map csBoxIntOffset) =
      some ((b.foldl (fun acc' x => if acc'.contains x then acc' else acc' ++ [x]) acc).map csBoxIntOffset) := by
  induction b generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listUnionValsAux?, listContainsVal?_map_boxIntOffset, List.foldl_cons]
    cases hc : acc.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have happ : acc.map csBoxIntOffset ++ [csBoxIntOffset x] = (acc ++ [x]).map csBoxIntOffset := by simp
      rw [happ]; exact ih (acc ++ [x])
    · simp only [↓reduceIte]; exact ih acc

private theorem arrayUnionVals?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (a b : List UInt64) :
    arrayUnionVals? jh (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) =
      some (Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map csBoxIntOffset)) := by
  simp [arrayUnionVals?, listUnionValsAux?_map_boxIntOffset]

private theorem arraySubVals?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (a b : List UInt64) :
    arraySubVals? jh (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) =
      some (Array.mk ((a.filter fun x => !b.contains x).map csBoxIntOffset)) := by
  suffices listSubValsAux? jh (b.map csBoxIntOffset) (a.map csBoxIntOffset) =
      some ((a.filter fun x => !b.contains x).map csBoxIntOffset) by
    simp [arraySubVals?, this]
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSubValsAux?, listContainsVal?_map_boxIntOffset, ih, List.filter_cons]
    cases b.contains x <;> simp

private theorem arrayContainsAll?_map_boxIntOffset (jh : Jvm.JvmHeap CellStateExt) (a b : List UInt64) :
    arrayContainsAll? jh (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) =
      some (b.all (fun x => a.contains x)) := by
  unfold arrayContainsAll?
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listContainsAllAux?, listContainsVal?_map_boxIntOffset, ih, List.all_cons]
    cases a.contains x <;> simp

private theorem int32_ext {a b : Int32} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a; cases b
  congr 1
  exact UInt32.eq_of_toBitVec_eq h

private theorem cs_i2l_shl32 (x : UInt32) :
    (UInt64.ofBitVec (x.toBitVec.signExtend 64) <<< 32) = (x.toUInt64 <<< 32) := by
  cases x with | ofBitVec xb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change ((xb.signExtend 64) <<< (32 : Nat))[i] = ((xb.setWidth 64) <<< (32 : Nat))[i]
  by_cases hlt : i < 32
  · simp [hlt]
  · have hsub : i - 32 < 32 := by omega
    simp [hlt, hsub, BitVec.getElem_signExtend, BitVec.getElem_setWidth]

private theorem packCellOffset_cellOffsetX_Y (p : UInt64) :
    packCellOffset (cellOffsetX p) (cellOffsetY p) = p := by
  cases p with | ofBitVec pb =>
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  change (((pb.ushiftRight 32).setWidth 32 |>.setWidth 64) <<< (32 : Nat) |||
    (pb.setWidth 32).setWidth 64)[i] = pb[i]
  by_cases hlt : i < 32
  · simp [hlt, hi, BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]
  · have hsub : i - 32 < 32 := by omega
    have hadd : 32 + (i - 32) = i := by omega
    simp [hlt, hi, hsub, hadd, BitVec.getElem_or, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getLsbD_eq_getElem]

private theorem cellOffsetX_pack (x y : Int32) : cellOffsetX (packCellOffset x y) = x := by
  apply int32_ext
  ext i hi
  change ((((x.toBitVec.setWidth 64 <<< (32 : Nat)) ||| y.toBitVec.setWidth 64).ushiftRight 32).setWidth 32)[i] =
    x.toBitVec[i]
  have h1 : ¬(32 + i < 32) := by omega
  have h2 : 32 + i - 32 = i := by omega
  have h3 : 32 + i < 64 := by omega
  simp [BitVec.getElem_setWidth, BitVec.getElem_or,
    BitVec.getElem_shiftLeft, h1, h2, h3, hi]

private theorem cellOffsetY_pack (x y : Int32) : cellOffsetY (packCellOffset x y) = y := by
  apply int32_ext
  ext i hi
  change (((x.toBitVec.setWidth 64 <<< (32 : Nat)) ||| y.toBitVec.setWidth 64).setWidth 32)[i] =
    y.toBitVec[i]
  simp

private theorem addCellOffset_subCellOffset_cancel (p q : UInt64) :
    addCellOffset p (subCellOffset q p) = q := by
  unfold addCellOffset subCellOffset
  rw [cellOffsetX_pack, cellOffsetY_pack]
  have hx : cellOffsetX p + (cellOffsetX q - cellOffsetX p) = cellOffsetX q := by
    apply int32_ext
    simp only [Int32.toBitVec_add, Int32.toBitVec_sub]
    bv_omega
  have hy : cellOffsetY p + (cellOffsetY q - cellOffsetY p) = cellOffsetY q := by
    apply int32_ext
    simp only [Int32.toBitVec_add, Int32.toBitVec_sub]
    bv_omega
  rw [hx, hy, packCellOffset_cellOffsetX_Y]

private theorem addCellOffset_inj_left {a b d : UInt64} (h : addCellOffset a d = addCellOffset b d) :
    a = b := by
  have hx := congrArg cellOffsetX h
  have hy := congrArg cellOffsetY h
  unfold addCellOffset at hx hy
  rw [cellOffsetX_pack, cellOffsetX_pack] at hx
  rw [cellOffsetY_pack, cellOffsetY_pack] at hy
  have hxeq : cellOffsetX a = cellOffsetX b := by
    have h' := congrArg (· - cellOffsetX d) hx
    apply int32_ext
    have hbv := congrArg Int32.toBitVec h'
    simp only [Int32.toBitVec_add, Int32.toBitVec_sub] at hbv
    bv_omega
  have hyeq : cellOffsetY a = cellOffsetY b := by
    have h' := congrArg (· - cellOffsetY d) hy
    apply int32_ext
    have hbv := congrArg Int32.toBitVec h'
    simp only [Int32.toBitVec_add, Int32.toBitVec_sub] at hbv
    bv_omega
  rw [← packCellOffset_cellOffsetX_Y a, ← packCellOffset_cellOffsetX_Y b, hxeq, hyeq]

private theorem int32_sle_iff (a b : Int32) :
    a.toUInt32.toBitVec.sle b.toUInt32.toBitVec = true ↔ a ≤ b := by
  cases a; cases b
  exact Int32.le_iff_toBitVec_sle.symm

private theorem int32_sle_false_iff_lt (a b : Int32) :
    a.toUInt32.toBitVec.sle b.toUInt32.toBitVec = false ↔ b < a := by
  rw [show a.toUInt32.toBitVec = a.toBitVec from rfl,
      show b.toUInt32.toBitVec = b.toBitVec from rfl,
      Int32.lt_iff_toBitVec_slt, BitVec.sle_eq_decide, BitVec.slt_eq_decide]
  simp only [decide_eq_false_iff_not, decide_eq_true_eq]
  omega

private theorem step_if_icmple_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (h : a.toBitVec.sle b.toBitVec = true) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmple_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (h : a.toBitVec.sle b.toBitVec = false) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmpge_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmpge_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_aload_cs (hooks : Jvm.JvmHooks CellStateExt Unit) {f pc idx : Nat}
    {prog rest : List Jvm.JvmInstr} {stk : List CsVal} {locs : Nat → CsVal}
    {jh : Jvm.JvmHeap CellStateExt} {v : CsVal} (hv : locs idx = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.aload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

private theorem step_iload_cs (hooks : Jvm.JvmHooks CellStateExt Unit) {f pc idx : Nat}
    {prog rest : List Jvm.JvmInstr} {stk : List CsVal} {locs : Nat → CsVal}
    {jh : Jvm.JvmHeap CellStateExt} {v : UInt32} (hv : locs idx = .i32 v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

/-! ### CellState / CellStateImpl constructors, accessors, and static init -/

theorem cellState_init_equiv :
    let (selfAddr, h) := ({} : Jvm.JvmHeap CellStateExt).alloc (.instance csCls [])
    Jvm.runJvm cellStateHooks 10 CellState_init_prog (initCsState [(0, .heapRef selfAddr)] h) =
      some .unit := rfl

theorem cellState_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellStateHooks 15 CellState_clinit_prog (initCsState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? csCls "Companion" = some (.heapRef 0) :=
  ⟨_, rfl, rfl⟩

theorem cellStateImpl_init_equiv (setRef : CsVal) (hnn : setRef.isNull = false) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap CellStateExt).alloc (.instance csImplCls [])
    ∃ endSt,
      Jvm.runJvmRes cellStateHooks 15 CellStateImpl_init_prog
        (initCsState [(0, .heapRef selfAddr), (1, setRef)] h) = some (.unit, endSt) ∧
      csGetField? endSt.jvmHeap selfAddr csImplCls "aliveCells" = some setRef := by
  dsimp only
  let h0 : Jvm.JvmHeap CellStateExt := ⟨#[.instance csImplCls []], []⟩
  let h1 : Jvm.JvmHeap CellStateExt := ⟨#[.instance csImplCls [("aliveCells", setRef)]], []⟩
  let locs := (initCsState [(0, .heapRef 0), (1, setRef)] h0).locals
  have hfast :
      Jvm.runJvmResFast cellStateHooks 15 CellStateImpl_init_prog 0 CellStateImpl_init_prog
        (initCsState [(0, .heapRef 0), (1, setRef)] h0) =
      some (.unit, ⟨8, [], locs, h1, ()⟩) := by
    rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 2 15]
    change Jvm.runJvmResFast cellStateHooks 13 CellStateImpl_init_prog 2
      (CellStateImpl_init_prog.drop 2) ⟨2, [.str "aliveCells", setRef], locs, h0, ()⟩ = _
    conv => lhs; arg 5; whnf
    rw [show (13 : Nat) = 12 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokestatic_step cellStateHooks (stk' := []) (jh' := h0) (hp' := ())
      (by simp [Jvm.stepInvokeStaticGeneric, hnn])]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 15 _ _ _ rfl hfast, rfl⟩

theorem cellStateImpl_getAliveCells_equiv (setRef : CsVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap CellStateExt).alloc (.instance csImplCls [("aliveCells", setRef)])
    Jvm.runJvm cellStateHooks 10 CellStateImpl_getAliveCells_prog
      (initCsState [(0, .heapRef selfAddr)] h) = some setRef := rfl

theorem cellStateImpl_toString_empty_equiv :
    let (setAddr, h0) := allocCsCol {} "java/util/Set" #[]
    let (selfAddr, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef setAddr)])
    Jvm.runJvm cellStateHooks 20 CellStateImpl_toString_prog
      (initCsState [(0, .heapRef selfAddr)] h1) = some (.str "CellStateImpl([])") := rfl

set_option maxHeartbeats 600000 in
theorem cellStateImpl_toString_equiv (p : UInt64) :
    let (setAddr, h0) := allocCsCol {} "java/util/Set" #[csBoxIntOffset p]
    let (selfAddr, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef setAddr)])
    Jvm.runJvm cellStateHooks 20 CellStateImpl_toString_prog
      (initCsState [(0, .heapRef selfAddr)] h1) =
      some (.str ("CellStateImpl([" ++ formatCellOffset p ++ "])")) := by
  dsimp only [allocCsCol, Jvm.JvmHeap.alloc]
  let h1 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" #[csBoxIntOffset p],
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  let st0 := initCsState [(0, .heapRef 2)] h1
  have h0to3 : Jvm.runJvmRes cellStateHooks 20 CellStateImpl_toString_prog st0 =
      Jvm.runJvmRes cellStateHooks 17 CellStateImpl_toString_prog
        { st0 with pc := 3, stack := [.heapRef 1] } := rfl
  have hStep3 : Jvm.stepInstr cellStateHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
      { st0 with pc := 3, stack := [.heapRef 1] } =
      .inl (some { st0 with
        pc := 4, stack := [.heapRef 4],
        jvmHeap := (allocCsCol h1 "java/util/Set" #[csBoxIntOffset p]).2 }) := by
    have hmodeled : [csBoxIntOffset p].all
        (·.equalsModeled h1 (fun e => cellStateHooks.beqExt e e)) = true := by
      simp [Jvm.JvmVal.equalsModeled, cellStateHooks, mkCellStateHooks, mkCellStateCoreHooks, beqCellStateExt]
    change (match Jvm.extractListArray? h1 1 with
      | some elems =>
        if !elems.toList.all (·.equalsModeled h1 (fun e => cellStateHooks.beqExt e e)) then
          cellStateHooks.stepInvokeStatic { st0 with pc := 3, stack := [.heapRef 1] }
            "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;"
        else
          let dedup := (Jvm.dedupJvmVals (Jvm.JvmVal.beqVal cellStateHooks.beqExt) elems.toList).toArray
          let (arrAddr, h1') := h1.alloc (.objArray "java/lang/Object" dedup)
          let (setAddr, h2') := h1'.alloc (.instance "java/util/Set" [("arr", .heapRef arrAddr)])
          Sum.inl (some { st0 with pc := 4, stack := [.heapRef setAddr], jvmHeap := h2' })
      | none => cellStateHooks.stepInvokeStatic { st0 with pc := 3, stack := [.heapRef 1] }
          "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;") = _
    have hExt : Jvm.extractListArray? h1 1 = some #[csBoxIntOffset p] := rfl
    rw [hExt]; dsimp only
    rw [hmodeled]; simp [Jvm.dedupJvmVals, allocCsCol, Jvm.JvmHeap.alloc, h1]
  have hres : Jvm.runJvmRes cellStateHooks 20 CellStateImpl_toString_prog st0 =
      some (.str ("CellStateImpl(" ++ ("[" ++ formatCellOffset p ++ "]") ++ ")"),
        { st0 with
          pc := 5,
          stack := [.str ("CellStateImpl(" ++ ("[" ++ formatCellOffset p ++ "]") ++ ")")],
          jvmHeap := (allocCsCol h1 "java/util/Set" #[csBoxIntOffset p]).2 }) := by
    rw [h0to3, Jvm.runJvmRes_nonbranch cellStateHooks 16 _ _ _ rfl rfl, hStep3]
    rfl
  change Jvm.runJvm cellStateHooks 20 CellStateImpl_toString_prog st0 = _
  rw [Jvm.runJvm_eq_runJvmRes cellStateHooks (csHooks_iteZ _ _) (csHooks_iteNZ _ _) 20, hres]
  dsimp only [Option.map]
  have hstr : "CellStateImpl(" ++ ("[" ++ formatCellOffset p ++ "]") ++ ")" =
      "CellStateImpl([" ++ formatCellOffset p ++ "])" := by
    simp only [String.append_assoc]
    rw [← @String.append_assoc "CellStateImpl(" "["]
    rfl
  rw [hstr]

theorem cellStateKt_cellState_equiv (cells : List UInt64) :
    let (setAddr, h) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
    ∃ csAddr endSt,
      Jvm.runJvmRes cellStateHooks 20 CellStateKt_CellState_prog
        (initCsState [(0, .heapRef setAddr)] h) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef setAddr) :=
  ⟨2, _, rfl, rfl⟩

theorem cellStateKt_emptyCellState_equiv :
    ∃ csAddr setAddr endSt,
      Jvm.runJvmRes cellStateHooks 20 CellStateKt_emptyCellState_prog (initCsState []) =
        some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef setAddr) ∧
      getCsCol? endSt.jvmHeap setAddr = some #[] :=
  ⟨2, 1, _, rfl, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem cellStateKt_toCellState_singleton_equiv (x y : Int32) :
    let (setAddr, h) := allocCsCol {} "java/util/Set"
      #[.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)]
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 120 CellStateKt_toCellState_prog
        (initCsState [(0, .heapRef setAddr)] h) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some #[csBoxIntOffset (packCellOffset x y)] := by
  have hx : x.toUInt32.toInt32 = x := by cases x; rfl
  have hy : y.toUInt32.toInt32 = y := by cases y; rfl
  dsimp only [allocCsCol, Jvm.JvmHeap.alloc]
  let q := packCellOffset x.toUInt32.toInt32 y.toUInt32.toInt32
  let h0 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)],
       .instance "java/util/Set" [("arr", .heapRef 0)]], []⟩
  let jh48 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" #[.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)],
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .objArray "java/lang/Object" #[csBoxIntOffset q],
       .instance "java/util/ArrayList" [("arr", .heapRef 2)],
       .instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 1)]], []⟩
  let st0 := initCsState [(0, .heapRef 1)] h0
  have hpre : ∃ locs48, ∀ k,
      Jvm.runJvmResFast cellStateHooks (k + 51) CellStateKt_toCellState_prog 0 CellStateKt_toCellState_prog st0 =
      Jvm.runJvmResFast cellStateHooks k CellStateKt_toCellState_prog 48
        (CellStateKt_toCellState_prog.drop 48) ⟨48, [.heapRef 3], locs48, jh48, ()⟩ :=
    ⟨_, fun _ => rfl⟩
  rcases hpre with ⟨locs48, h0to48⟩
  have hStep48 : Jvm.stepInvokeStaticGeneric cellStateHooks
      ⟨48, [.heapRef 3], locs48, jh48, ()⟩
      "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" =
      .inl (some ⟨49, [.heapRef 6], locs48,
        (allocCsCol jh48 "java/util/Set" #[csBoxIntOffset q]).2, ()⟩) := by
    have hmodeled : [csBoxIntOffset q].all
        (·.equalsModeled jh48 (fun e => cellStateHooks.beqExt e e)) = true := by
      simp [Jvm.JvmVal.equalsModeled, cellStateHooks, mkCellStateHooks, mkCellStateCoreHooks, beqCellStateExt]
    change (match Jvm.extractListArray? jh48 3 with
      | some elems =>
        if !elems.toList.all (·.equalsModeled jh48 (fun e => cellStateHooks.beqExt e e)) then
          cellStateHooks.stepInvokeStatic ⟨48, [.heapRef 3], locs48, jh48, ()⟩
            "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;"
        else
          let dedup := (Jvm.dedupJvmVals (Jvm.JvmVal.beqVal cellStateHooks.beqExt) elems.toList).toArray
          let (arrAddr, h1') := jh48.alloc (.objArray "java/lang/Object" dedup)
          let (setAddr, h2') := h1'.alloc (.instance "java/util/Set" [("arr", .heapRef arrAddr)])
          Sum.inl (some (⟨49, [.heapRef setAddr], locs48, h2', ()⟩ : CsState))
      | none => cellStateHooks.stepInvokeStatic ⟨48, [.heapRef 3], locs48, jh48, ()⟩
          "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;") = _
    have hExt : Jvm.extractListArray? jh48 3 = some #[csBoxIntOffset q] := rfl
    rw [hExt]; dsimp only
    rw [hmodeled]; simp [Jvm.dedupJvmVals, allocCsCol, Jvm.JvmHeap.alloc, jh48]
  let hAfter48 := (allocCsCol jh48 "java/util/Set" #[csBoxIntOffset q]).2
  let hFinal := (hAfter48.alloc (.instance csImplCls [("aliveCells", .heapRef 6)])).2
  have hfast : Jvm.runJvmResFast cellStateHooks 120 CellStateKt_toCellState_prog 0
      CellStateKt_toCellState_prog st0 =
      some (.heapRef 7, ⟨50, [.heapRef 7], locs48, hFinal, ()⟩) := by
    rw [show (120 : Nat) = 69 + 51 from rfl, h0to48 69]
    conv => lhs; arg 5; whnf
    rw [show (69 : Nat) = 68 + 1 from rfl]
    rw [Jvm.runJvmResFast_invokestatic_step cellStateHooks hStep48]
    rfl
  refine ⟨7, 6, ⟨50, [.heapRef 7], locs48, hFinal, ()⟩,
    Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 120 _ _ _ rfl hfast, rfl, ?_⟩
  change getCsCol? hFinal 6 = some #[csBoxIntOffset (packCellOffset x y)]
  rw [show packCellOffset x y = q by simp [q, hx, hy]]
  rfl

/-! ### CellState operations -/

theorem cellState_union_equiv (a b : List UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_union_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet =
        some (Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map csBoxIntOffset)) := by
  dsimp only [allocCsCol, Jvm.JvmHeap.alloc]
  let h3 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (a.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .objArray "java/lang/Object" (Array.mk (b.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 2)],
       .instance csImplCls [("aliveCells", .heapRef 1)],
       .instance csImplCls [("aliveCells", .heapRef 3)]], []⟩
  let st0 := initCsState [(0, .heapRef 4), (1, .heapRef 5)] h3
  have h0to9 : Jvm.runJvmRes cellStateHooks 30 CellState_union_prog st0 =
      Jvm.runJvmRes cellStateHooks 21 CellState_union_prog
        { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } := rfl
  have hStep9 : Jvm.stepInstr cellStateHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "union" "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;")
      { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } =
      .inl (some { st0 with
        pc := 10, stack := [.heapRef 7],
        jvmHeap := (allocCsCol h3 "java/util/Set"
          (Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map csBoxIntOffset))).2 }) := by
    have hraw : Jvm.stepInstr cellStateHooks
        (.invokestatic "kotlin/collections/CollectionsKt" "union" "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;")
        { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } =
        match arrayUnionVals? h3 (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) with
        | some u =>
          let (addr, h') := allocCsCol h3 "java/util/Set" u
          .inl (some { st0 with pc := 10, stack := [.heapRef addr], jvmHeap := h' })
        | none => .inr none := rfl
    rw [hraw, arrayUnionVals?_map_boxIntOffset]
    rfl
  let hAfter9 := (allocCsCol h3 "java/util/Set"
    (Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map csBoxIntOffset))).2
  let hFinal := (hAfter9.alloc (.instance csImplCls [("aliveCells", .heapRef 7)])).2
  refine ⟨8, 7, { st0 with pc := 11, stack := [.heapRef 8], jvmHeap := hFinal }, ?_, rfl, rfl⟩
  change Jvm.runJvmRes cellStateHooks 30 CellState_union_prog st0 = _
  rw [h0to9, Jvm.runJvmRes_nonbranch cellStateHooks 20 _ _ _ rfl rfl, hStep9]
  rfl

theorem cellState_subtract_equiv (a b : List UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_subtract_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet =
        some (Array.mk ((a.filter fun x => !b.contains x).map csBoxIntOffset)) := by
  dsimp only [allocCsCol, Jvm.JvmHeap.alloc]
  let h3 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (a.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .objArray "java/lang/Object" (Array.mk (b.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 2)],
       .instance csImplCls [("aliveCells", .heapRef 1)],
       .instance csImplCls [("aliveCells", .heapRef 3)]], []⟩
  let st0 := initCsState [(0, .heapRef 4), (1, .heapRef 5)] h3
  have h0to9 : Jvm.runJvmRes cellStateHooks 30 CellState_subtract_prog st0 =
      Jvm.runJvmRes cellStateHooks 21 CellState_subtract_prog
        { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } := rfl
  have hStep9 : Jvm.stepInstr cellStateHooks
      (.invokestatic "kotlin/collections/CollectionsKt" "subtract" "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;")
      { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } =
      .inl (some { st0 with
        pc := 10, stack := [.heapRef 7],
        jvmHeap := (allocCsCol h3 "java/util/Set"
          (Array.mk ((a.filter fun x => !b.contains x).map csBoxIntOffset))).2 }) := by
    have hraw : Jvm.stepInstr cellStateHooks
        (.invokestatic "kotlin/collections/CollectionsKt" "subtract" "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;")
        { st0 with pc := 9, stack := [.heapRef 3, .heapRef 1] } =
        match arraySubVals? h3 (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) with
        | some s =>
          let (addr, h') := allocCsCol h3 "java/util/Set" s
          .inl (some { st0 with pc := 10, stack := [.heapRef addr], jvmHeap := h' })
        | none => .inr none := rfl
    rw [hraw, arraySubVals?_map_boxIntOffset]
    rfl
  let hAfter9 := (allocCsCol h3 "java/util/Set"
    (Array.mk ((a.filter fun x => !b.contains x).map csBoxIntOffset))).2
  let hFinal := (hAfter9.alloc (.instance csImplCls [("aliveCells", .heapRef 7)])).2
  refine ⟨8, 7, { st0 with pc := 11, stack := [.heapRef 8], jvmHeap := hFinal }, ?_, rfl, rfl⟩
  change Jvm.runJvmRes cellStateHooks 30 CellState_subtract_prog st0 = _
  rw [h0to9, Jvm.runJvmRes_nonbranch cellStateHooks 20 _ _ _ rfl rfl, hStep9]
  rfl

private theorem cs_u32_slt_zero_of_lt (n : Nat) (hn : n < 2 ^ 31) :
    (UInt32.ofNat n).toBitVec.slt 0#32 = false := by
  rw [BitVec.slt_eq_decide]
  have h0 : (0#32).toInt = 0 := rfl
  have hn' : (UInt32.ofNat n).toBitVec.toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hto : (UInt32.ofNat n).toBitVec.toNat = n := by
      change n % 4294967296 = n; omega
    rw [hto]
    split
    · rfl
    · omega
  rw [h0, hn']; exact decide_eq_false (by omega)

private def arrayDedupBoxed (xs : List UInt64) : Array CsVal :=
  Array.mk ((xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []).map csBoxIntOffset)

private theorem arrayDedupBoxed_of_nodup (xs : List UInt64) (hnd : xs.Nodup) :
    arrayDedupBoxed xs = Array.mk (xs.map csBoxIntOffset) := by
  unfold arrayDedupBoxed
  suffices ∀ (acc ys : List UInt64), ys.Nodup → (∀ x ∈ ys, acc.contains x = false) →
      List.foldl (fun a x => if a.contains x then a else a ++ [x]) acc ys = acc ++ ys by
    simpa using congrArg (fun l => Array.mk (l.map csBoxIntOffset)) (this [] xs hnd (fun _ _ => rfl))
  intro acc ys
  induction ys generalizing acc with
  | nil => intro _ _; simp
  | cons y ys ih =>
    intro hnd' hdisj
    rw [List.nodup_cons] at hnd'
    simp only [List.foldl_cons]
    have hny : acc.contains y = false := hdisj y (by simp)
    rw [hny]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hdisj' : ∀ x ∈ ys, (acc ++ [y]).contains x = false := by
      intro x hx
      have h1 : acc.contains x = false := hdisj x (by simp [hx])
      have hne : x ≠ y := fun h => hnd'.1 (h ▸ hx)
      simp only [List.contains_append, h1, Bool.false_or, List.contains_cons, List.contains_nil,
        Bool.or_false]
      exact beq_eq_false_iff_ne.mpr hne
    rw [ih (acc ++ [y]) hnd'.2 hdisj']
    simp [List.append_assoc]

private theorem cs_fast_step (hooks : Jvm.JvmHooks CellStateExt Unit) {f pc : Nat}
    {prog : List Jvm.JvmInstr} {instr : Jvm.JvmInstr} {rest : List Jvm.JvmInstr}
    {stk stk' : List CsVal} {ls ls' : Nat → CsVal} {jh jh' : Jvm.JvmHeap CellStateExt}
    (hnb : Jvm.isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r'))
    (hstep : Jvm.stepInstr hooks instr ⟨pc, stk, ls, jh, ()⟩ = Sum.inl (some ⟨pc + 1, stk', ls', jh', ()⟩)) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (instr :: rest) ⟨pc, stk, ls, jh, ()⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk', ls', jh', ()⟩ := by
  rw [Jvm.runJvmResFast_step_nonbranch hooks f prog pc instr rest ⟨pc, stk, ls, jh, ()⟩ hnb hno]
  rw [hstep]
  simp only [↓reduceIte]

theorem cs_arrayList_negCap_traps (cap : UInt32) (hneg : cap.toBitVec.slt 0#32 = true) :
    let (addr, jh) := allocCsCol {} "java/util/ArrayList" #[]
    cellStateHooks.stepInvokeSpecial ⟨0, [.i32 cap, .heapRef addr], fun _ => .i32 0, jh, ()⟩
      "java/util/ArrayList" "<init>" "(I)V" = .inr none := by
  dsimp only [cellStateHooks, mkCellStateHooks, mkCellStateCoreHooks, Jvm.JvmVal.asI32?]
  simp [hneg]

theorem cs_object_hashCode_null_traps :
    cellStateHooks.stepInvokeVirtual ⟨0, [.null], fun _ => .i32 0, {}, ()⟩
      "java/lang/Object" "hashCode" "()I" = .inr none := rfl

private theorem csHeap_get?_push3_lt (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o1 o2 : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal))
    {addr : Nat} (hlt : addr < objs.size) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).get? addr = objs[addr]? := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
  simp [hlt, show addr ≠ objs.size by omega, show addr ≠ objs.size + 1 by omega,
    show addr ≠ objs.size + 1 + 1 by omega]

private theorem csHeap_get?_push3_0 (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o1 o2 : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).get? objs.size = some o0 := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
  simp [show objs.size ≠ objs.size + 1 + 1 by omega]

private theorem csHeap_get?_push3_1 (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o1 o2 : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).get? (objs.size + 1) = some o1 := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
  simp

private theorem csHeap_get?_push3_2 (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o1 o2 : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).get? (objs.size + 2) = some o2 := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
  simp

private theorem csJvmHeap_set_push3_0 (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o0' o1 o2 : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).set objs.size o0' =
      ⟨((objs.push o0').push o1).push o2, statics⟩ := by
  have hlt : objs.size < (((objs.push o0).push o1).push o2).size := by simp; omega
  simp only [Jvm.JvmHeap.set, hlt, ↓reduceDIte]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_set, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [List.set_append]
  simp

private theorem csJvmHeap_set_push3_2 (objs : Array (Jvm.HeapObj CellStateExt))
    (o0 o1 o2 o2' : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (((objs.push o0).push o1).push o2) statics).set (objs.size + 2) o2' =
      ⟨((objs.push o0).push o1).push o2', statics⟩ := by
  have hlt : objs.size + 2 < (((objs.push o0).push o1).push o2).size := by simp
  simp only [Jvm.JvmHeap.set, hlt, ↓reduceDIte]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_set, Array.toList_push, List.append_assoc, List.singleton_append]
  rw [List.set_append]
  simp [show ¬(objs.size + 2 < objs.size) by omega]

private theorem cs_step_iter_hasNext (hooks : Jvm.JvmHooks CellStateExt Unit)
    {pc itAddr arrAddr : Nat} {idx : UInt32} {arrCls : String} {elems : Array CsVal}
    {stk : List CsVal} {ls : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (hIt : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (hArr : jh.get? arrAddr = some (.objArray arrCls elems)) :
    Jvm.stepInvokeInterfaceGeneric hooks ⟨pc, .heapRef itAddr :: stk, ls, jh, ()⟩
      "java/util/Iterator" "hasNext" "()Z" =
    Sum.inl (some ⟨pc + 1, .i32 (if idx.toNat < elems.size then 1 else 0) :: stk, ls, jh, ()⟩) := by
  unfold Jvm.stepInvokeInterfaceGeneric
  simp [hIt, hArr]

private theorem cs_step_iter_next (hooks : Jvm.JvmHooks CellStateExt Unit)
    {pc itAddr arrAddr : Nat} {idx : UInt32} {arrCls : String} {elems : Array CsVal}
    {stk : List CsVal} {ls : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (hIt : jh.get? itAddr = some (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 idx)]))
    (hArr : jh.get? arrAddr = some (.objArray arrCls elems))
    (hlt : idx.toNat < elems.size) :
    Jvm.stepInvokeInterfaceGeneric hooks ⟨pc, .heapRef itAddr :: stk, ls, jh, ()⟩
      "java/util/Iterator" "next" "()Ljava/lang/Object;" =
    Sum.inl (some ⟨pc + 1, elems[idx.toNat]'hlt :: stk, ls,
      jh.set itAddr (.instance "java/util/Iterator" [("arr", .heapRef arrAddr), ("idx", .i32 (idx + 1))]), ()⟩) := by
  unfold Jvm.stepInvokeInterfaceGeneric
  simp [hIt, hArr, hlt]

private theorem cs_step_col_add (hooks : Jvm.JvmHooks CellStateExt Unit)
    {pc listAddr arrAddr : Nat} {v : UInt64} {elems : Array CsVal}
    {stk : List CsVal} {ls : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (hList : jh.get? listAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hArr : jh.get? arrAddr = some (.objArray "java/lang/Object" elems)) :
    Jvm.stepInvokeInterfaceGeneric hooks ⟨pc, csBoxIntOffset v :: .heapRef listAddr :: stk, ls, jh, ()⟩
      "java/util/Collection" "add" "(Ljava/lang/Object;)Z" =
    Sum.inl (some ⟨pc + 1, .i32 1 :: stk, ls,
      jh.set arrAddr (.objArray "java/lang/Object" (elems.push (csBoxIntOffset v))), ()⟩) := by
  have hcompat : Jvm.isArrayElemCompat hooks jh "java/lang/Object" (csBoxIntOffset v) = true := rfl
  unfold Jvm.stepInvokeInterfaceGeneric
  simp [hList, hArr, hcompat]

private theorem cs_step_checkcast (hooks : Jvm.JvmHooks CellStateExt Unit)
    {pc addr : Nat} {cls : String} {obj : Jvm.HeapObj CellStateExt}
    {stk : List CsVal} {ls : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (hget : jh.get? addr = some obj) (hmat : obj.matchesType hooks.isSubtypeOf cls = true) :
    Jvm.stepInstr hooks (.checkcast cls) ⟨pc, .heapRef addr :: stk, ls, jh, ()⟩ =
    Sum.inl (some ⟨pc + 1, .heapRef addr :: stk, ls, jh, ()⟩) := by
  have hc : Jvm.evalCheckCast hooks jh cls (.heapRef addr) = some (.heapRef addr) := by
    unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only
    rw [hget]
    simp only [hmat, ↓reduceIte]
  unfold Jvm.stepInstr
  dsimp only
  rw [hc]

private theorem cs_dedupJvmVals_eq_arrayDedupBoxed (xs : List UInt64) :
    (Jvm.dedupJvmVals (Jvm.JvmVal.beqVal beqCellStateExt) (xs.map csBoxIntOffset)).toArray =
      arrayDedupBoxed xs := by
  have hgen : ∀ (ys acc : List UInt64),
      (ys.map csBoxIntOffset).foldl
        (fun a x => if a.any (fun y => Jvm.JvmVal.beqVal beqCellStateExt x y) then a else a ++ [x])
        (acc.map csBoxIntOffset) =
      (ys.foldl (fun a x => if a.contains x then a else a ++ [x]) acc).map csBoxIntOffset := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons]
      have hany : (acc.map csBoxIntOffset).any
            (fun z => Jvm.JvmVal.beqVal beqCellStateExt (csBoxIntOffset y) z) =
          acc.contains y := by
        induction acc with
        | nil => rfl
        | cons a as iha =>
          simp only [List.map_cons, List.any_cons, List.contains_cons, iha]
          rfl
      rw [hany]
      cases acc.contains y
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have happ : acc.map csBoxIntOffset ++ [csBoxIntOffset y] = (acc ++ [y]).map csBoxIntOffset := by simp
        rw [happ]; exact ih (acc ++ [y])
      · simp only [↓reduceIte]; exact ih acc
  unfold Jvm.dedupJvmVals arrayDedupBoxed
  have h := hgen xs []
  simp only [List.map_nil] at h
  rw [h]

private theorem cs_step_toSet (hooks : Jvm.JvmHooks CellStateExt Unit)
    {pc colAddr arrAddr : Nat} {xs : List UInt64}
    {stk : List CsVal} {ls : Nat → CsVal} {jh : Jvm.JvmHeap CellStateExt}
    (hCol : jh.get? colAddr = some (.instance "java/util/ArrayList" [("arr", .heapRef arrAddr)]))
    (hArr : jh.get? arrAddr = some (.objArray "java/lang/Object" (Array.mk (xs.map csBoxIntOffset))))
    (hbeq : hooks.beqExt = beqCellStateExt := by rfl) :
    Jvm.stepInstr hooks (.invokestatic "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;")
      ⟨pc, .heapRef colAddr :: stk, ls, jh, ()⟩ =
    let (setAddr, h') := allocCsCol jh "java/util/Set" (arrayDedupBoxed xs)
    Sum.inl (some ⟨pc + 1, .heapRef setAddr :: stk, ls, h', ()⟩) := by
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric Jvm.extractListArray?
  simp [hCol, hArr, hbeq, Jvm.JvmVal.equalsModeled, beqCellStateExt, cs_dedupJvmVals_eq_arrayDedupBoxed, allocCsCol]

private def offHeap (objs : Array (Jvm.HeapObj CellStateExt)) (statics : List (String × String × CsVal))
    (sArrAddr : Nat) (out : List UInt64) (k : Nat) : Jvm.JvmHeap CellStateExt :=
  ⟨((objs.push (.objArray "java/lang/Object" (Array.mk (out.map csBoxIntOffset)))).push
     (.instance "java/util/ArrayList" [("arr", .heapRef objs.size)])).push
     (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat k))]),
   statics⟩

private theorem csGetField_obj_arr (cls : String) (arrAddr : Nat) :
    (Jvm.HeapObj.instance cls [("arr", @Jvm.JvmVal.heapRef CellStateExt arrAddr)]).getField? csIsSubtype "java/lang/Object" "arr" =
      some (.heapRef arrAddr) := by
  unfold Jvm.HeapObj.getField? csIsSubtype
  simp

private theorem offHeap_getCsCol_list (objs : Array (Jvm.HeapObj CellStateExt))
    (statics : List (String × String × CsVal)) (sArrAddr : Nat)
    (out : List UInt64) (k : Nat) :
    getCsCol? (offHeap objs statics sArrAddr out k) (objs.size + 1) =
      some (Array.mk (out.map csBoxIntOffset)) := by
  unfold getCsCol? csGetField? offHeap
  rw [csHeap_get?_push3_1]
  dsimp only
  rw [csGetField_obj_arr]
  dsimp only
  rw [csHeap_get?_push3_0]

private theorem offsetBy_loop_run
    (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (offDisp : Option (CsState → UInt64 → Nat → List CsVal → Sum (Option CsState) (Option CsVal)))
    (objs : Array (Jvm.HeapObj CellStateExt)) (statics : List (String × String × CsVal))
    (sArrAddr : Nat) (cells : List UInt64) (d : UInt64)
    (hlen : cells.length < 2 ^ 31)
    (hsaLt : sArrAddr < objs.size)
    (hsaGet : objs[sArrAddr]? = some (.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset)))) :
    let hooks := mkCellStateCoreHooks hashCodeFn windowPointsFn offDisp
    ∀ (k : Nat), k ≤ cells.length → ∀ (out : List UInt64) (locs : Nat → CsVal) (extra : Nat),
      locs 1 = .i64 d →
      locs 6 = .heapRef (objs.size + 1) →
      locs 8 = .heapRef (objs.size + 2) →
      ∃ locs',
        locs' 6 = .heapRef (objs.size + 1) ∧
        Jvm.runJvmResFast hooks (extra + 23 * (cells.length - k) + 3)
          CellState_offsetBy_prog 21 (CellState_offsetBy_prog.drop 21)
          ⟨21, [], locs, offHeap objs statics sArrAddr out k, ()⟩ =
        Jvm.runJvmResFast hooks extra
          CellState_offsetBy_prog 44 (CellState_offsetBy_prog.drop 44)
          ⟨44, [], locs', offHeap objs statics sArrAddr (out ++ (cells.drop k).map (addCellOffset · d)) cells.length, ()⟩ := by
  dsimp only
  let hooks := mkCellStateCoreHooks hashCodeFn windowPointsFn offDisp
  intro k _hk
  induction hrem : cells.length - k generalizing k with
  | zero =>
    intro out locs extra _h1 h6 h8
    have hkeq : k = cells.length := by omega
    subst hkeq
    refine ⟨locs, h6, ?_⟩
    simp only [List.drop_eq_nil_of_le (Nat.le_refl _), List.map_nil, List.append_nil,
      Nat.mul_zero, Nat.add_zero]
    conv => lhs; arg 5; whnf
    rw [show extra + 3 = (extra + 2) + 1 from rfl, step_aload_cs hooks h8]
    rw [show extra + 2 = (extra + 1) + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 0])
      (jh' := offHeap objs statics sArrAddr out cells.length) (hp' := ())
      (by
        unfold offHeap
        rw [cs_step_iter_hasNext hooks (csHeap_get?_push3_2 _ _ _ _ _)
          (by rw [csHeap_get?_push3_lt _ _ _ _ _ hsaLt, hsaGet])]
        have htn : (UInt32.ofNat cells.length).toNat = cells.length :=
          Nat.mod_eq_of_lt (by omega : cells.length < 4294967296)
        simp [htn])]
    rw [Jvm.runJvmResFast_ifeq_branch hooks rfl]
  | succ m ih =>
    intro out locs extra h1 h6 h8
    have hklt : k < cells.length := by omega
    have htn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega : k < 4294967296)
    have hinc : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by simp [UInt32.ofNat_add]
    have hdrop : cells.drop k = cells[k] :: cells.drop (k + 1) := List.drop_eq_getElem_cons hklt
    let p := cells[k]
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      locs 9 (csBoxIntOffset p)) 10 (.i64 p)) 13 (.heapRef (objs.size + 1))) 12 (.i32 0)
    have hstep1 :
        Jvm.runJvmResFast hooks (extra + 23 * (m + 1) + 3)
          CellState_offsetBy_prog 21 (CellState_offsetBy_prog.drop 21)
          ⟨21, [], locs, offHeap objs statics sArrAddr out k, ()⟩ =
        Jvm.runJvmResFast hooks (extra + 23 * m + 3)
          CellState_offsetBy_prog 21 (CellState_offsetBy_prog.drop 21)
          ⟨21, [], locs', offHeap objs statics sArrAddr (out ++ [addCellOffset p d]) (k + 1), ()⟩ := by
      let f := extra + 23 * m + 3
      rw [show extra + 23 * (m + 1) + 3 = f + 23 by omega]
      conv => lhs; arg 5; whnf
      rw [show f + 23 = (f + 22) + 1 from rfl, step_aload_cs hooks h8]
      rw [show f + 22 = (f + 21) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 1])
        (jh' := offHeap objs statics sArrAddr out k) (hp' := ())
        (by
          unfold offHeap
          rw [cs_step_iter_hasNext hooks (csHeap_get?_push3_2 _ _ _ _ _)
            (by rw [csHeap_get?_push3_lt _ _ _ _ _ hsaLt, hsaGet])]
          simp [htn, hklt])]
      rw [show f + 21 = (f + 20) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
      rw [show f + 20 = (f + 19) + 1 from rfl, step_aload_cs hooks h8]
      rw [show f + 19 = (f + 18) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [csBoxIntOffset p])
        (jh' := offHeap objs statics sArrAddr out (k + 1)) (hp' := ())
        (by
          unfold offHeap
          have hltArr : (UInt32.ofNat k).toNat < (Array.mk (cells.map csBoxIntOffset)).size := by
            simp [htn, hklt]
          rw [cs_step_iter_next hooks (csHeap_get?_push3_2 _ _ _ _ _)
            (by rw [csHeap_get?_push3_lt _ _ _ _ _ hsaLt, hsaGet]) hltArr]
          simp only [hinc, csJvmHeap_set_push3_2]
          simp [htn, p])]
      -- PC 26: astore 9
      rw [show f + 18 = (f + 17) + 1 from rfl, cs_fast_step hooks rfl (by simp) rfl]
      -- PC 27: aload 6
      rw [show f + 17 = (f + 16) + 1 from rfl, step_aload_cs hooks (v := .heapRef (objs.size + 1)) (by simp [Jvm.setLocal, h6])]
      -- PC 28..35: aload 9, checkcast, unbox-impl, lstore 10, astore 13, iconst 0, istore 12, lload 10
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 8 (f + 16)]
      change Jvm.runJvmResFast hooks (f + 8) CellState_offsetBy_prog 36 (CellState_offsetBy_prog.drop 36)
        ⟨36, [.i64 p], locs', offHeap objs statics sArrAddr out (k + 1), ()⟩ = _
      conv => lhs; arg 5; whnf
      -- PC 36: lload 1
      rw [show f + 8 = (f + 7) + 1 from rfl]
      rw [cs_fast_step hooks (stk' := [.i64 d, .i64 p]) rfl (by simp) (by
        have hl1' : locs' 1 = .i64 d := by simp [locs', Jvm.setLocal, h1]
        dsimp only [Jvm.stepInstr]; rw [hl1'])]
      -- PC 37..40: plus-qkQi6aY, box-impl, aload 13, swap
      rw [Jvm.runJvmResFast_stepBlockChunk hooks 4 (f + 7)]
      change Jvm.runJvmResFast hooks (f + 3) CellState_offsetBy_prog 41 (CellState_offsetBy_prog.drop 41)
        ⟨41, [csBoxIntOffset (addCellOffset p d), .heapRef (objs.size + 1)], locs',
          offHeap objs statics sArrAddr out (k + 1), ()⟩ = _
      conv => lhs; arg 5; whnf
      -- PC 41: Collection.add
      rw [show f + 3 = (f + 2) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 1])
        (jh' := offHeap objs statics sArrAddr (out ++ [addCellOffset p d]) (k + 1)) (hp' := ())
        (by
          unfold offHeap
          rw [cs_step_col_add hooks (csHeap_get?_push3_1 _ _ _ _ _) (csHeap_get?_push3_0 _ _ _ _ _)]
          rw [csJvmHeap_set_push3_0]
          simp [Array.push, List.map_append])]
      -- PC 42: pop
      rw [show f + 2 = (f + 1) + 1 from rfl, cs_fast_step hooks rfl (by simp) rfl]
      -- PC 43: goto 21
      rw [Jvm.runJvmResFast_goto hooks]
    obtain ⟨locsFin, h6Fin, hrec⟩ := ih (k + 1) (by omega) (by omega)
      (out ++ [addCellOffset p d]) locs' extra
      (by simp [locs', Jvm.setLocal, h1])
      (by simp [locs', Jvm.setLocal, h6])
      (by simp [locs', Jvm.setLocal, h8])
    refine ⟨locsFin, h6Fin, hstep1.trans ?_⟩
    rw [hdrop, List.map_cons]
    simpa [p, List.append_assoc] using hrec

private theorem cellState_offsetBy_onHeap_core
    (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (offDisp : Option (CsState → UInt64 → Nat → List CsVal → Sum (Option CsState) (Option CsVal)))
    (jh : Jvm.JvmHeap CellStateExt) (cAddr sAddr sArrAddr : Nat)
    (cells : List UInt64) (d : UInt64)
    (hlen : cells.length < 2 ^ 31)
    (hcLt : cAddr < jh.objects.size) (hsLt : sAddr < jh.objects.size) (hsaLt : sArrAddr < jh.objects.size)
    (hcGet : jh.objects[cAddr]? = some (.instance csImplCls [("aliveCells", .heapRef sAddr)]))
    (hsGet : jh.objects[sAddr]? = some (.instance "java/util/Set" [("arr", .heapRef sArrAddr)]))
    (hsaGet : jh.objects[sArrAddr]? = some (.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset))))
    (extra : Nat) :
    let hooks := mkCellStateCoreHooks hashCodeFn windowPointsFn offDisp
    let base := jh.objects.size
    ∃ endSt,
      Jvm.runJvmRes hooks (23 * cells.length + 31 + extra) CellState_offsetBy_prog
        (initCsState [(0, .heapRef cAddr), (1, .i64 d)] jh) =
        some (.heapRef (base + 5), endSt) ∧
      csGetField? endSt.jvmHeap (base + 5) csImplCls "aliveCells" = some (.heapRef (base + 4)) ∧
      getCsCol? endSt.jvmHeap (base + 4) =
        some (arrayDedupBoxed (offsetByModel cells d)) ∧
      (∀ addr, addr < base → endSt.jvmHeap.get? addr = jh.get? addr) := by
  dsimp only
  cases jh with | mk objs statics =>
  dsimp only at hcLt hsLt hsaLt hcGet hsGet hsaGet ⊢
  let hooks := mkCellStateCoreHooks hashCodeFn windowPointsFn offDisp
  let base := objs.size
  let jh0 : Jvm.JvmHeap CellStateExt := ⟨objs, statics⟩
  let st0 := initCsState [(0, .heapRef cAddr), (1, .i64 d)] jh0
  let jhAL : Jvm.JvmHeap CellStateExt :=
    ⟨(objs.push (.objArray "java/lang/Object" #[])).push
       (.instance "java/util/ArrayList" [("arr", .heapRef base)]), statics⟩
  let locs21 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    st0.locals 3 (.heapRef sAddr)) 4 (.i32 0)) 5 (.heapRef sAddr))
    6 (.heapRef (base + 1))) 7 (.i32 0)) 8 (.heapRef (base + 2))
  have hgetAL_sAddr : jhAL.get? sAddr = some (.instance "java/util/Set" [("arr", .heapRef sArrAddr)]) := by
    simp only [jhAL, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
    simp [show sAddr ≠ objs.size by omega, show sAddr ≠ objs.size + 1 by omega, hsGet]
  have hgetAL_sArrAddr : jhAL.get? sArrAddr = some (.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset))) := by
    simp only [jhAL, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
    simp [show sArrAddr ≠ objs.size by omega, show sArrAddr ≠ objs.size + 1 by omega, hsaGet]
  have hgetAL_list : jhAL.get? (base + 1) = some (.instance "java/util/ArrayList" [("arr", .heapRef base)]) := by
    simp only [jhAL, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push]
    simp [base]
  have hpre : ∀ f,
      Jvm.runJvmResFast hooks (f + 21) CellState_offsetBy_prog 0 CellState_offsetBy_prog st0 =
      Jvm.runJvmResFast hooks f CellState_offsetBy_prog 21 (CellState_offsetBy_prog.drop 21)
        ⟨21, [], locs21, offHeap objs statics sArrAddr [] 0, ()⟩ := by
    intro f
    change Jvm.runJvmResFast hooks (f + 21) CellState_offsetBy_prog 0 CellState_offsetBy_prog
      ⟨0, [], st0.locals, jh0, ()⟩ = _
    conv => lhs; arg 5; whnf
    -- PC 0: aload 0
    rw [show f + 21 = (f + 20) + 1 from rfl,
      cs_fast_step hooks (stk' := [.heapRef cAddr]) (ls' := st0.locals) (jh' := jh0) rfl (by simp) rfl]
    -- PC 1: getAliveCells
    rw [show f + 20 = (f + 19) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef sAddr]) (ls' := st0.locals) (jh' := jh0) rfl (by simp) (by
      have h1 : Jvm.stepInstr hooks
          (.invokevirtual "com/alexvanyo/composelife/model/CellState" "getAliveCells" "()Ljava/util/Set;")
          ⟨0 + 1, [.heapRef cAddr], st0.locals, jh0, ()⟩ =
        hooks.stepInvokeVirtual ⟨0 + 1, [.heapRef cAddr], st0.locals, jh0, ()⟩
          "com/alexvanyo/composelife/model/CellState" "getAliveCells" "()Ljava/util/Set;" := rfl
      rw [h1]
      change (match csGetField? jh0 cAddr csCls "aliveCells" with
        | some s => Sum.inl (some (Jvm.JvmState.mk (0 + 1 + 1) [s] st0.locals jh0 ()))
        | none => Sum.inr none) = _
      unfold csGetField? jh0
      simp only [Jvm.JvmHeap.get?, hcGet]
      rfl)]
    -- PC 2: checkcast Iterable
    rw [show f + 19 = (f + 18) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef sAddr]) (ls' := st0.locals) (jh' := jh0) rfl (by simp)
      (cs_step_checkcast hooks (obj := .instance "java/util/Set" [("arr", .heapRef sArrAddr)]) hsGet rfl)]
    -- PC 3..7: astore 3, iconst 0, istore 4, aload 3, astore 5
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 5 (f + 18)]
    let locs8 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal st0.locals 3 (.heapRef sAddr)) 4 (.i32 0)) 5 (.heapRef sAddr)
    change Jvm.runJvmResFast hooks (f + 13) CellState_offsetBy_prog 8 (CellState_offsetBy_prog.drop 8)
      ⟨8, [], locs8, jh0, ()⟩ = _
    -- PC 8: newClass ArrayList
    conv => lhs; arg 5; whnf
    rw [show f + 13 = (f + 12) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 1)]) (ls' := locs8) (jh' := jhAL) rfl (by simp) (by
      have h1 : Jvm.stepInstr hooks (.newClass "java/util/ArrayList") ⟨8, [], locs8, jh0, ()⟩ =
          let (addr, h') := allocCsCol jh0 "java/util/ArrayList" #[]
          Sum.inl (some ⟨8 + 1, [.heapRef addr], locs8, h', ()⟩) := rfl
      rw [h1]
      simp [allocCsCol, Jvm.JvmHeap.alloc, jh0, base, jhAL])]
    -- PC 9..11: dup, aload 3, iconst 10
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 3 (f + 12)]
    change Jvm.runJvmResFast hooks (f + 9) CellState_offsetBy_prog 12 (CellState_offsetBy_prog.drop 12)
      ⟨12, [.i32 10, .heapRef sAddr, .heapRef (base + 1), .heapRef (base + 1)], locs8, jhAL, ()⟩ = _
    -- PC 12: collectionSizeOrDefault
    conv => lhs; arg 5; whnf
    rw [show f + 9 = (f + 8) + 1 from rfl]
    have hexAL : Jvm.extractListArray? jhAL sAddr = some (Array.mk (cells.map csBoxIntOffset)) := by
      simp [Jvm.extractListArray?, hgetAL_sAddr, hgetAL_sArrAddr]
    rw [cs_fast_step hooks
      (stk' := [.i32 (UInt32.ofNat cells.length), .heapRef (base + 1), .heapRef (base + 1)])
      (ls' := locs8) (jh' := jhAL) rfl (by simp) (by
      unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
      simp [hexAL])]
    -- PC 13: ArrayList.<init>(I)V
    rw [show f + 8 = (f + 7) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 1)]) (ls' := locs8) (jh' := jhAL) rfl (by simp) (by
      have h1 : Jvm.stepInstr hooks (.invokespecial "java/util/ArrayList" "<init>" "(I)V")
          ⟨12 + 1, [.i32 (UInt32.ofNat cells.length), .heapRef (base + 1), .heapRef (base + 1)], locs8, jhAL, ()⟩ =
          if !(UInt32.ofNat cells.length).toBitVec.slt 0#32 && csHasInstanceType jhAL (base + 1) "java/util/ArrayList" then
            Sum.inl (some ⟨12 + 1 + 1, [.heapRef (base + 1)], locs8, jhAL, ()⟩)
          else Sum.inr none := rfl
      rw [h1, cs_u32_slt_zero_of_lt cells.length hlen]
      simp [csHasInstanceType, hgetAL_list])]
    -- PC 14: checkcast Collection
    rw [show f + 7 = (f + 6) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 1)]) (ls' := locs8) (jh' := jhAL) rfl (by simp)
      (cs_step_checkcast hooks hgetAL_list rfl)]
    -- PC 15..18: astore 6, iconst 0, istore 7, aload 5
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 4 (f + 6)]
    let locs19 := Jvm.setLocal (Jvm.setLocal locs8 6 (.heapRef (base + 1))) 7 (.i32 0)
    change Jvm.runJvmResFast hooks (f + 2) CellState_offsetBy_prog 19 (CellState_offsetBy_prog.drop 19)
      ⟨19, [.heapRef sAddr], locs19, jhAL, ()⟩ = _
    -- PC 19: Iterable.iterator
    conv => lhs; arg 5; whnf
    rw [show f + 2 = (f + 1) + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.heapRef (base + 2)])
      (jh' := offHeap objs statics sArrAddr [] 0) (hp' := ())
      (by
        unfold Jvm.stepInvokeInterfaceGeneric
        simp [hexAL, hgetAL_sAddr, jhAL, Jvm.JvmHeap.alloc, offHeap, base])]
    -- PC 20: astore 8
    rw [cs_fast_step hooks rfl (by simp) rfl]
    rfl
  obtain ⟨locs44, h6_44, hloop⟩ := offsetBy_loop_run hashCodeFn windowPointsFn offDisp
    objs statics sArrAddr cells d hlen hsaLt hsaGet
    0 (Nat.zero_le _) [] locs21 (extra + 7)
    (by simp [locs21, st0, initCsState, Jvm.initJvmState, Jvm.setLocal])
    (by simp [locs21, Jvm.setLocal, base])
    (by simp [locs21, Jvm.setLocal, base])
  simp only [Nat.sub_zero, List.drop_zero, List.nil_append] at hloop
  let jh44 := offHeap objs statics sArrAddr (cells.map (addCellOffset · d)) cells.length
  let dedupArr := arrayDedupBoxed (cells.map (addCellOffset · d))
  let jh48 := (allocCsCol jh44 "java/util/Set" dedupArr).2
  let jh49 := (jh48.alloc (.instance csImplCls [("aliveCells", .heapRef (base + 4))])).2
  have hjh44_sz : jh44.objects.size = base + 3 := by simp [jh44, offHeap, base]
  have h44_50 :
      Jvm.runJvmResFast hooks (extra + 7) CellState_offsetBy_prog 44 (CellState_offsetBy_prog.drop 44)
        ⟨44, [], locs44, jh44, ()⟩ =
      some (.heapRef (base + 5), ⟨50, [.heapRef (base + 5)], locs44, jh49, ()⟩) := by
    conv => lhs; arg 5; whnf
    -- PC 44: aload 6
    rw [show extra + 7 = (extra + 6) + 1 from rfl, step_aload_cs hooks h6_44]
    -- PC 45: checkcast List
    rw [show extra + 6 = (extra + 5) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 1)]) (ls' := locs44) (jh' := jh44) rfl (by simp)
      (cs_step_checkcast hooks (csHeap_get?_push3_1 _ _ _ _ _) rfl)]
    -- PC 46: nop
    rw [show extra + 5 = (extra + 4) + 1 from rfl, cs_fast_step hooks rfl (by simp) rfl]
    -- PC 47: checkcast Iterable
    rw [show extra + 4 = (extra + 3) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 1)]) (ls' := locs44) (jh' := jh44) rfl (by simp)
      (cs_step_checkcast hooks (csHeap_get?_push3_1 _ _ _ _ _) rfl)]
    -- PC 48: CollectionsKt.toSet
    rw [show extra + 3 = (extra + 2) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 4)]) (ls' := locs44) (jh' := jh48) rfl (by simp) (by
      have hCol44 : jh44.get? (base + 1) = some (.instance "java/util/ArrayList" [("arr", .heapRef base)]) :=
        csHeap_get?_push3_1 _ _ _ _ _
      have hArr44 : jh44.get? base =
          some (.objArray "java/lang/Object" (Array.mk ((cells.map (addCellOffset · d)).map csBoxIntOffset))) :=
        csHeap_get?_push3_0 _ _ _ _ _
      rw [cs_step_toSet hooks hCol44 hArr44]
      simp [allocCsCol, Jvm.JvmHeap.alloc, hjh44_sz, dedupArr, jh48])]
    -- PC 49: CellStateKt.CellState
    rw [show extra + 2 = (extra + 1) + 1 from rfl]
    rw [cs_fast_step hooks (stk' := [.heapRef (base + 5)]) (ls' := locs44) (jh' := jh49) rfl (by simp) (by
      have h1 : Jvm.stepInstr hooks
          (.invokestatic "com/alexvanyo/composelife/model/CellStateKt" "CellState"
            "(Ljava/util/Set;)Lcom/alexvanyo/composelife/model/CellState;")
          ⟨44 + 1 + 1 + 1 + 1 + 1, [.heapRef (base + 4)], locs44, jh48, ()⟩ =
        hooks.stepInvokeStatic ⟨44 + 1 + 1 + 1 + 1 + 1, [.heapRef (base + 4)], locs44, jh48, ()⟩
          "com/alexvanyo/composelife/model/CellStateKt" "CellState"
          "(Ljava/util/Set;)Lcom/alexvanyo/composelife/model/CellState;" := rfl
      rw [h1]
      change (if csHasInstanceType jh48 (base + 4) "java/util/Set" = true then
          let (addr, h') := jh48.alloc (.instance csImplCls [("aliveCells", .heapRef (base + 4))])
          Sum.inl (some (Jvm.JvmState.mk (44 + 1 + 1 + 1 + 1 + 1 + 1) [.heapRef addr] locs44 h' ()))
        else Sum.inr none) = _
      have hget4 : jh48.get? (base + 4) = some (.instance "java/util/Set" [("arr", .heapRef (base + 3))]) := by
        simp only [jh48, allocCsCol, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push, hjh44_sz]
        simp
      have hsz48 : jh48.objects.size = base + 5 := by
        simp [jh48, allocCsCol, Jvm.JvmHeap.alloc, hjh44_sz]
      unfold csHasInstanceType
      rw [hget4]
      simp [csIsSubtype, Jvm.JvmHeap.alloc, hsz48, jh49])]
    -- PC 50: areturn
    rfl
  have hrunFast :
      Jvm.runJvmResFast hooks (23 * cells.length + 31 + extra)
        CellState_offsetBy_prog 0 CellState_offsetBy_prog st0 =
      some (.heapRef (base + 5), ⟨50, [.heapRef (base + 5)], locs44, jh49, ()⟩) := by
    rw [show 23 * cells.length + 31 + extra = ((extra + 7) + 23 * cells.length + 3) + 21 by omega]
    exact (hpre _).trans (hloop.trans h44_50)
  have hjh49_get5 : jh49.get? (base + 5) = some (.instance csImplCls [("aliveCells", .heapRef (base + 4))]) := by
    simp only [jh49, jh48, allocCsCol, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push, hjh44_sz]
    simp
  have hjh49_get4 : jh49.get? (base + 4) = some (.instance "java/util/Set" [("arr", .heapRef (base + 3))]) := by
    simp only [jh49, jh48, allocCsCol, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push, hjh44_sz]
    simp
  have hjh49_get3 : jh49.get? (base + 3) = some (.objArray "java/lang/Object" dedupArr) := by
    simp only [jh49, jh48, allocCsCol, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, Array.getElem?_push, Array.size_push, hjh44_sz]
    simp
  refine ⟨⟨50, [.heapRef (base + 5)], locs44, jh49, ()⟩,
    Jvm.runJvmRes_of_runJvmResFast0 hooks _ _ _ _ rfl hrunFast, ?_, ?_, ?_⟩
  · unfold csGetField?; rw [hjh49_get5]; rfl
  · unfold getCsCol? csGetField?; rw [hjh49_get4]; dsimp only; rw [csGetField_obj_arr]; dsimp only; rw [hjh49_get3]; rfl
  · intro addr hlt
    simp only [jh49, jh48, allocCsCol, Jvm.JvmHeap.alloc, Jvm.JvmHeap.get?, jh44, offHeap,
      Array.getElem?_push, Array.size_push]
    simp [show addr ≠ objs.size by omega, show addr ≠ objs.size + 1 by omega,
      show addr ≠ objs.size + 1 + 1 by omega, show addr ≠ objs.size + 1 + 1 + 1 by omega,
      show addr ≠ objs.size + 1 + 1 + 1 + 1 by omega, show addr ≠ objs.size + 1 + 1 + 1 + 1 + 1 by omega]

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b)
    (xs : List α) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨y, hy, hfy⟩
    exact hnd.1 (hf y x hfy ▸ hy)

theorem cellState_offsetBy_equiv (cells : List UInt64) (d : UInt64)
    (hnd : cells.Nodup) (hlen : cells.length < 2 ^ 31) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks (23 * cells.length + 31) CellState_offsetBy_prog
        (initCsState [(0, .heapRef c1), (1, .i64 d)] h1) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some (Array.mk ((offsetByModel cells d).map csBoxIntOffset)) := by
  dsimp only
  let h1 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  have hsz3 : h1.objects.size = 3 := rfl
  obtain ⟨endSt, hrun, hfield, hcol, _⟩ :=
    cellState_offsetBy_onHeap_core (fun _ => 0) (fun _ => #[]) _ h1 2 1 0 cells d hlen
      (by omega) (by omega) (by omega) rfl rfl rfl 0
  have hndOff : (offsetByModel cells d).Nodup :=
    nodup_map_inj (fun _ _ h => addCellOffset_inj_left h) cells hnd
  rw [arrayDedupBoxed_of_nodup (offsetByModel cells d) hndOff] at hcol
  exact ⟨8, 7, endSt, hrun, hfield, hcol⟩

theorem cellState_offsetBy_singleton_equiv (p d : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[csBoxIntOffset p]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 120 CellState_offsetBy_prog
        (initCsState [(0, .heapRef c1), (1, .i64 d)] h1) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some #[csBoxIntOffset (addCellOffset p d)] := by
  dsimp only
  let h1 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" #[csBoxIntOffset p],
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  have hsz3 : h1.objects.size = 3 := rfl
  obtain ⟨endSt, hrun, hfield, hcol, _⟩ :=
    cellState_offsetBy_onHeap_core (fun _ => 0) (fun _ => #[]) _ h1 2 1 0 [p] d (by simp)
      (by omega) (by omega) (by omega) rfl rfl rfl 66
  exact ⟨8, 7, endSt, hrun, hfield, hcol⟩

theorem cellState_withCell_equiv (cells : List UInt64) (p : UInt64) (isAlive : Bool) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog
        (initCsState [(0, .heapRef c1), (1, .i64 p), (3, .i32 (if isAlive then 1 else 0))] h1) =
        some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some (Array.mk ((withCellModel cells p isAlive).map csBoxIntOffset)) := by
  dsimp only [allocCsCol, Jvm.JvmHeap.alloc]
  let h1 : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  cases isAlive
  · let st0 := initCsState [(0, .heapRef 2), (1, .i64 p), (3, .i32 0)] h1
    have h0to13 : Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog st0 =
        Jvm.runJvmRes cellStateHooks 24 CellState_withCell_prog
          { st0 with pc := 13, stack := [csBoxIntOffset p, .heapRef 1] } := rfl
    have hStep13 : Jvm.stepInstr cellStateHooks
        (.invokestatic "kotlin/collections/SetsKt" "minus" "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;")
        { st0 with pc := 13, stack := [csBoxIntOffset p, .heapRef 1] } =
        .inl (some { st0 with
          pc := 14, stack := [.heapRef 4],
          jvmHeap := (allocCsCol h1 "java/util/Set"
            (Array.mk ((cells.filter (· != p)).map csBoxIntOffset))).2 }) := by
      have hraw : Jvm.stepInstr cellStateHooks
          (.invokestatic "kotlin/collections/SetsKt" "minus" "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;")
          { st0 with pc := 13, stack := [csBoxIntOffset p, .heapRef 1] } =
          match listFilterNeqVal? h1 (cells.map csBoxIntOffset) (csBoxIntOffset p) with
          | some filtered =>
            let (addr, h') := allocCsCol h1 "java/util/Set" (Array.mk filtered)
            .inl (some { st0 with pc := 14, stack := [.heapRef addr], jvmHeap := h' })
          | none => .inr none := rfl
      rw [hraw, listFilterNeqVal?_map_boxIntOffset]
      rfl
    let hAfter13 := (allocCsCol h1 "java/util/Set"
      (Array.mk ((cells.filter (· != p)).map csBoxIntOffset))).2
    let hFinal := (hAfter13.alloc (.instance csImplCls [("aliveCells", .heapRef 4)])).2
    refine ⟨5, 4, { st0 with pc := 15, stack := [.heapRef 5], jvmHeap := hFinal }, ?_, rfl, rfl⟩
    change Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog st0 = _
    rw [h0to13, Jvm.runJvmRes_nonbranch cellStateHooks 23 _ _ _ rfl rfl, hStep13]
    rfl
  · let st0 := initCsState [(0, .heapRef 2), (1, .i64 p), (3, .i32 1)] h1
    have h0to6 : Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog st0 =
        Jvm.runJvmRes cellStateHooks 24 CellState_withCell_prog
          { st0 with pc := 6, stack := [csBoxIntOffset p, .heapRef 1] } := rfl
    have hStep6 : Jvm.stepInstr cellStateHooks
        (.invokestatic "kotlin/collections/SetsKt" "plus" "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;")
        { st0 with pc := 6, stack := [csBoxIntOffset p, .heapRef 1] } =
        .inl (some { st0 with
          pc := 7, stack := [.heapRef 4],
          jvmHeap := (allocCsCol h1 "java/util/Set"
            (Array.mk ((withCellModel cells p true).map csBoxIntOffset))).2 }) := by
      have hraw : Jvm.stepInstr cellStateHooks
          (.invokestatic "kotlin/collections/SetsKt" "plus" "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;")
          { st0 with pc := 6, stack := [csBoxIntOffset p, .heapRef 1] } =
          match arrayContainsVal? h1 (Array.mk (cells.map csBoxIntOffset)) (csBoxIntOffset p) with
          | some found =>
            let next := if found then Array.mk (cells.map csBoxIntOffset)
              else Array.mk (cells.map csBoxIntOffset ++ [csBoxIntOffset p])
            let (addr, h') := allocCsCol h1 "java/util/Set" next
            .inl (some { st0 with pc := 7, stack := [.heapRef addr], jvmHeap := h' })
          | none => .inr none := rfl
      rw [hraw, arrayContainsVal?_map_boxIntOffset]
      unfold withCellModel
      simp only [↓reduceIte]
      cases cells.contains p <;> simp [List.map_append, allocCsCol, Jvm.JvmHeap.alloc, h1]
    let hAfter6 := (allocCsCol h1 "java/util/Set"
      (Array.mk ((withCellModel cells p true).map csBoxIntOffset))).2
    let hFinal := (hAfter6.alloc (.instance csImplCls [("aliveCells", .heapRef 4)])).2
    refine ⟨5, 4, { st0 with pc := 15, stack := [.heapRef 5], jvmHeap := hFinal }, ?_, rfl, rfl⟩
    change Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog st0 = _
    rw [h0to6, Jvm.runJvmRes_nonbranch cellStateHooks 23 _ _ _ rfl rfl, hStep6]
    rfl

/-! ### `CellState.getAliveCellsInWindow` -/

private def winHeap (alive winPts outPts : Array CsVal) (idx : UInt32) : Jvm.JvmHeap CellStateExt :=
  ⟨#[.objArray "java/lang/Object" alive,
     .instance "java/util/Set" [("arr", .heapRef 0)],
     .instance csImplCls [("aliveCells", .heapRef 1)],
     .instance intRectCls [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)],
     .objArray "java/lang/Object" winPts,
     .instance "java/util/List" [("arr", .heapRef 4)],
     .objArray "java/lang/Object" outPts,
     .instance "java/util/ArrayList" [("arr", .heapRef 6)],
     .instance "java/util/Iterator" [("arr", .heapRef 4), ("idx", .i32 idx)]], []⟩

private theorem win_loop_step {f : Nat}
    {winFn : CsVal → Array UInt64}
    {alive winPts outPts : Array CsVal} {idx : UInt32} {p : UInt64} {locs : Nat → CsVal}
    {found : Bool}
    (hlt : idx.toNat < winPts.size)
    (hget : winPts[idx.toNat] = csBoxIntOffset p)
    (hcont : arrayContainsVal? (winHeap alive winPts outPts (idx + 1)) alive (csBoxIntOffset p) = some found)
    (h0 : locs 0 = .heapRef 2)
    (h5 : locs 5 = .heapRef 7)
    (h7 : locs 7 = .heapRef 8) :
    let hooks := mkCellStateHooks (windowPointsFn := winFn)
    let nextOut := if found then outPts.push (csBoxIntOffset p) else outPts
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (csBoxIntOffset p)) 9 (.i64 p)) 11 (.i32 0)
    Jvm.runJvmResFast hooks (f + 24) CellState_getAliveCellsInWindow_prog 21
      (CellState_getAliveCellsInWindow_prog.drop 21) ⟨21, [], locs, winHeap alive winPts outPts idx, ()⟩ =
    Jvm.runJvmResFast hooks (if found then f + 1 else f + 6)
      CellState_getAliveCellsInWindow_prog 21
      (CellState_getAliveCellsInWindow_prog.drop 21) ⟨21, [], locs', winHeap alive winPts nextOut (idx + 1), ()⟩ := by
  dsimp only
  let hooks := mkCellStateHooks (windowPointsFn := winFn)
  let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (csBoxIntOffset p)) 9 (.i64 p)) 11 (.i32 0)
  conv => lhs; arg 5; whnf
  -- PC 21: aload 7
  rw [show f + 24 = (f + 23) + 1 from rfl, step_aload_cs hooks h7]
  -- PC 22: Iterator.hasNext -> 1
  rw [show f + 23 = (f + 22) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 1]) (jh' := winHeap alive winPts outPts idx) (hp' := ())
    (by
      change Sum.inl (some (Jvm.JvmState.mk 23 [.i32 (if idx.toNat < winPts.size then 1 else 0)] locs
        (winHeap alive winPts outPts idx) ())) = _
      simp [hlt])]
  -- PC 23: ifeq 44 -> fallthrough
  rw [show f + 22 = (f + 21) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
  -- PC 24: aload 7
  rw [show f + 21 = (f + 20) + 1 from rfl, step_aload_cs hooks h7]
  -- PC 25: Iterator.next -> csBoxIntOffset p
  rw [show f + 20 = (f + 19) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [csBoxIntOffset p])
    (jh' := winHeap alive winPts outPts (idx + 1)) (hp' := ())
    (by
      change (if h : idx.toNat < winPts.size then
          Sum.inl (some (Jvm.JvmState.mk 26 [winPts[idx.toNat]] locs (winHeap alive winPts outPts (idx + 1)) ()))
        else Sum.inr none) = _
      simp [hlt, hget])]
  -- PC 26..32: astore 8, aload 8, checkcast IntOffset, unbox-impl, lstore 9, iconst 0, istore 11
  rw [Jvm.runJvmResFast_stepBlockChunk hooks 7 (f + 19)]
  change Jvm.runJvmResFast hooks (f + 12) CellState_getAliveCellsInWindow_prog 33
    (CellState_getAliveCellsInWindow_prog.drop 33)
    ⟨33, [], locs', winHeap alive winPts outPts (idx + 1), ()⟩ = _
  conv => lhs; arg 5; whnf
  -- PC 33: aload 0
  rw [show f + 12 = (f + 11) + 1 from rfl, step_aload_cs hooks (v := .heapRef 2) (by simp [locs', Jvm.setLocal, h0])]
  -- PC 34..36: getAliveCells, lload 9, box-impl
  rw [Jvm.runJvmResFast_stepBlockChunk hooks 3 (f + 11)]
  change Jvm.runJvmResFast hooks (f + 8) CellState_getAliveCellsInWindow_prog 37
    (CellState_getAliveCellsInWindow_prog.drop 37)
    ⟨37, [csBoxIntOffset p, .heapRef 1], locs',
      winHeap alive winPts outPts (idx + 1), ()⟩ = _
  conv => lhs; arg 5; whnf
  -- PC 37: Set.contains
  rw [show f + 8 = (f + 7) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 (if found then 1 else 0)])
    (jh' := winHeap alive winPts outPts (idx + 1)) (hp' := ())
    (by
      change (match arrayContainsVal? (winHeap alive winPts outPts (idx + 1)) alive (csBoxIntOffset p) with
        | some b => Sum.inl (some (Jvm.JvmState.mk 38 [.i32 (if b then 1 else 0)] locs'
            (winHeap alive winPts outPts (idx + 1)) ()))
        | none => Sum.inr none) = _
      rw [hcont])]
  cases found
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show f + 7 = (f + 6) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch hooks rfl]
  · simp only [↓reduceIte]
    rw [show f + 7 = (f + 6) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
    -- PC 39: aload 5
    rw [show f + 6 = (f + 5) + 1 from rfl, step_aload_cs hooks (v := .heapRef 7) (by simp [locs', Jvm.setLocal, h5])]
    -- PC 40: aload 8
    rw [show f + 5 = (f + 4) + 1 from rfl, step_aload_cs hooks (v := csBoxIntOffset p) (by simp [locs', Jvm.setLocal])]
    -- PC 41: Collection.add
    rw [show f + 4 = (f + 3) + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 1])
      (jh' := winHeap alive winPts (outPts.push (csBoxIntOffset p)) (idx + 1)) (hp' := ()) (by rfl)]
    -- PC 42: pop
    rw [show f + 3 = (f + 2) + 1 from rfl]
    rw [Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp) rfl rfl]
    conv => lhs; arg 5; whnf
    rw [show f + 2 = (f + 1) + 1 from rfl, Jvm.runJvmResFast_goto hooks]

set_option maxHeartbeats 400000 in
private theorem win_loop_run {winFn : CsVal → Array UInt64}
    (alive : List UInt64) (winPts : List UInt64) (hsz : winPts.length < 2 ^ 32) :
    ∀ (k : Nat), k ≤ winPts.length → ∀ (outPts : List UInt64) (locs : Nat → CsVal) (extra : Nat),
      locs 0 = .heapRef 2 →
      locs 5 = .heapRef 7 →
      locs 7 = .heapRef 8 →
      ∃ endSt,
        Jvm.runJvmResFast (mkCellStateHooks (windowPointsFn := winFn))
          (extra + 24 * (winPts.length - k) + 8)
          CellState_getAliveCellsInWindow_prog 21
          (CellState_getAliveCellsInWindow_prog.drop 21)
          ⟨21, [], locs,
            winHeap (Array.mk (alive.map csBoxIntOffset)) (Array.mk (winPts.map csBoxIntOffset))
              (Array.mk (outPts.map csBoxIntOffset)) (UInt32.ofNat k), ()⟩ =
          some (.heapRef 7, endSt) ∧
        getCsCol? endSt.jvmHeap 7 =
          some (Array.mk ((outPts ++ (winPts.drop k).filter (fun p => alive.contains p)).map csBoxIntOffset)) := by
  intro k _hk
  induction hrem : winPts.length - k generalizing k with
  | zero =>
    intro outPts locs extra h0 h5 h7
    have hk_eq : k = winPts.length := by omega
    subst hk_eq
    refine ⟨⟨48, [.heapRef 7], locs,
      winHeap (Array.mk (alive.map csBoxIntOffset)) (Array.mk (winPts.map csBoxIntOffset))
        (Array.mk (outPts.map csBoxIntOffset)) (UInt32.ofNat winPts.length), ()⟩, ?_, ?_⟩
    · rw [show extra + 24 * 0 + 8 = extra + 8 from by omega]
      conv => lhs; arg 5; whnf
      rw [show extra + 8 = (extra + 7) + 1 from rfl, step_aload_cs _ h7]
      rw [show extra + 7 = (extra + 6) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step _ (stk' := [.i32 0])
        (jh' := winHeap (Array.mk (alive.map csBoxIntOffset)) (Array.mk (winPts.map csBoxIntOffset))
          (Array.mk (outPts.map csBoxIntOffset)) (UInt32.ofNat winPts.length)) (hp' := ())
        (by
          change Sum.inl (some (Jvm.JvmState.mk 23
            [.i32 (if (UInt32.ofNat winPts.length).toNat < (Array.mk (winPts.map csBoxIntOffset)).size then 1 else 0)]
            locs (winHeap (Array.mk (alive.map csBoxIntOffset)) (Array.mk (winPts.map csBoxIntOffset))
              (Array.mk (outPts.map csBoxIntOffset)) (UInt32.ofNat winPts.length)) ())) = _
          simp [Nat.mod_eq_of_lt hsz])]
      rw [show extra + 6 = (extra + 5) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch _ rfl]
      conv => lhs; arg 5; whnf
      rw [show extra + 5 = (extra + 4) + 1 from rfl, step_aload_cs _ h5]
      rfl
    · simp only [List.drop_eq_nil_of_le (Nat.le_refl _), List.filter_nil, List.append_nil]
      rfl
  | succ m ih =>
    intro outPts locs extra h0 h5 h7
    have hklt : k < winPts.length := by omega
    have hklt32 : k < 2 ^ 32 := Nat.lt_trans hklt hsz
    have htoNat : (UInt32.ofNat k).toNat = k := by
      simp [Nat.mod_eq_of_lt hklt32]
    have hltArr : (UInt32.ofNat k).toNat < (Array.mk (winPts.map csBoxIntOffset)).size := by
      simp [htoNat, hklt]
    have hget : (Array.mk (winPts.map csBoxIntOffset))[(UInt32.ofNat k).toNat] =
        csBoxIntOffset winPts[k] := by
      simp [htoNat]
    have hdrop : winPts.drop k = winPts[k] :: winPts.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have hidxNext : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
      simp [UInt32.ofNat_add]
    have hstep := win_loop_step (winFn := winFn) (f := extra + 24 * m + 8)
      (alive := Array.mk (alive.map csBoxIntOffset))
      (winPts := Array.mk (winPts.map csBoxIntOffset))
      (outPts := Array.mk (outPts.map csBoxIntOffset))
      (idx := UInt32.ofNat k) (p := winPts[k]) (locs := locs) (found := alive.contains winPts[k])
      hltArr hget (arrayContainsVal?_map_boxIntOffset _ alive winPts[k]) h0 h5 h7
    dsimp only at hstep
    rw [show extra + 24 * (m + 1) + 8 = (extra + 24 * m + 8) + 24 from by omega]
    rw [hstep, hidxNext]
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (csBoxIntOffset winPts[k])) 9 (.i64 winPts[k])) 11 (.i32 0)
    have h0' : locs' 0 = .heapRef 2 := by simp [locs', Jvm.setLocal, h0]
    have h5' : locs' 5 = .heapRef 7 := by simp [locs', Jvm.setLocal, h5]
    have h7' : locs' 7 = .heapRef 8 := by simp [locs', Jvm.setLocal, h7]
    cases hc : alive.contains winPts[k]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (k + 1) (by omega) (by omega) outPts locs' (extra + 6) h0' h5' h7'
      rw [show (extra + 24 * m + 8) + 6 = (extra + 6) + 24 * m + 8 from by omega]
      rcases hrec with ⟨endSt, hrun, hcol⟩
      refine ⟨endSt, hrun, ?_⟩
      rw [hdrop, List.filter_cons, hc]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcol
    · simp only [↓reduceIte]
      have happ : (Array.mk (outPts.map csBoxIntOffset)).push (csBoxIntOffset winPts[k]) =
          Array.mk ((outPts ++ [winPts[k]]).map csBoxIntOffset) := by
        simp [Array.push]
      rw [happ]
      have hrec := ih (k + 1) (by omega) (by omega) (outPts ++ [winPts[k]]) locs' (extra + 1) h0' h5' h7'
      rw [show (extra + 24 * m + 8) + 1 = (extra + 1) + 24 * m + 8 from by omega]
      rcases hrec with ⟨endSt, hrun, hcol⟩
      refine ⟨endSt, hrun, ?_⟩
      rw [hdrop, List.filter_cons, hc]
      simp only [↓reduceIte, List.append_assoc, List.singleton_append] at hcol ⊢
      exact hcol

set_option maxHeartbeats 800000 in
theorem cellState_getAliveCellsInWindow_equiv (alive winPts : List UInt64) (hsz : winPts.length < 2 ^ 32) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (alive.map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (winAddr, h2) := h1.alloc (.instance intRectCls
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
    ∃ listAddr endSt,
      Jvm.runJvmRes (mkCellStateHooks (windowPointsFn := fun _ => Array.mk winPts))
        (24 * winPts.length + 30) CellState_getAliveCellsInWindow_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef winAddr)] h2) =
        some (.heapRef listAddr, endSt) ∧
      getCsCol? endSt.jvmHeap listAddr =
        some (Array.mk ((winPts.filter fun p => alive.contains p).map csBoxIntOffset)) := by
  dsimp only
  let hooks := mkCellStateHooks (windowPointsFn := fun _ => Array.mk winPts)
  let hInit : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (alive.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)],
       .instance intRectCls [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)]], []⟩
  let locs21 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (initCsState [(0, .heapRef 2), (1, .heapRef 3)] hInit).locals
      2 (.heapRef 5)) 3 (.i32 0)) 4 (.heapRef 5)) 5 (.heapRef 7)) 6 (.i32 0)) 7 (.heapRef 8)
  have hpre : ∀ f,
      Jvm.runJvmResFast hooks ((f + 1) + 21) CellState_getAliveCellsInWindow_prog 0 CellState_getAliveCellsInWindow_prog
        (initCsState [(0, .heapRef 2), (1, .heapRef 3)] hInit) =
      Jvm.runJvmResFast hooks (f + 1) CellState_getAliveCellsInWindow_prog 21
        (CellState_getAliveCellsInWindow_prog.drop 21)
        ⟨21, [], locs21,
          winHeap (Array.mk (alive.map csBoxIntOffset)) (Array.mk (winPts.map csBoxIntOffset))
            (Array.mk ([].map csBoxIntOffset)) (UInt32.ofNat 0), ()⟩ := by
    intro f
    rw [Jvm.runJvmResFast_stepBlockChunk hooks 21 ((f + 1) + 21)]
    rfl
  have hrec := win_loop_run (winFn := fun _ => Array.mk winPts) alive winPts hsz 0 (Nat.zero_le _) [] locs21
    1 rfl rfl rfl
  rcases hrec with ⟨endSt, hrun, hcol⟩
  refine ⟨7, endSt, ?_, by simpa using hcol⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 hooks (24 * winPts.length + 30) _ _ _ rfl
  change Jvm.runJvmResFast hooks (24 * winPts.length + 30) CellState_getAliveCellsInWindow_prog 0
    CellState_getAliveCellsInWindow_prog (initCsState [(0, .heapRef 2), (1, .heapRef 3)] hInit) = _
  rw [show 24 * winPts.length + 30 = ((1 + 24 * (winPts.length - 0) + 7) + 1) + 21 from by omega, hpre]
  exact hrun

theorem cellState_getAliveCellsInWindow_inAndOut_equiv (alive : List UInt64) (pIn pOut : UInt64)
    (hIn : alive.contains pIn = true) (hOut : alive.contains pOut = false) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (alive.map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (winAddr, h2) := h1.alloc (.instance intRectCls
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
    ∃ listAddr endSt,
      Jvm.runJvmRes (mkCellStateHooks (windowPointsFn := fun _ => #[pOut, pIn]))
        78 CellState_getAliveCellsInWindow_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef winAddr)] h2) =
        some (.heapRef listAddr, endSt) ∧
      getCsCol? endSt.jvmHeap listAddr = some #[csBoxIntOffset pIn] := by
  have h := cellState_getAliveCellsInWindow_equiv alive [pOut, pIn] (by simp)
  simp only [List.length_cons, List.length_nil, List.filter_cons, List.filter_nil,
    hIn, hOut, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil] at h
  exact h

/-! ### `CellState.getBoundingBox` -/

theorem cellState_getBoundingBox_empty_equiv :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks 40 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 0) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 0) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 0) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 0) :=
  ⟨3, _, rfl, rfl, rfl, rfl, rfl⟩

theorem cellState_equals_nonCellState_false (cells : List UInt64) (s : String) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    Jvm.runJvm cellStateHooks 30 CellState_equals_prog
      (initCsState [(0, .heapRef c1), (1, .str s)] h1) = some (.i32 0) := rfl

theorem cellState_equals_equiv (a b : List UInt64) (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map csBoxIntOffset))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks 40 CellState_equals_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) =
      some (.i32 (if cellStateEqualsModel a b then 1 else 0)) := by
  dsimp only
  let hHeap : Jvm.JvmHeap CellStateExt :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (a.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .objArray "java/lang/Object" (Array.mk (b.map csBoxIntOffset)),
       .instance "java/util/Set" [("arr", .heapRef 2)],
       .instance csImplCls [("aliveCells", .heapRef 1)],
       .instance csImplCls [("aliveCells", .heapRef 3)]], []⟩
  let locs := (initCsState [(0, .heapRef 4), (1, .heapRef 5)] hHeap).locals
  have hst :
      initCsState
        [(0, .heapRef ((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).2
            "java/util/Set" (Array.mk (b.map csBoxIntOffset))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).1)])).1),
         (1, .heapRef (((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).2
            "java/util/Set" (Array.mk (b.map csBoxIntOffset))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).1)])).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).2
            "java/util/Set" (Array.mk (b.map csBoxIntOffset))).1)])).1)]
        (((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).2
            "java/util/Set" (Array.mk (b.map csBoxIntOffset))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).1)])).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map csBoxIntOffset))).2
            "java/util/Set" (Array.mk (b.map csBoxIntOffset))).1)])).2 =
      ⟨0, [], locs, hHeap, ()⟩ := rfl
  have hres : ∃ endSt,
      Jvm.runJvmResFast cellStateHooks 40 CellState_equals_prog 0 CellState_equals_prog
        ⟨0, [], locs, hHeap, ()⟩ =
      some (.i32 (if cellStateEqualsModel a b then 1 else 0), endSt) := by
    have h1 :
        Jvm.runJvmResFast cellStateHooks 40 CellState_equals_prog 0 CellState_equals_prog
          ⟨0, [], locs, hHeap, ()⟩ =
        Jvm.runJvmResFast cellStateHooks 30 CellState_equals_prog 12 (CellState_equals_prog.drop 12)
          ⟨12, [.i32 (UInt32.ofNat b.length), .i32 (UInt32.ofNat a.length)], locs, hHeap, ()⟩ := by
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 2 40]
      change Jvm.runJvmResFast cellStateHooks 38 CellState_equals_prog 2
        (CellState_equals_prog.drop 2) ⟨2, [.i32 1], locs, hHeap, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show (38 : Nat) = 37 + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 7 37]
      change Jvm.runJvmResFast cellStateHooks 30 CellState_equals_prog 12
        (CellState_equals_prog.drop 12)
        ⟨12, [.i32 (UInt32.ofNat (Array.mk (b.map csBoxIntOffset)).size),
              .i32 (UInt32.ofNat (Array.mk (a.map csBoxIntOffset)).size)], locs, hHeap, ()⟩ = _
      simp
    by_cases hlen : a.length = b.length
    · have huEq : UInt32.ofNat a.length = UInt32.ofNat b.length := congrArg UInt32.ofNat hlen
      have h2 :
          Jvm.runJvmResFast cellStateHooks 30 CellState_equals_prog 12 (CellState_equals_prog.drop 12)
            ⟨12, [.i32 (UInt32.ofNat b.length), .i32 (UInt32.ofNat a.length)], locs, hHeap, ()⟩ =
          Jvm.runJvmResFast cellStateHooks 22 CellState_equals_prog 20 (CellState_equals_prog.drop 20)
            ⟨20, [.i32 (if b.all (fun x => a.contains x) then 1 else 0)], locs, hHeap, ()⟩ := by
        conv => lhs; arg 5; whnf
        rw [show (30 : Nat) = 29 + 1 from rfl, Jvm.runJvmResFast_if_icmpne_fallthrough cellStateHooks huEq]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 6 29]
        change Jvm.runJvmResFast cellStateHooks 23 CellState_equals_prog 19
          (CellState_equals_prog.drop 19)
          ⟨19, [.heapRef 3, .heapRef 1], locs, hHeap, ()⟩ = _
        conv => lhs; arg 5; whnf
        rw [show (23 : Nat) = 22 + 1 from rfl]
        rw [Jvm.runJvmResFast_invokeinterface_step cellStateHooks
          (stk' := [.i32 (if b.all (fun x => a.contains x) then 1 else 0)])
          (jh' := hHeap) (hp' := ())
          (by
            change (match arrayContainsAll? hHeap (Array.mk (a.map csBoxIntOffset)) (Array.mk (b.map csBoxIntOffset)) with
              | some ok => Sum.inl (some (Jvm.JvmState.mk 20 [.i32 (if ok then 1 else 0)] locs hHeap ()))
              | none => Sum.inr none) = _
            rw [arrayContainsAll?_map_boxIntOffset])]
        rfl
      cases hall : b.all (fun x => a.contains x)
      · refine ⟨⟨24, [.i32 0], locs, hHeap, ()⟩, ?_⟩
        rw [h1, h2, hall]
        simp only [cellStateEqualsModel, hlen, beq_self_eq_true, hall, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        conv => lhs; arg 5; whnf
        rw [show (22 : Nat) = 21 + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
        rfl
      · refine ⟨⟨24, [.i32 1], locs, hHeap, ()⟩, ?_⟩
        rw [h1, h2, hall]
        simp only [cellStateEqualsModel, hlen, beq_self_eq_true, hall, Bool.and_true, ↓reduceIte]
        conv => lhs; arg 5; whnf
        rw [show (22 : Nat) = 21 + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough cellStateHooks (by decide)]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 21]
        change Jvm.runJvmResFast cellStateHooks 20 CellState_equals_prog 22
          (CellState_equals_prog.drop 22) ⟨22, [.i32 1], locs, hHeap, ()⟩ = _
        conv => lhs; arg 5; whnf
        rw [show (20 : Nat) = 19 + 1 from rfl, Jvm.runJvmResFast_goto cellStateHooks]
        rfl
    · have huNe : UInt32.ofNat a.length ≠ UInt32.ofNat b.length := by
        intro heq
        have ht := congrArg UInt32.toNat heq
        have ha' : (UInt32.ofNat a.length).toNat = a.length := by
          rw [UInt32.toNat_ofNat_of_lt' ha]
        have hb' : (UInt32.ofNat b.length).toNat = b.length := by
          rw [UInt32.toNat_ofNat_of_lt' hb]
        rw [ha', hb'] at ht
        exact hlen ht
      refine ⟨⟨24, [.i32 0], locs, hHeap, ()⟩, ?_⟩
      rw [h1]
      simp only [cellStateEqualsModel, Jvm.beq_false_of_ne' hlen, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      conv => lhs; arg 5; whnf
      rw [show (30 : Nat) = 29 + 1 from rfl, Jvm.runJvmResFast_if_icmpne_branch cellStateHooks huNe]
      rfl
  rcases hres with ⟨endSt, hr⟩
  rw [hst, Jvm.runJvm_eq_runJvmRes cellStateHooks (csHooks_iteZ _ _) (csHooks_iteNZ _ _) 40,
    Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 40 _ _ _ rfl hr]
  rfl

theorem cellState_hashCode_equiv (hashCodeFn : CsVal → UInt32) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    Jvm.runJvm (mkCellStateHooks hashCodeFn) 20 CellState_hashCode_prog
      (initCsState [(0, .heapRef c1)] h1) = some (.i32 (hashCodeFn (.heapRef 4))) := rfl

/-! ### `CellStateKt.equalsModuloOffset` -/

theorem cellStateKt_equalsModuloOffset_empty_equiv :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[]
    let (s2, h1) := allocCsCol h0 "java/util/Set" #[]
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks 40 CellStateKt_equalsModuloOffset_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.i32 1) := rfl

theorem cellStateKt_equalsModuloOffset_diffSize_equiv (p : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[csBoxIntOffset p]
    let (s2, h1) := allocCsCol h0 "java/util/Set" #[]
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks 40 CellStateKt_equalsModuloOffset_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.i32 0) := rfl

/-! ### Generic symbolic extremum loop for `getBoundingBox` and `equalsModuloOffset` -/

private def csExtremumStep (isY isMax : Bool) (best : Int32) (p : UInt64) : Int32 :=
  let v := if isY then cellOffsetY p else cellOffsetX p
  if isMax then (if best < v then v else best)
  else (if v < best then v else best)

private def csExtremumLoopInstrs (p0 itSlot tmpL tmpZ curSlot bestSlot : Nat)
    (isY isMax : Bool) : List Jvm.JvmInstr :=
  [ .aload itSlot,
    .invokeinterface "java/util/Iterator" "hasNext" "()Z",
    .ifeq (p0 + 19),
    .aload itSlot,
    .invokeinterface "java/util/Iterator" "next" "()Ljava/lang/Object;",
    .checkcast "androidx/compose/ui/unit/IntOffset",
    .invokevirtual "androidx/compose/ui/unit/IntOffset" "unbox-impl" "()J",
    .lstore tmpL,
    .iconst 0,
    .istore tmpZ,
    .lload tmpL,
    .invokestatic "androidx/compose/ui/unit/IntOffset" (if isY then "getY-impl" else "getX-impl") "(J)I",
    .istore curSlot,
    .iload bestSlot,
    .iload curSlot,
    if isMax then .if_icmpge p0 else .if_icmple p0,
    .iload curSlot,
    .istore bestSlot,
    .goto p0 ]

private theorem csHeap_get?_push1_lt (objs : Array (Jvm.HeapObj CellStateExt))
    (o : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal))
    {addr : Nat} (hlt : addr < objs.size) :
    (Jvm.JvmHeap.mk (objs.push o) statics).get? addr = objs[addr]? := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push]
  simp [show addr ≠ objs.size by omega]

private theorem csHeap_get?_push1_eq (objs : Array (Jvm.HeapObj CellStateExt))
    (o : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (objs.push o) statics).get? objs.size = some o := by
  simp only [Jvm.JvmHeap.get?, Array.getElem?_push_size]

private theorem csJvmHeap_set_push1 (objs : Array (Jvm.HeapObj CellStateExt))
    (o o' : Jvm.HeapObj CellStateExt) (statics : List (String × String × CsVal)) :
    (Jvm.JvmHeap.mk (objs.push o) statics).set objs.size o' = ⟨objs.push o', statics⟩ := by
  have hlt : objs.size < (objs.push o).size := by simp
  simp only [Jvm.JvmHeap.set, hlt, ↓reduceDIte]
  congr 1
  apply Array.toList_inj.mp
  simp only [Array.toList_set, Array.toList_push]
  rw [List.set_append]
  simp [show ¬(objs.size < objs.size) by omega]

private theorem cs_extremum_loop (prog : List Jvm.JvmInstr)
    (p0 itSlot tmpL tmpZ curSlot bestSlot : Nat) (isY isMax : Bool)
    (tail : List Jvm.JvmInstr)
    (hslice : prog.drop p0 = csExtremumLoopInstrs p0 itSlot tmpL tmpZ curSlot bestSlot isY isMax ++ tail)
    (_htail : prog.drop (p0 + 19) = tail)
    (hdist : itSlot ≠ tmpL ∧ itSlot ≠ tmpZ ∧ itSlot ≠ curSlot ∧ itSlot ≠ bestSlot ∧
             bestSlot ≠ tmpL ∧ bestSlot ≠ tmpZ ∧ bestSlot ≠ curSlot ∧
             curSlot ≠ tmpL ∧ curSlot ≠ tmpZ ∧ tmpL ≠ tmpZ)
    (objs : Array (Jvm.HeapObj CellStateExt)) (statics : List (String × String × CsVal))
    (sArrAddr : Nat) (cells : List UInt64) (hlen : cells.length < 2 ^ 32)
    (hsaLt : sArrAddr < objs.size)
    (hsaGet : objs[sArrAddr]? = some (.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset))))
    {contFuel : Nat} {P : Option (CsVal × CsState) → Prop} :
    ∀ (k : Nat), k ≤ cells.length → ∀ (best : Int32) (locs : Nat → CsVal) (extra : Nat),
      locs itSlot = .heapRef objs.size →
      locs bestSlot = .i32 best.toUInt32 →
      (∀ (locs' : Nat → CsVal) (extra' : Nat),
        locs' bestSlot = .i32 ((cells.drop k).foldl (csExtremumStep isY isMax) best).toUInt32 →
        (∀ s, s ≠ tmpL → s ≠ tmpZ → s ≠ curSlot → s ≠ bestSlot → locs' s = locs s) →
        P (Jvm.runJvmResFast cellStateHooks (extra' + contFuel) prog (p0 + 19) (prog.drop (p0 + 19))
          ⟨p0 + 19, [], locs',
           ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat cells.length))]),
            statics⟩, ()⟩)) →
      P (Jvm.runJvmResFast cellStateHooks (extra + 19 * (cells.length - k) + 3 + contFuel) prog p0 (prog.drop p0)
        ⟨p0, [], locs,
         ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat k))]),
          statics⟩, ()⟩) := by
  intro k _hk
  induction hrem : cells.length - k generalizing k with
  | zero =>
    intro best locs extra hIt hBest hcont
    have hkeq : k = cells.length := by omega
    subst hkeq
    rw [show extra + 19 * 0 + 3 + contFuel = ((extra + contFuel) + 2) + 1 by omega]
    have hstep0 :
        Jvm.runJvmResFast cellStateHooks (((extra + contFuel) + 2) + 1) prog p0 (prog.drop p0)
          ⟨p0, [], locs,
           ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat cells.length))]),
            statics⟩, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (extra + contFuel) prog (p0 + 19) (prog.drop (p0 + 19))
          ⟨p0 + 19, [], locs,
           ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat cells.length))]),
            statics⟩, ()⟩ := by
      conv => lhs; arg 5; rw [hslice, csExtremumLoopInstrs]; dsimp only [List.cons_append, List.nil_append]
      rw [step_aload_cs cellStateHooks hIt]
      rw [show (extra + contFuel) + 2 = ((extra + contFuel) + 1) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step cellStateHooks (stk' := [.i32 0])
        (jh' := ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat cells.length))]),
                 statics⟩) (hp' := ())
        (by
          rw [cs_step_iter_hasNext cellStateHooks (csHeap_get?_push1_eq _ _ _)
            (by rw [csHeap_get?_push1_lt _ _ _ hsaLt, hsaGet])]
          have htn : (UInt32.ofNat cells.length).toNat = cells.length := Nat.mod_eq_of_lt hlen
          simp [htn])]
      rw [Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
    rw [hstep0]
    apply hcont locs extra
    · simp only [List.drop_eq_nil_of_le (Nat.le_refl _), List.foldl_nil]; exact hBest
    · intro s _ _ _ _; rfl
  | succ m ih =>
    intro best locs extra hIt hBest hcont
    have hklt : k < cells.length := by omega
    have htn : (UInt32.ofNat k).toNat = k := Nat.mod_eq_of_lt (by omega : k < 4294967296)
    have hinc : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by simp [UInt32.ofNat_add]
    have hdrop : cells.drop k = cells[k] :: cells.drop (k + 1) := List.drop_eq_getElem_cons hklt
    let p := cells[k]
    let v : Int32 := if isY then cellOffsetY p else cellOffsetX p
    let locsMid := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs tmpL (.i64 p)) tmpZ (.i32 0)) curSlot (.i32 v.toUInt32)
    let jhNext : Jvm.JvmHeap CellStateExt :=
      ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat (k + 1)))]), statics⟩
    let f := extra + 19 * m + 3 + contFuel
    rw [show extra + 19 * (m + 1) + 3 + contFuel = f + 19 by omega]
    have hpref :
        Jvm.runJvmResFast cellStateHooks (f + 19) prog p0 (prog.drop p0)
          ⟨p0, [], locs,
           ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat k))]),
            statics⟩, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 4) prog (p0 + 15)
          ((if isMax then .if_icmpge p0 else .if_icmple p0) :: .iload curSlot :: .istore bestSlot :: .goto p0 :: tail)
          ⟨p0 + 15, [.i32 v.toUInt32, .i32 best.toUInt32], locsMid, jhNext, ()⟩ := by
      conv => lhs; arg 5; rw [hslice, csExtremumLoopInstrs]; dsimp only [List.cons_append, List.nil_append]
      rw [show f + 19 = (f + 18) + 1 from rfl, step_aload_cs cellStateHooks hIt]
      rw [show f + 18 = (f + 17) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step cellStateHooks (stk' := [.i32 1])
        (jh' := ⟨objs.push (.instance "java/util/Iterator" [("arr", .heapRef sArrAddr), ("idx", .i32 (UInt32.ofNat k))]),
                 statics⟩) (hp' := ())
        (by
          rw [cs_step_iter_hasNext cellStateHooks (csHeap_get?_push1_eq _ _ _)
            (by rw [csHeap_get?_push1_lt _ _ _ hsaLt, hsaGet])]
          simp [htn, hklt])]
      rw [show f + 17 = (f + 16) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough cellStateHooks (by decide)]
      rw [show f + 16 = (f + 15) + 1 from rfl, step_aload_cs cellStateHooks hIt]
      rw [show f + 15 = (f + 14) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step cellStateHooks (stk' := [csBoxIntOffset p])
        (jh' := jhNext) (hp' := ())
        (by
          have hltArr : (UInt32.ofNat k).toNat < (Array.mk (cells.map csBoxIntOffset)).size := by
            simp [htn, hklt]
          rw [cs_step_iter_next cellStateHooks (csHeap_get?_push1_eq _ _ _)
            (by rw [csHeap_get?_push1_lt _ _ _ hsaLt, hsaGet]) hltArr]
          simp only [hinc, csJvmHeap_set_push1]
          simp [htn, p, jhNext])]
      -- PC +5: checkcast IntOffset
      rw [show f + 14 = (f + 13) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +6: unbox-impl
      rw [show f + 13 = (f + 12) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +7: lstore tmpL
      rw [show f + 12 = (f + 11) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +8: iconst 0
      rw [show f + 11 = (f + 10) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +9: istore tmpZ
      rw [show f + 10 = (f + 9) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +10: lload tmpL
      rw [show f + 9 = (f + 8) + 1 from rfl]
      rw [cs_fast_step cellStateHooks (stk' := [.i64 p]) rfl (by simp) (by
        have hlt : Jvm.setLocal (Jvm.setLocal locs tmpL (.i64 p)) tmpZ (.i32 0) tmpL = .i64 p := by
          simp [Jvm.setLocal, hdist.2.2.2.2.2.2.2.2.2]
        dsimp only [Jvm.stepInstr]; rw [hlt])]
      -- PC +11: getX-impl / getY-impl
      rw [show f + 8 = (f + 7) + 1 from rfl]
      rw [cs_fast_step cellStateHooks (stk' := [.i32 v.toUInt32]) (by cases isY <;> rfl) (by cases isY <;> simp) (by
        cases isY <;> rfl)]
      -- PC +12: istore curSlot
      rw [show f + 7 = (f + 6) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      -- PC +13: iload bestSlot
      rw [show f + 6 = (f + 5) + 1 from rfl]
      rw [step_iload_cs cellStateHooks (v := best.toUInt32) (by
        simp [Jvm.setLocal, hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hBest])]
      -- PC +14: iload curSlot
      rw [show f + 5 = (f + 4) + 1 from rfl]
      rw [step_iload_cs cellStateHooks (v := v.toUInt32) (by simp [Jvm.setLocal])]
    rw [hpref]
    have hItMid : locsMid itSlot = .heapRef objs.size := by
      simp [locsMid, Jvm.setLocal, hdist.1, hdist.2.1, hdist.2.2.1, hIt]
    have hBestMid : locsMid bestSlot = .i32 best.toUInt32 := by
      simp [locsMid, Jvm.setLocal, hdist.2.2.2.2.1, hdist.2.2.2.2.2.1, hdist.2.2.2.2.2.2.1, hBest]
    have hCurMid : locsMid curSlot = .i32 v.toUInt32 := by
      simp [locsMid, Jvm.setLocal]
    cases isMax
    · -- Min loop (`if_icmple p0`)
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases hcmp : best.toUInt32.toBitVec.sle v.toUInt32.toBitVec
      · -- best > v: update best := v
        have hlt : v < best := (int32_sle_false_iff_lt best v).mp hcmp
        rw [show f + 4 = (f + 3) + 1 from rfl, step_if_icmple_fallthrough hcmp]
        rw [show f + 3 = (f + 2) + 1 from rfl, step_iload_cs cellStateHooks hCurMid]
        rw [show f + 2 = (f + 1) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
        rw [Jvm.runJvmResFast_goto cellStateHooks]
        have hstepEq : csExtremumStep isY false best p = v := by
          simp [csExtremumStep, v, hlt]
        exact ih (k + 1) (by omega) (by omega) v (Jvm.setLocal locsMid bestSlot (.i32 v.toUInt32)) extra
          (by simp [Jvm.setLocal, hdist.2.2.2.1, hItMid])
          (by simp [Jvm.setLocal])
          (fun locs' extra' hB' hP' => by
            apply hcont locs' extra'
            · rw [hdrop, List.foldl_cons, hstepEq]; exact hB'
            · intro s h1 h2 h3 h4
              rw [hP' s h1 h2 h3 h4]
              simp [locsMid, Jvm.setLocal, h1, h2, h3, h4])
      · -- best ≤ v: keep best
        have hge : ¬(v < best) := fun h => by
          have hf := (int32_sle_false_iff_lt best v).mpr h
          rw [hf] at hcmp; cases hcmp
        rw [show f + 4 = (f + 3) + 1 from rfl, step_if_icmple_branch hcmp]
        have hstepEq : csExtremumStep isY false best p = best := by
          simp [csExtremumStep, v, hge]
        rw [show f + 3 = (extra + 3) + 19 * m + 3 + contFuel by omega]
        exact ih (k + 1) (by omega) (by omega) best locsMid (extra + 3) hItMid hBestMid
          (fun locs' extra' hB' hP' => by
            apply hcont locs' extra'
            · rw [hdrop, List.foldl_cons, hstepEq]; exact hB'
            · intro s h1 h2 h3 h4
              rw [hP' s h1 h2 h3 h4]
              simp [locsMid, Jvm.setLocal, h1, h2, h3])
    · -- Max loop (`if_icmpge p0`)
      simp only [↓reduceIte]
      cases hcmp : v.toUInt32.toBitVec.sle best.toUInt32.toBitVec
      · -- v > best: update best := v
        have hlt : best < v := (int32_sle_false_iff_lt v best).mp hcmp
        rw [show f + 4 = (f + 3) + 1 from rfl, step_if_icmpge_fallthrough hcmp]
        rw [show f + 3 = (f + 2) + 1 from rfl, step_iload_cs cellStateHooks hCurMid]
        rw [show f + 2 = (f + 1) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
        rw [Jvm.runJvmResFast_goto cellStateHooks]
        have hstepEq : csExtremumStep isY true best p = v := by
          simp [csExtremumStep, v, hlt]
        exact ih (k + 1) (by omega) (by omega) v (Jvm.setLocal locsMid bestSlot (.i32 v.toUInt32)) extra
          (by simp [Jvm.setLocal, hdist.2.2.2.1, hItMid])
          (by simp [Jvm.setLocal])
          (fun locs' extra' hB' hP' => by
            apply hcont locs' extra'
            · rw [hdrop, List.foldl_cons, hstepEq]; exact hB'
            · intro s h1 h2 h3 h4
              rw [hP' s h1 h2 h3 h4]
              simp [locsMid, Jvm.setLocal, h1, h2, h3, h4])
      · -- v ≤ best: keep best
        have hge : ¬(best < v) := fun h => by
          have hf := (int32_sle_false_iff_lt v best).mpr h
          rw [hf] at hcmp; cases hcmp
        rw [show f + 4 = (f + 3) + 1 from rfl, step_if_icmpge_branch hcmp]
        have hstepEq : csExtremumStep isY true best p = best := by
          simp [csExtremumStep, v, hge]
        rw [show f + 3 = (extra + 3) + 19 * m + 3 + contFuel by omega]
        exact ih (k + 1) (by omega) (by omega) best locsMid (extra + 3) hItMid hBestMid
          (fun locs' extra' hB' hP' => by
            apply hcont locs' extra'
            · rw [hdrop, List.foldl_cons, hstepEq]; exact hB'
            · intro s h1 h2 h3 h4
              rw [hP' s h1 h2 h3 h4]
              simp [locsMid, Jvm.setLocal, h1, h2, h3])

theorem cellState_getBoundingBox_nonEmpty_equiv_extra (p : UInt64) (rest : List UInt64)
    (hlen : (p :: rest).length < 2 ^ 32) (extra : Nat) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk ((p :: rest).map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel (p :: rest)
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks (76 * rest.length + 140 + extra) CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) := by
  dsimp only
  let cells := p :: rest
  let minX := rest.foldl (csExtremumStep false false) (cellOffsetX p)
  let minY := rest.foldl (csExtremumStep true false) (cellOffsetY p)
  let maxX := rest.foldl (csExtremumStep false true) (cellOffsetX p)
  let maxY := rest.foldl (csExtremumStep true true) (cellOffsetY p)
  let objs0 : Array (Jvm.HeapObj CellStateExt) :=
    #[.objArray "java/lang/Object" (Array.mk (cells.map csBoxIntOffset)),
      .instance "java/util/Set" [("arr", .heapRef 0)],
      .instance csImplCls [("aliveCells", .heapRef 1)]]
  let itDone : Jvm.HeapObj CellStateExt :=
    .instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat cells.length))]
  let objs1 := objs0.push itDone
  let objs2 := objs1.push itDone
  let objs3 := objs2.push itDone
  let objs4 := objs3.push itDone
  let rectObj : Jvm.HeapObj CellStateExt :=
    .instance intRectCls
      [("bottom", .i32 (maxY.toUInt32 + 1)), ("right", .i32 (maxX.toUInt32 + 1)),
       ("top", .i32 minY.toUInt32), ("left", .i32 minX.toUInt32)]
  let hFinal : Jvm.JvmHeap CellStateExt := ⟨objs4.push rectObj, []⟩
  let P : Option (CsVal × CsState) → Prop :=
    fun r => ∃ endSt, r = some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal
  have h195 : ∀ (locs : Nat → CsVal) (f : Nat),
      locs 6 = .i32 maxY.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      locs 13 = .i32 (maxX.toUInt32 + 1) →
      P (Jvm.runJvmResFast cellStateHooks (f + 22) CellState_getBoundingBox_prog 195
        (CellState_getBoundingBox_prog.drop 195) ⟨195, [], locs, ⟨objs4, []⟩, ()⟩) := by
    intro locs f hl6 hl11 hl12 hl13
    have hfin :
        Jvm.runJvmResFast cellStateHooks (f + 22) CellState_getBoundingBox_prog 195
          (CellState_getBoundingBox_prog.drop 195) ⟨195, [], locs, ⟨objs4, []⟩, ()⟩ =
        some (.heapRef 7, ⟨215, [.heapRef 7],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs
            14 (.i32 maxY.toUInt32)) 15 (.i32 (maxY.toUInt32 + 1))) 16 (.i32 (maxX.toUInt32 + 1)))
            17 (.i32 minY.toUInt32)) 18 (.i32 minX.toUInt32), hFinal, ()⟩) := by
      conv => lhs; arg 5; whnf
      rw [show f + 22 = (f + 21) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [show f + 21 = (f + 20) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      rw [show f + 20 = (f + 19) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [show f + 19 = (f + 18) + 1 from rfl, step_iload_cs cellStateHooks (v := minY.toUInt32) (by simp [Jvm.setLocal, hl12])]
      rw [show f + 18 = (f + 17) + 1 from rfl, step_iload_cs cellStateHooks (v := maxX.toUInt32 + 1) (by simp [Jvm.setLocal, hl13])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 15 (f + 17)]
      rfl
    exact ⟨_, hfin, rfl⟩
  -- Loop 4 (PC 142 -> 176 -> 195)
  have h142 : ∀ (locs : Nat → CsVal) (f : Nat),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 maxX.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      P (Jvm.runJvmResFast cellStateHooks (f + 19 * rest.length + 55) CellState_getBoundingBox_prog 142
        (CellState_getBoundingBox_prog.drop 142) ⟨142, [], locs, ⟨objs3, []⟩, ()⟩) := by
    intro locs f hl0 hl6 hl11 hl12
    let locs149 := Jvm.setLocal locs 13 (.i32 maxX.toUInt32)
    let locs161 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs149
      1 (.heapRef 1)) 13 (.i32 (maxX.toUInt32 + 1))) 12 (.i32 minY.toUInt32)) 11 (.i32 minX.toUInt32)) 2 (.heapRef 6)
    let locs176 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs161 3 (.i64 p)) 5 (.i32 0)) 6 (.i32 (cellOffsetY p).toUInt32)
    have hstep :
        Jvm.runJvmResFast cellStateHooks (f + 19 * rest.length + 55) CellState_getBoundingBox_prog 142
          (CellState_getBoundingBox_prog.drop 142) ⟨142, [], locs, ⟨objs3, []⟩, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 19 * (cells.length - 1) + 3 + 22) CellState_getBoundingBox_prog 176
          (CellState_getBoundingBox_prog.drop 176)
          ⟨176, [], locs176, ⟨objs3.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
      let g := f + 19 * rest.length + 25
      rw [show f + 19 * rest.length + 55 = g + 30 by omega,
          show f + 19 * (cells.length - 1) + 3 + 22 = g by simp [cells, g]]
      conv => lhs; arg 5; whnf
      rw [show g + 30 = (g + 29) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [show g + 29 = (g + 28) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      rw [show g + 28 = (g + 27) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [show g + 27 = (g + 26) + 1 from rfl, step_iload_cs cellStateHooks (v := minY.toUInt32) (by simp [Jvm.setLocal, hl12])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 3 (g + 26)]
      change Jvm.runJvmResFast cellStateHooks (g + 23) CellState_getBoundingBox_prog 149
        (CellState_getBoundingBox_prog.drop 149)
        ⟨149, [.i32 (maxX.toUInt32 + 1), .i32 minY.toUInt32, .i32 minX.toUInt32], locs149, ⟨objs3, []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 23 = (g + 22) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 2) (by simp [locs149, Jvm.setLocal, hl0])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 11 (g + 22)]
      change Jvm.runJvmResFast cellStateHooks (g + 11) CellState_getBoundingBox_prog 161
        (CellState_getBoundingBox_prog.drop 161)
        ⟨161, [.i32 1], locs161,
         ⟨objs3.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
      rfl
    rw [hstep]
    exact cs_extremum_loop CellState_getBoundingBox_prog 176 2 7 9 10 6 true true
      (CellState_getBoundingBox_prog.drop 195) rfl rfl (by decide)
      objs3 [] 0 cells hlen (by simp [objs3, objs2, objs1, objs0]) rfl
      1 (by simp [cells]) (cellOffsetY p) locs176 f
      (by simp [locs176, locs161, Jvm.setLocal, objs3, objs2, objs1, objs0])
      (by simp [locs176, Jvm.setLocal])
      (fun locs' extra' hB' hP' => by
        apply h195 locs' extra'
        · simpa [cells, maxY] using hB'
        · rw [hP' 11 (by decide) (by decide) (by decide) (by decide)]; simp [locs176, locs161, Jvm.setLocal]
        · rw [hP' 12 (by decide) (by decide) (by decide) (by decide)]; simp [locs176, locs161, Jvm.setLocal]
        · rw [hP' 13 (by decide) (by decide) (by decide) (by decide)]; simp [locs176, locs161, Jvm.setLocal])
  -- Loop 3 (PC 93 -> 123 -> 142)
  have h93 : ∀ (locs : Nat → CsVal) (f : Nat),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 minY.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      P (Jvm.runJvmResFast cellStateHooks (f + 38 * rest.length + 84) CellState_getBoundingBox_prog 93
        (CellState_getBoundingBox_prog.drop 93) ⟨93, [], locs, ⟨objs2, []⟩, ()⟩) := by
    intro locs f hl0 hl6 hl11
    let locs97 := Jvm.setLocal locs 12 (.i32 minY.toUInt32)
    let locs108 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs97
      1 (.heapRef 1)) 12 (.i32 minY.toUInt32)) 11 (.i32 minX.toUInt32)) 2 (.heapRef 5)
    let locs123 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs108 3 (.i64 p)) 5 (.i32 0)) 6 (.i32 (cellOffsetX p).toUInt32)
    have hstep :
        Jvm.runJvmResFast cellStateHooks (f + 38 * rest.length + 84) CellState_getBoundingBox_prog 93
          (CellState_getBoundingBox_prog.drop 93) ⟨93, [], locs, ⟨objs2, []⟩, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 19 * (cells.length - 1) + 3 + (19 * rest.length + 55))
          CellState_getBoundingBox_prog 123 (CellState_getBoundingBox_prog.drop 123)
          ⟨123, [], locs123, ⟨objs2.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
      let g := f + 38 * rest.length + 58
      rw [show f + 38 * rest.length + 84 = g + 26 by omega,
          show f + 19 * (cells.length - 1) + 3 + (19 * rest.length + 55) = g by simp [cells, g]; omega]
      conv => lhs; arg 5; whnf
      rw [show g + 26 = (g + 25) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [show g + 25 = (g + 24) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
      rw [show g + 24 = (g + 23) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (g + 23)]
      change Jvm.runJvmResFast cellStateHooks (g + 22) CellState_getBoundingBox_prog 97
        (CellState_getBoundingBox_prog.drop 97)
        ⟨97, [.i32 minY.toUInt32, .i32 minX.toUInt32], locs97, ⟨objs2, []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 22 = (g + 21) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 2) (by simp [locs97, Jvm.setLocal, hl0])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 21)]
      change Jvm.runJvmResFast cellStateHooks (g + 11) CellState_getBoundingBox_prog 108
        (CellState_getBoundingBox_prog.drop 108)
        ⟨108, [.i32 1], locs108,
         ⟨objs2.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
      rfl
    rw [hstep]
    exact cs_extremum_loop CellState_getBoundingBox_prog 123 2 7 9 10 6 false true
      (CellState_getBoundingBox_prog.drop 142) rfl rfl (by decide)
      objs2 [] 0 cells hlen (by simp [objs2, objs1, objs0]) rfl
      1 (by simp [cells]) (cellOffsetX p) locs123 f
      (by simp [locs123, locs108, Jvm.setLocal, objs2, objs1, objs0])
      (by simp [locs123, Jvm.setLocal])
      (fun locs' extra' hB' hP' => by
        rw [show extra' + (19 * rest.length + 55) = extra' + 19 * rest.length + 55 by omega]
        apply h142 locs' extra'
        · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]; simp [locs123, locs108, locs97, Jvm.setLocal, hl0]
        · simpa [cells, maxX] using hB'
        · rw [hP' 11 (by decide) (by decide) (by decide) (by decide)]; simp [locs123, locs108, Jvm.setLocal]
        · rw [hP' 12 (by decide) (by decide) (by decide) (by decide)]; simp [locs123, locs108, Jvm.setLocal])
  -- Loop 2 (PC 48 -> 74 -> 93)
  have h48 : ∀ (locs : Nat → CsVal) (f : Nat),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 minX.toUInt32 →
      P (Jvm.runJvmResFast cellStateHooks (f + 57 * rest.length + 109) CellState_getBoundingBox_prog 48
        (CellState_getBoundingBox_prog.drop 48) ⟨48, [], locs, ⟨objs1, []⟩, ()⟩) := by
    intro locs f hl0 hl6
    let locs59 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 1 (.heapRef 1)) 11 (.i32 minX.toUInt32)) 2 (.heapRef 4)
    let locs74 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs59 3 (.i64 p)) 5 (.i32 0)) 6 (.i32 (cellOffsetY p).toUInt32)
    have hstep :
        Jvm.runJvmResFast cellStateHooks (f + 57 * rest.length + 109) CellState_getBoundingBox_prog 48
          (CellState_getBoundingBox_prog.drop 48) ⟨48, [], locs, ⟨objs1, []⟩, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 19 * (cells.length - 1) + 3 + (38 * rest.length + 84))
          CellState_getBoundingBox_prog 74 (CellState_getBoundingBox_prog.drop 74)
          ⟨74, [], locs74, ⟨objs1.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
      let g := f + 57 * rest.length + 87
      rw [show f + 57 * rest.length + 109 = g + 22 by omega,
          show f + 19 * (cells.length - 1) + 3 + (38 * rest.length + 84) = g by simp [cells, g]; omega]
      conv => lhs; arg 5; whnf
      rw [show g + 22 = (g + 21) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [show g + 21 = (g + 20) + 1 from rfl, step_aload_cs cellStateHooks hl0]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 9 (g + 20)]
      change Jvm.runJvmResFast cellStateHooks (g + 11) CellState_getBoundingBox_prog 59
        (CellState_getBoundingBox_prog.drop 59)
        ⟨59, [.i32 1], locs59,
         ⟨objs1.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
      rfl
    rw [hstep]
    exact cs_extremum_loop CellState_getBoundingBox_prog 74 2 7 9 10 6 true false
      (CellState_getBoundingBox_prog.drop 93) rfl rfl (by decide)
      objs1 [] 0 cells hlen (by simp [objs1, objs0]) rfl
      1 (by simp [cells]) (cellOffsetY p) locs74 f
      (by simp [locs74, locs59, Jvm.setLocal, objs1, objs0])
      (by simp [locs74, Jvm.setLocal])
      (fun locs' extra' hB' hP' => by
        rw [show extra' + (38 * rest.length + 84) = extra' + 38 * rest.length + 84 by omega]
        apply h93 locs' extra'
        · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]; simp [locs74, locs59, Jvm.setLocal, hl0]
        · simpa [cells, minY] using hB'
        · rw [hP' 11 (by decide) (by decide) (by decide) (by decide)]; simp [locs74, locs59, Jvm.setLocal])
  -- Entry & Loop 1 (PC 0 -> 29 -> 48)
  have hRun : P (Jvm.runJvmResFast cellStateHooks (76 * rest.length + 140 + extra) CellState_getBoundingBox_prog 0
      CellState_getBoundingBox_prog (initCsState [(0, .heapRef 2)] ⟨objs0, []⟩)) := by
    let st0 := initCsState [(0, .heapRef 2)] ⟨objs0, []⟩
    let locs14 := Jvm.setLocal st0.locals 2 (.heapRef 3)
    let locs29 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs14 3 (.i64 p)) 5 (.i32 0)) 6 (.i32 (cellOffsetX p).toUInt32)
    have h0_29 :
        Jvm.runJvmResFast cellStateHooks (76 * rest.length + 140 + extra) CellState_getBoundingBox_prog 0
          CellState_getBoundingBox_prog st0 =
        Jvm.runJvmResFast cellStateHooks ((6 + extra) + 19 * (cells.length - 1) + 3 + (57 * rest.length + 109))
          CellState_getBoundingBox_prog 29 (CellState_getBoundingBox_prog.drop 29)
          ⟨29, [], locs29, ⟨objs0.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
      let g := extra + 76 * rest.length + 118
      rw [show 76 * rest.length + 140 + extra = g + 22 by omega,
          show (6 + extra) + 19 * (cells.length - 1) + 3 + (57 * rest.length + 109) = g by simp [cells, g]; omega]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 3 (g + 22)]
      change Jvm.runJvmResFast cellStateHooks (g + 19) CellState_getBoundingBox_prog 3
        (CellState_getBoundingBox_prog.drop 3) ⟨3, [.i32 0], st0.locals, ⟨objs0, []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 19 = (g + 18) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 7 (g + 18)]
      change Jvm.runJvmResFast cellStateHooks (g + 11) CellState_getBoundingBox_prog 14
        (CellState_getBoundingBox_prog.drop 14)
        ⟨14, [.i32 1], locs14,
         ⟨objs0.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
      rfl
    rw [h0_29]
    exact cs_extremum_loop CellState_getBoundingBox_prog 29 2 7 9 10 6 false false
      (CellState_getBoundingBox_prog.drop 48) rfl rfl (by decide)
      objs0 [] 0 cells hlen (by simp [objs0]) rfl
      1 (by simp [cells]) (cellOffsetX p) locs29 (6 + extra)
      (by simp [locs29, locs14, Jvm.setLocal, objs0])
      (by simp [locs29, Jvm.setLocal])
      (fun locs' extra' hB' hP' => by
        rw [show extra' + (57 * rest.length + 109) = extra' + 57 * rest.length + 109 by omega]
        apply h48 locs' extra'
        · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]
          simp [locs29, locs14, st0, initCsState, Jvm.initJvmState, Jvm.setLocal]
        · simpa [cells, minX] using hB')
  rcases hRun with ⟨endSt, hfast, hjh⟩
  have haddX : (maxX + 1).toUInt32 = maxX.toUInt32 + 1 := by cases maxX; rfl
  have haddY : (maxY + 1).toUInt32 = maxY.toUInt32 + 1 := by cases maxY; rfl
  refine ⟨7, endSt, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks _ _ _ _ rfl hfast, ?_, ?_, ?_, ?_⟩
  · rw [hjh]; rfl
  · rw [hjh]; rfl
  · rw [hjh]
    change some (@Jvm.JvmVal.i32 CellStateExt (maxX.toUInt32 + 1)) = some (@Jvm.JvmVal.i32 CellStateExt (maxX + 1).toUInt32)
    rw [haddX]
  · rw [hjh]
    change some (@Jvm.JvmVal.i32 CellStateExt (maxY.toUInt32 + 1)) = some (@Jvm.JvmVal.i32 CellStateExt (maxY + 1).toUInt32)
    rw [haddY]

theorem cellState_getBoundingBox_nonEmpty_equiv (p : UInt64) (rest : List UInt64)
    (hlen : (p :: rest).length < 2 ^ 32) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk ((p :: rest).map csBoxIntOffset))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel (p :: rest)
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks (76 * rest.length + 140) CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) :=
  cellState_getBoundingBox_nonEmpty_equiv_extra p rest hlen 0

theorem cellState_getBoundingBox_singleton_equiv (p : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[csBoxIntOffset p]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel [p]
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks 150 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) :=
  cellState_getBoundingBox_nonEmpty_equiv_extra p [] (by simp) 10

theorem cellState_getBoundingBox_pair_equiv (p1 p2 : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[csBoxIntOffset p1, csBoxIntOffset p2]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel [p1, p2]
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks 260 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) :=
  cellState_getBoundingBox_nonEmpty_equiv_extra p1 [p2] (by simp) 44

/-- Standalone model of `CellStateKt.equalsModuloOffset` on two non-empty cell lists. -/
def equalsModuloOffsetNonEmptyModel (a0 : UInt64) (as : List UInt64) (b0 : UInt64) (bs : List UInt64) : Bool :=
  if (a0 :: as).length != (b0 :: bs).length then false
  else
    let minXA := as.foldl (fun m p => if cellOffsetX p < m then cellOffsetX p else m) (cellOffsetX a0)
    let minYA := as.foldl (fun m p => if cellOffsetY p < m then cellOffsetY p else m) (cellOffsetY a0)
    let minXB := bs.foldl (fun m p => if cellOffsetX p < m then cellOffsetX p else m) (cellOffsetX b0)
    let minYB := bs.foldl (fun m p => if cellOffsetY p < m then cellOffsetY p else m) (cellOffsetY b0)
    let delta := subCellOffset (packCellOffset minXB minYB) (packCellOffset minXA minYA)
    cellStateEqualsModel (offsetByModel (a0 :: as) delta) (b0 :: bs)

theorem cellStateKt_equalsModuloOffset_nonEmpty_equiv
    (a0 : UInt64) (as : List UInt64) (b0 : UInt64) (bs : List UInt64)
    (hndA : (a0 :: as).Nodup) (hlenA : (a0 :: as).length < 2 ^ 31) (hlenB : (b0 :: bs).length < 2 ^ 31) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk ((a0 :: as).map csBoxIntOffset))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk ((b0 :: bs).map csBoxIntOffset))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks (38 * as.length + 38 * bs.length + 180) CellStateKt_equalsModuloOffset_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) =
      some (.i32 (if equalsModuloOffsetNonEmptyModel a0 as b0 bs then 1 else 0)) := by
  dsimp only
  let a := a0 :: as
  let b := b0 :: bs
  have haLen : a.length < 2 ^ 31 := hlenA
  have hbLen : b.length < 2 ^ 31 := hlenB
  let objs0 : Array (Jvm.HeapObj CellStateExt) :=
    #[.objArray "java/lang/Object" (Array.mk (a.map csBoxIntOffset)),
      .instance "java/util/Set" [("arr", .heapRef 0)],
      .objArray "java/lang/Object" (Array.mk (b.map csBoxIntOffset)),
      .instance "java/util/Set" [("arr", .heapRef 2)],
      .instance csImplCls [("aliveCells", .heapRef 1)],
      .instance csImplCls [("aliveCells", .heapRef 3)]]
  let st0 := initCsState [(0, .heapRef 4), (1, .heapRef 5)] ⟨objs0, []⟩
  have hrun0 :
      Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 180)
        CellStateKt_equalsModuloOffset_prog 0 CellStateKt_equalsModuloOffset_prog st0 =
      Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 168)
        CellStateKt_equalsModuloOffset_prog 12 (CellStateKt_equalsModuloOffset_prog.drop 12)
        ⟨12, [.i32 (UInt32.ofNat b.length), .i32 (UInt32.ofNat a.length)], st0.locals, ⟨objs0, []⟩, ()⟩ := by
    rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 12 (38 * as.length + 38 * bs.length + 180)]
    change Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 168)
      CellStateKt_equalsModuloOffset_prog 12 (CellStateKt_equalsModuloOffset_prog.drop 12)
      ⟨12, [.i32 (UInt32.ofNat (Array.mk (b.map csBoxIntOffset)).size),
            .i32 (UInt32.ofNat (Array.mk (a.map csBoxIntOffset)).size)],
        st0.locals, ⟨objs0, []⟩, ()⟩ = _
    simp
  have hRes : ∃ endSt,
      Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 180)
        CellStateKt_equalsModuloOffset_prog 0 CellStateKt_equalsModuloOffset_prog st0 =
      some (.i32 (if equalsModuloOffsetNonEmptyModel a0 as b0 bs then 1 else 0), endSt) := by
    rw [hrun0]
    by_cases hlenEq : a.length = b.length
    · have huEq : UInt32.ofNat a.length = UInt32.ofNat b.length := congrArg UInt32.ofNat hlenEq
      have htailEq : as.length = bs.length := by simp [a, b] at hlenEq; exact hlenEq
      let minXA := as.foldl (csExtremumStep false false) (cellOffsetX a0)
      let minYA := as.foldl (csExtremumStep true false) (cellOffsetY a0)
      let minXB := bs.foldl (csExtremumStep false false) (cellOffsetX b0)
      let minYB := bs.foldl (csExtremumStep true false) (cellOffsetY b0)
      let minA := packCellOffset minXA minYA
      let minB := packCellOffset minXB minYB
      let delta := subCellOffset minB minA
      have hModEq : equalsModuloOffsetNonEmptyModel a0 as b0 bs =
          cellStateEqualsModel (offsetByModel a delta) b := by
        have hmx : csExtremumStep false false = fun m p => if cellOffsetX p < m then cellOffsetX p else m := rfl
        have hmy : csExtremumStep true false = fun m p => if cellOffsetY p < m then cellOffsetY p else m := rfl
        unfold equalsModuloOffsetNonEmptyModel
        simp [a, b, htailEq, minXA, minYA, minXB, minYB, minA, minB, delta, hmx, hmy]
      rw [hModEq]
      let itADone : Jvm.HeapObj CellStateExt :=
        .instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat a.length))]
      let itBDone : Jvm.HeapObj CellStateExt :=
        .instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 (UInt32.ofNat b.length))]
      let objs1 := objs0.push itADone
      let objs2 := objs1.push itADone
      let objs3 := objs2.push itBDone
      let objs4 := objs3.push itBDone
      let P : Option (CsVal × CsState) → Prop :=
        fun r => ∃ endSt, r = some (.i32 (if cellStateEqualsModel (offsetByModel a delta) b then 1 else 0), endSt)
      -- Finalization (PC 211 -> 240): pack minB, call lifted offsetBy, Intrinsics.areEqual, ireturn
      have h211 : ∀ (locs : Nat → CsVal) (f : Nat),
          locs 0 = .heapRef 4 →
          locs 1 = .heapRef 5 →
          locs 2 = .i64 minA →
          locs 6 = .i32 minXB.toUInt32 →
          locs 12 = .i32 minYB.toUInt32 →
          P (Jvm.runJvmResFast cellStateHooks (f + 34) CellStateKt_equalsModuloOffset_prog 211
            (CellStateKt_equalsModuloOffset_prog.drop 211) ⟨211, [], locs, ⟨objs4, []⟩, ()⟩) := by
        intro locs f hl0 hl1 hl2 hl6 hl12
        let locs216 := Jvm.setLocal (Jvm.setLocal locs 7 (.i32 minYB.toUInt32)) 8 (.i32 0)
        let locs233 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs216
          9 (.i32 minXB.toUInt32)) 10 (.i32 minYB.toUInt32)) 11 (.i32 0)) 4 (.i64 minB)
        have h211_237 :
            Jvm.runJvmResFast cellStateHooks (f + 34) CellStateKt_equalsModuloOffset_prog 211
              (CellStateKt_equalsModuloOffset_prog.drop 211) ⟨211, [], locs, ⟨objs4, []⟩, ()⟩ =
            Jvm.runJvmResFast cellStateHooks (f + 8) CellStateKt_equalsModuloOffset_prog 237
              (CellStateKt_equalsModuloOffset_prog.drop 237)
              ⟨237, [.i64 delta, .heapRef 4], locs233, ⟨objs4, []⟩, ()⟩ := by
          conv => lhs; arg 5; whnf
          rw [show f + 34 = (f + 33) + 1 from rfl, step_iload_cs cellStateHooks hl12]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 4 (f + 33)]
          change Jvm.runJvmResFast cellStateHooks (f + 29) CellStateKt_equalsModuloOffset_prog 216
            (CellStateKt_equalsModuloOffset_prog.drop 216) ⟨216, [], locs216, ⟨objs4, []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show f + 29 = (f + 28) + 1 from rfl, step_iload_cs cellStateHooks (v := minXB.toUInt32) (by simp [locs216, Jvm.setLocal, hl6])]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 14 (f + 28)]
          have hpackB : (UInt64.ofBitVec (minXB.toUInt32.toBitVec.signExtend 64) <<< 32 ||| minYB.toUInt32.toUInt64) = minB := by
            rw [cs_i2l_shl32]; rfl
          change Jvm.runJvmResFast cellStateHooks (f + 12) CellStateKt_equalsModuloOffset_prog 233
            (CellStateKt_equalsModuloOffset_prog.drop 233)
            ⟨233, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs216
              9 (.i32 minXB.toUInt32)) 10 (.i32 minYB.toUInt32)) 11 (.i32 0))
              4 (.i64 (UInt64.ofBitVec (minXB.toUInt32.toBitVec.signExtend 64) <<< 32 ||| minYB.toUInt32.toUInt64)),
              ⟨objs4, []⟩, ()⟩ = _
          rw [hpackB]
          change Jvm.runJvmResFast cellStateHooks (f + 12) CellStateKt_equalsModuloOffset_prog 233
            (CellStateKt_equalsModuloOffset_prog.drop 233) ⟨233, [], locs233, ⟨objs4, []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show f + 12 = (f + 11) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 4) (by simp [locs233, locs216, Jvm.setLocal, hl0])]
          rw [show f + 11 = (f + 10) + 1 from rfl, cs_fast_step cellStateHooks (stk' := [.i64 minB, .heapRef 4])
            (ls' := locs233) (jh' := ⟨objs4, []⟩) rfl (by simp) (by
            dsimp only [Jvm.stepInstr]; simp [locs233, Jvm.setLocal])]
          rw [show f + 10 = (f + 9) + 1 from rfl, cs_fast_step cellStateHooks (stk' := [.i64 minA, .i64 minB, .heapRef 4])
            (ls' := locs233) (jh' := ⟨objs4, []⟩) rfl (by simp) (by
            have hl2' : locs233 2 = .i64 minA := by simp [locs233, locs216, Jvm.setLocal, hl2]
            dsimp only [Jvm.stepInstr]; rw [hl2'])]
          rw [show f + 9 = (f + 8) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
          rfl
        rw [h211_237]
        -- PC 237: invokevirtual CellState.offsetBy--gyyYBs executes lifted CellState_offsetBy_prog!
        have hOffBase : objs4.size = 10 := by simp [objs4, objs3, objs2, objs1, objs0]
        obtain ⟨offEndSt, hOffRun, hOffField, hOffCol, hOffPres⟩ :=
          cellState_offsetBy_onHeap_core (fun _ => 0) (fun _ => #[]) none ⟨objs4, []⟩ 4 1 0 a delta haLen
            (by rw [hOffBase]; omega) (by rw [hOffBase]; omega) (by rw [hOffBase]; omega) rfl rfl rfl (2 * a.length + 9)
        have hOffFuel : 23 * a.length + 31 + (2 * a.length + 9) = 25 * (Array.mk (a.map csBoxIntOffset)).size + 40 := by
          simp; omega
        rw [hOffFuel] at hOffRun
        have hndOff : (offsetByModel a delta).Nodup :=
          nodup_map_inj (fun _ _ h => addCellOffset_inj_left h) a hndA
        rw [arrayDedupBoxed_of_nodup (offsetByModel a delta) hndOff] at hOffCol
        rw [hOffBase] at hOffRun hOffField hOffCol hOffPres
        have hstep237 :
            Jvm.stepInstr cellStateHooks
              (.invokevirtual "com/alexvanyo/composelife/model/CellState" "offsetBy--gyyYBs"
                "(J)Lcom/alexvanyo/composelife/model/CellState;")
              ⟨237, [.i64 delta, .heapRef 4], locs233, ⟨objs4, []⟩, ()⟩ =
            Sum.inl (some ⟨238, [.heapRef 15], locs233, offEndSt.jvmHeap, ()⟩) := by
          dsimp only [Jvm.stepInstr, Jvm.stepInvokeVirtualGeneric, cellStateHooks, mkCellStateHooks,
            mkCellStateCoreHooks, Jvm.JvmVal.asI64?, csGetField?, getCsCol?]
          change (match Jvm.runJvmRes (mkCellStateBaseHooks (fun _ => 0) (fun _ => #[]))
              (25 * (Array.mk (a.map csBoxIntOffset)).size + 40)
              CellState_offsetBy_prog (initCsState [(0, .heapRef 4), (1, .i64 delta)] ⟨objs4, []⟩) with
            | some (res, endSt) =>
              Sum.inl (some ({ pc := 238, stack := [res], locals := locs233, jvmHeap := endSt.jvmHeap, heap := () } : CsState))
            | none => Sum.inr none) = _
          rw [show mkCellStateBaseHooks (fun _ => 0) (fun _ => #[]) =
              mkCellStateCoreHooks (fun _ => 0) (fun _ => #[]) none from rfl, hOffRun]
        dsimp only [P]
        have hfin :
            Jvm.runJvmResFast cellStateHooks (f + 8) CellStateKt_equalsModuloOffset_prog 237
              (CellStateKt_equalsModuloOffset_prog.drop 237)
              ⟨237, [.i64 delta, .heapRef 4], locs233, ⟨objs4, []⟩, ()⟩ =
            some (.i32 (if cellStateEqualsModel (offsetByModel a delta) b then 1 else 0),
              ⟨240, [.i32 (if cellStateEqualsModel (offsetByModel a delta) b then 1 else 0)],
               locs233, offEndSt.jvmHeap, ()⟩) := by
          conv => lhs; arg 5; whnf
          rw [show f + 8 = (f + 7) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) hstep237]
          -- PC 238: aload 1
          rw [show f + 7 = (f + 6) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 5) (by simp [locs233, locs216, Jvm.setLocal, hl1])]
          -- PC 239: Intrinsics.areEqual
          have hC2Field : csGetField? offEndSt.jvmHeap 5 csCls "aliveCells" = some (.heapRef 3) := by
            unfold csGetField?; rw [hOffPres 5 (by decide)]; rfl
          have hS2Col : getCsCol? offEndSt.jvmHeap 3 = some (Array.mk (b.map csBoxIntOffset)) := by
            unfold getCsCol? csGetField?
            rw [hOffPres 3 (by decide)]
            change (match some (@Jvm.JvmVal.heapRef CellStateExt 2) with
              | some (.heapRef arrAddr) =>
                match offEndSt.jvmHeap.get? arrAddr with
                | some (.objArray _ elems) => some elems
                | _ => none
              | _ => none) = _
            dsimp only
            rw [hOffPres 2 (by decide)]; rfl
          have hC1Field : csGetField? offEndSt.jvmHeap 15 csCls "aliveCells" = some (.heapRef 14) := by
            unfold csGetField? at hOffField ⊢
            cases hget : offEndSt.jvmHeap.get? 15 with
            | none => rw [hget] at hOffField; cases hOffField
            | some obj =>
              rw [hget] at hOffField
              cases obj with
              | «instance» cls fs =>
                simp only [Jvm.HeapObj.getField?, csIsSubtype, csCls, csImplCls] at hOffField ⊢
                simp at hOffField ⊢
                exact ⟨Or.inr hOffField.1, hOffField.2⟩
              | _ => cases hOffField
          have hstep239 :
              Jvm.stepInstr cellStateHooks
                (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
                ⟨239, [.heapRef 5, .heapRef 15], locs233, offEndSt.jvmHeap, ()⟩ =
              Sum.inl (some ⟨240, [.i32 (if cellStateEqualsModel (offsetByModel a delta) b then 1 else 0)],
                locs233, offEndSt.jvmHeap, ()⟩) := by
            have h1 : Jvm.stepInstr cellStateHooks
                (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
                ⟨239, [.heapRef 5, .heapRef 15], locs233, offEndSt.jvmHeap, ()⟩ =
              if ((@Jvm.JvmVal.heapRef CellStateExt 15).equalsModeled offEndSt.jvmHeap (fun e => cellStateHooks.beqExt e e) &&
                  (@Jvm.JvmVal.heapRef CellStateExt 5).equalsModeled offEndSt.jvmHeap (fun e => cellStateHooks.beqExt e e)) = true then
                Sum.inl (some (Jvm.JvmState.mk 240
                  [.bool (Jvm.JvmVal.beqVal cellStateHooks.beqExt (.heapRef 15) (.heapRef 5))]
                  locs233 offEndSt.jvmHeap ()))
              else cellStateHooks.stepInvokeStatic ⟨239, [.heapRef 5, .heapRef 15], locs233, offEndSt.jvmHeap, ()⟩
                "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" := rfl
            have hmod5 : (@Jvm.JvmVal.heapRef CellStateExt 5).equalsModeled offEndSt.jvmHeap
                (fun e => cellStateHooks.beqExt e e) = false := by
              simp only [Jvm.JvmVal.equalsModeled, hOffPres 5 (by decide)]
              rfl
            rw [h1, hmod5, Bool.and_false]
            simp only [Bool.false_eq_true, ↓reduceIte]
            change (match csGetField? offEndSt.jvmHeap 15 csCls "aliveCells",
                csGetField? offEndSt.jvmHeap 5 csCls "aliveCells" with
              | some (.heapRef s1), some (.heapRef s2) =>
                match getCsCol? offEndSt.jvmHeap s1, getCsCol? offEndSt.jvmHeap s2 with
                | some xs, some ys =>
                  match arrayContainsAll? offEndSt.jvmHeap xs ys with
                  | some ok =>
                    let eq := xs.size == ys.size && ok
                    Sum.inl (some (Jvm.JvmState.mk 240 [.i32 (if eq then 1 else 0)] locs233 offEndSt.jvmHeap ()))
                  | none => Sum.inr none
                | _, _ => Sum.inr none
              | _, _ => Sum.inr none) = _
            rw [hC1Field, hC2Field]
            dsimp only
            rw [hOffCol, hS2Col]
            dsimp only
            rw [arrayContainsAll?_map_boxIntOffset]
            simp [cellStateEqualsModel]
          rw [show f + 6 = (f + 5) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) hstep239]
          rfl
        exact ⟨_, hfin⟩
      -- Loop 4 (PC 168 -> 192 -> 211): b.minY
      have h168 : ∀ (locs : Nat → CsVal) (f : Nat),
          locs 0 = .heapRef 4 →
          locs 1 = .heapRef 5 →
          locs 2 = .i64 minA →
          locs 11 = .i32 minXB.toUInt32 →
          P (Jvm.runJvmResFast cellStateHooks (f + 19 * bs.length + 57) CellStateKt_equalsModuloOffset_prog 168
            (CellStateKt_equalsModuloOffset_prog.drop 168) ⟨168, [], locs, ⟨objs3, []⟩, ()⟩) := by
        intro locs f hl0 hl1 hl2 hl11
        let locs177 := Jvm.setLocal (Jvm.setLocal locs 6 (.i32 minXB.toUInt32)) 8 (.heapRef 9)
        let locs192 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs177 9 (.i64 b0)) 11 (.i32 0)) 12 (.i32 (cellOffsetY b0).toUInt32)
        have hstep :
            Jvm.runJvmResFast cellStateHooks (f + 19 * bs.length + 57) CellStateKt_equalsModuloOffset_prog 168
              (CellStateKt_equalsModuloOffset_prog.drop 168) ⟨168, [], locs, ⟨objs3, []⟩, ()⟩ =
            Jvm.runJvmResFast cellStateHooks (f + 19 * (b.length - 1) + 3 + 34)
              CellStateKt_equalsModuloOffset_prog 192 (CellStateKt_equalsModuloOffset_prog.drop 192)
              ⟨192, [], locs192, ⟨objs3.push (.instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
          let g := f + 19 * bs.length + 37
          rw [show f + 19 * bs.length + 57 = g + 20 by omega,
              show f + 19 * (b.length - 1) + 3 + 34 = g by simp [b, g]]
          conv => lhs; arg 5; whnf
          rw [show g + 20 = (g + 19) + 1 from rfl, step_iload_cs cellStateHooks hl11]
          rw [show g + 19 = (g + 18) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
          rw [show g + 18 = (g + 17) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 5) (by simp [Jvm.setLocal, hl1])]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 6 (g + 17)]
          change Jvm.runJvmResFast cellStateHooks (g + 11) CellStateKt_equalsModuloOffset_prog 177
            (CellStateKt_equalsModuloOffset_prog.drop 177)
            ⟨177, [.i32 1], locs177,
             ⟨objs3.push (.instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 0)]), []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
          rfl
        rw [hstep]
        exact cs_extremum_loop CellStateKt_equalsModuloOffset_prog 192 8 13 15 16 12 true false
          (CellStateKt_equalsModuloOffset_prog.drop 211) rfl rfl (by decide)
          objs3 [] 2 b (by omega) (by simp [objs3, objs2, objs1, objs0]) rfl
          1 (by simp [b]) (cellOffsetY b0) locs192 f
          (by simp [locs192, locs177, Jvm.setLocal, objs3, objs2, objs1, objs0])
          (by simp [locs192, Jvm.setLocal])
          (fun locs' extra' hB' hP' => by
            apply h211 locs' extra'
            · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]; simp [locs192, locs177, Jvm.setLocal, hl0]
            · rw [hP' 1 (by decide) (by decide) (by decide) (by decide)]; simp [locs192, locs177, Jvm.setLocal, hl1]
            · rw [hP' 2 (by decide) (by decide) (by decide) (by decide)]; simp [locs192, locs177, Jvm.setLocal, hl2]
            · rw [hP' 6 (by decide) (by decide) (by decide) (by decide)]; simp [locs192, locs177, Jvm.setLocal]
            · simpa [b, minYB] using hB')
      -- Loop 3 (PC 105 -> 149 -> 168): pack minA, b.minX
      have h105 : ∀ (locs : Nat → CsVal) (f : Nat),
          locs 0 = .heapRef 4 →
          locs 1 = .heapRef 5 →
          locs 4 = .i32 minXA.toUInt32 →
          locs 10 = .i32 minYA.toUInt32 →
          P (Jvm.runJvmResFast cellStateHooks (f + 38 * bs.length + 100) CellStateKt_equalsModuloOffset_prog 105
            (CellStateKt_equalsModuloOffset_prog.drop 105) ⟨105, [], locs, ⟨objs2, []⟩, ()⟩) := by
        intro locs f hl0 hl1 hl4 hl10
        let locs110 := Jvm.setLocal (Jvm.setLocal locs 5 (.i32 minYA.toUInt32)) 6 (.i32 0)
        let locs127 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs110
          7 (.i32 minXA.toUInt32)) 8 (.i32 minYA.toUInt32)) 9 (.i32 0)) 2 (.i64 minA)
        let locs134 := Jvm.setLocal locs127 7 (.heapRef 8)
        let locs149 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs134 8 (.i64 b0)) 10 (.i32 0)) 11 (.i32 (cellOffsetX b0).toUInt32)
        have hstep :
            Jvm.runJvmResFast cellStateHooks (f + 38 * bs.length + 100) CellStateKt_equalsModuloOffset_prog 105
              (CellStateKt_equalsModuloOffset_prog.drop 105) ⟨105, [], locs, ⟨objs2, []⟩, ()⟩ =
            Jvm.runJvmResFast cellStateHooks (f + 19 * (b.length - 1) + 3 + (19 * bs.length + 57))
              CellStateKt_equalsModuloOffset_prog 149 (CellStateKt_equalsModuloOffset_prog.drop 149)
              ⟨149, [], locs149, ⟨objs2.push (.instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
          let g := f + 38 * bs.length + 60
          rw [show f + 38 * bs.length + 100 = g + 40 by omega,
              show f + 19 * (b.length - 1) + 3 + (19 * bs.length + 57) = g by simp [b, g]; omega]
          conv => lhs; arg 5; whnf
          rw [show g + 40 = (g + 39) + 1 from rfl, step_iload_cs cellStateHooks hl10]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 4 (g + 39)]
          change Jvm.runJvmResFast cellStateHooks (g + 35) CellStateKt_equalsModuloOffset_prog 110
            (CellStateKt_equalsModuloOffset_prog.drop 110) ⟨110, [], locs110, ⟨objs2, []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show g + 35 = (g + 34) + 1 from rfl, step_iload_cs cellStateHooks (v := minXA.toUInt32) (by simp [locs110, Jvm.setLocal, hl4])]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 14 (g + 34)]
          have hpackA : (UInt64.ofBitVec (minXA.toUInt32.toBitVec.signExtend 64) <<< 32 ||| minYA.toUInt32.toUInt64) = minA := by
            rw [cs_i2l_shl32]; rfl
          change Jvm.runJvmResFast cellStateHooks (g + 18) CellStateKt_equalsModuloOffset_prog 127
            (CellStateKt_equalsModuloOffset_prog.drop 127)
            ⟨127, [], Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs110
              7 (.i32 minXA.toUInt32)) 8 (.i32 minYA.toUInt32)) 9 (.i32 0))
              2 (.i64 (UInt64.ofBitVec (minXA.toUInt32.toBitVec.signExtend 64) <<< 32 ||| minYA.toUInt32.toUInt64)),
              ⟨objs2, []⟩, ()⟩ = _
          rw [hpackA]
          change Jvm.runJvmResFast cellStateHooks (g + 18) CellStateKt_equalsModuloOffset_prog 127
            (CellStateKt_equalsModuloOffset_prog.drop 127) ⟨127, [], locs127, ⟨objs2, []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show g + 18 = (g + 17) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 5) (by simp [locs127, locs110, Jvm.setLocal, hl1])]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 6 (g + 17)]
          change Jvm.runJvmResFast cellStateHooks (g + 11) CellStateKt_equalsModuloOffset_prog 134
            (CellStateKt_equalsModuloOffset_prog.drop 134)
            ⟨134, [.i32 1], locs134,
             ⟨objs2.push (.instance "java/util/Iterator" [("arr", .heapRef 2), ("idx", .i32 0)]), []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
          rfl
        rw [hstep]
        exact cs_extremum_loop CellStateKt_equalsModuloOffset_prog 149 7 12 14 15 11 false false
          (CellStateKt_equalsModuloOffset_prog.drop 168) rfl rfl (by decide)
          objs2 [] 2 b (by omega) (by simp [objs2, objs1, objs0]) rfl
          1 (by simp [b]) (cellOffsetX b0) locs149 f
          (by simp [locs149, locs134, Jvm.setLocal, objs2, objs1, objs0])
          (by simp [locs149, Jvm.setLocal])
          (fun locs' extra' hB' hP' => by
            rw [show extra' + (19 * bs.length + 57) = extra' + 19 * bs.length + 57 by omega]
            apply h168 locs' extra'
            · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]; simp [locs149, locs134, locs127, locs110, Jvm.setLocal, hl0]
            · rw [hP' 1 (by decide) (by decide) (by decide) (by decide)]; simp [locs149, locs134, locs127, locs110, Jvm.setLocal, hl1]
            · rw [hP' 2 (by decide) (by decide) (by decide) (by decide)]; simp [locs149, locs134, locs127, Jvm.setLocal]
            · simpa [b, minXB] using hB')
      -- Loop 2 (PC 62 -> 86 -> 105): a.minY
      have h62 : ∀ (locs : Nat → CsVal) (f : Nat),
          locs 0 = .heapRef 4 →
          locs 1 = .heapRef 5 →
          locs 9 = .i32 minXA.toUInt32 →
          P (Jvm.runJvmResFast cellStateHooks (f + 19 * as.length + 38 * bs.length + 123) CellStateKt_equalsModuloOffset_prog 62
            (CellStateKt_equalsModuloOffset_prog.drop 62) ⟨62, [], locs, ⟨objs1, []⟩, ()⟩) := by
        intro locs f hl0 hl1 hl9
        let locs71 := Jvm.setLocal (Jvm.setLocal locs 4 (.i32 minXA.toUInt32)) 6 (.heapRef 7)
        let locs86 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs71 7 (.i64 a0)) 9 (.i32 0)) 10 (.i32 (cellOffsetY a0).toUInt32)
        have hstep :
            Jvm.runJvmResFast cellStateHooks (f + 19 * as.length + 38 * bs.length + 123) CellStateKt_equalsModuloOffset_prog 62
              (CellStateKt_equalsModuloOffset_prog.drop 62) ⟨62, [], locs, ⟨objs1, []⟩, ()⟩ =
            Jvm.runJvmResFast cellStateHooks (f + 19 * (a.length - 1) + 3 + (38 * bs.length + 100))
              CellStateKt_equalsModuloOffset_prog 86 (CellStateKt_equalsModuloOffset_prog.drop 86)
              ⟨86, [], locs86, ⟨objs1.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
          let g := f + 19 * as.length + 38 * bs.length + 103
          rw [show f + 19 * as.length + 38 * bs.length + 123 = g + 20 by omega,
              show f + 19 * (a.length - 1) + 3 + (38 * bs.length + 100) = g by simp [a, g]; omega]
          conv => lhs; arg 5; whnf
          rw [show g + 20 = (g + 19) + 1 from rfl, step_iload_cs cellStateHooks hl9]
          rw [show g + 19 = (g + 18) + 1 from rfl, cs_fast_step cellStateHooks rfl (by simp) rfl]
          rw [show g + 18 = (g + 17) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 4) (by simp [Jvm.setLocal, hl0])]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 6 (g + 17)]
          change Jvm.runJvmResFast cellStateHooks (g + 11) CellStateKt_equalsModuloOffset_prog 71
            (CellStateKt_equalsModuloOffset_prog.drop 71)
            ⟨71, [.i32 1], locs71,
             ⟨objs1.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
          conv => lhs; arg 5; whnf
          rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
          rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
          rfl
        rw [hstep]
        exact cs_extremum_loop CellStateKt_equalsModuloOffset_prog 86 6 11 13 14 10 true false
          (CellStateKt_equalsModuloOffset_prog.drop 105) rfl rfl (by decide)
          objs1 [] 0 a (by omega) (by simp [objs1, objs0]) rfl
          1 (by simp [a]) (cellOffsetY a0) locs86 f
          (by simp [locs86, locs71, Jvm.setLocal, objs1, objs0])
          (by simp [locs86, Jvm.setLocal])
          (fun locs' extra' hB' hP' => by
            rw [show extra' + (38 * bs.length + 100) = extra' + 38 * bs.length + 100 by omega]
            apply h105 locs' extra'
            · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]; simp [locs86, locs71, Jvm.setLocal, hl0]
            · rw [hP' 1 (by decide) (by decide) (by decide) (by decide)]; simp [locs86, locs71, Jvm.setLocal, hl1]
            · rw [hP' 4 (by decide) (by decide) (by decide) (by decide)]; simp [locs86, locs71, Jvm.setLocal]
            · simpa [a, minYA] using hB')
      -- Loop 1 (PC 12 -> 43 -> 62): a.minX
      let locs28 := Jvm.setLocal st0.locals 5 (.heapRef 6)
      let locs43 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs28 6 (.i64 a0)) 8 (.i32 0)) 9 (.i32 (cellOffsetX a0).toUInt32)
      have h12_43 :
          Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 168)
            CellStateKt_equalsModuloOffset_prog 12 (CellStateKt_equalsModuloOffset_prog.drop 12)
            ⟨12, [.i32 (UInt32.ofNat b.length), .i32 (UInt32.ofNat a.length)], st0.locals, ⟨objs0, []⟩, ()⟩ =
          Jvm.runJvmResFast cellStateHooks (19 + 19 * (a.length - 1) + 3 + (19 * as.length + 38 * bs.length + 123))
            CellStateKt_equalsModuloOffset_prog 43 (CellStateKt_equalsModuloOffset_prog.drop 43)
            ⟨43, [], locs43, ⟨objs0.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 (UInt32.ofNat 1))]), []⟩, ()⟩ := by
        let g := 38 * as.length + 38 * bs.length + 145
        rw [show 38 * as.length + 38 * bs.length + 168 = g + 23 by omega,
            show 19 + 19 * (a.length - 1) + 3 + (19 * as.length + 38 * bs.length + 123) = g by simp [a, g]; omega]
        conv => lhs; arg 5; whnf
        rw [show g + 23 = (g + 22) + 1 from rfl, Jvm.runJvmResFast_if_icmpeq_branch cellStateHooks huEq]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 3 (g + 22)]
        change Jvm.runJvmResFast cellStateHooks (g + 19) CellStateKt_equalsModuloOffset_prog 18
          (CellStateKt_equalsModuloOffset_prog.drop 18) ⟨18, [.i32 0], st0.locals, ⟨objs0, []⟩, ()⟩ = _
        conv => lhs; arg 5; whnf
        rw [show g + 19 = (g + 18) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 7 (g + 18)]
        change Jvm.runJvmResFast cellStateHooks (g + 11) CellStateKt_equalsModuloOffset_prog 28
          (CellStateKt_equalsModuloOffset_prog.drop 28)
          ⟨28, [.i32 1], locs28,
           ⟨objs0.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 0)]), []⟩, ()⟩ = _
        conv => lhs; arg 5; whnf
        rw [show g + 11 = (g + 10) + 1 from rfl, Jvm.runJvmResFast_ifne_branch cellStateHooks (by decide)]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 10 (g + 10)]
        rfl
      rw [h12_43]
      exact cs_extremum_loop CellStateKt_equalsModuloOffset_prog 43 5 10 12 13 9 false false
        (CellStateKt_equalsModuloOffset_prog.drop 62) rfl rfl (by decide)
        objs0 [] 0 a (by omega) (by simp [objs0]) rfl
        1 (by simp [a]) (cellOffsetX a0) locs43 19
        (by simp [locs43, locs28, Jvm.setLocal, objs0])
        (by simp [locs43, Jvm.setLocal])
        (fun locs' extra' hB' hP' => by
          rw [show extra' + (19 * as.length + 38 * bs.length + 123) = extra' + 19 * as.length + 38 * bs.length + 123 by omega]
          apply h62 locs' extra'
          · rw [hP' 0 (by decide) (by decide) (by decide) (by decide)]
            simp [locs43, locs28, st0, initCsState, Jvm.initJvmState, Jvm.setLocal]
          · rw [hP' 1 (by decide) (by decide) (by decide) (by decide)]
            simp [locs43, locs28, st0, initCsState, Jvm.initJvmState, Jvm.setLocal]
          · simpa [a, minXA] using hB')
    · -- a.length ≠ b.length: returns 0 at PC 12..14 -> 240
      have huNe : UInt32.ofNat a.length ≠ UInt32.ofNat b.length := by
        intro heq
        have ht := congrArg UInt32.toNat heq
        have ha' : (UInt32.ofNat a.length).toNat = a.length :=
          UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)
        have hb' : (UInt32.ofNat b.length).toNat = b.length :=
          UInt32.toNat_ofNat_of_lt' (by simp only [UInt32.size]; omega)
        rw [ha', hb'] at ht
        exact hlenEq ht
      have hModFalse : equalsModuloOffsetNonEmptyModel a0 as b0 bs = false := by
        have hneTail : as.length ≠ bs.length := by simp [a, b] at hlenEq; exact hlenEq
        unfold equalsModuloOffsetNonEmptyModel
        simp [hneTail]
      rw [hModFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hneRun :
          Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 168)
            CellStateKt_equalsModuloOffset_prog 12 (CellStateKt_equalsModuloOffset_prog.drop 12)
            ⟨12, [.i32 (UInt32.ofNat b.length), .i32 (UInt32.ofNat a.length)], st0.locals, ⟨objs0, []⟩, ()⟩ =
          some (.i32 0, ⟨240, [.i32 0], st0.locals, ⟨objs0, []⟩, ()⟩) := by
        conv => lhs; arg 5; whnf
        rw [show 38 * as.length + 38 * bs.length + 168 = (38 * as.length + 38 * bs.length + 167) + 1 by omega]
        rw [Jvm.runJvmResFast_if_icmpeq_fallthrough cellStateHooks huNe]
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (38 * as.length + 38 * bs.length + 167)]
        change Jvm.runJvmResFast cellStateHooks (38 * as.length + 38 * bs.length + 166)
          CellStateKt_equalsModuloOffset_prog 14 (CellStateKt_equalsModuloOffset_prog.drop 14)
          ⟨14, [.i32 0], st0.locals, ⟨objs0, []⟩, ()⟩ = _
        conv => lhs; arg 5; whnf
        rw [show 38 * as.length + 38 * bs.length + 166 = (38 * as.length + 38 * bs.length + 165) + 1 by omega]
        rw [Jvm.runJvmResFast_goto cellStateHooks]
        rfl
      exact ⟨_, hneRun⟩
  rcases hRes with ⟨endSt, hfast⟩
  rw [Jvm.runJvm_eq_runJvmRes cellStateHooks (csHooks_iteZ _ _) (csHooks_iteNZ _ _)]
  change (Jvm.runJvmRes cellStateHooks (38 * as.length + 38 * bs.length + 180)
      CellStateKt_equalsModuloOffset_prog st0).map Prod.fst = _
  rw [Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks _ _ _ _ rfl hfast]
  rfl

end Algorithm.KotlinJvmVerification

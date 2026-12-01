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

private abbrev CsVal := Jvm.JvmVal Empty
private abbrev CsState := Jvm.JvmState Empty Unit

private def initCsState (slots : List (Nat × CsVal)) (jh : Jvm.JvmHeap Empty := {}) : CsState :=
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

private def csHasInstanceType (h : Jvm.JvmHeap Empty) (addr : Nat) (cls : String) : Bool :=
  match h.get? addr with
  | some (.instance objCls _) => objCls == cls || csIsSubtype objCls cls
  | _ => false

def csGetField? (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) : Option CsVal :=
  match h.get? addr with
  | some obj => obj.getField? csIsSubtype cls field
  | none => none

private def csSetHeapAt (h : Jvm.JvmHeap Empty) (addr : Nat) (obj : Jvm.HeapObj Empty) : Jvm.JvmHeap Empty :=
  { h with objects := Array.mk (h.objects.toList.set addr obj) }

private def csSetField (h : Jvm.JvmHeap Empty) (addr : Nat) (cls field : String) (v : CsVal) : Jvm.JvmHeap Empty :=
  match h.get? addr with
  | some obj =>
    match obj.setField csIsSubtype cls field v with
    | some obj' => csSetHeapAt h addr obj'
    | none => h
  | none => h

def allocCsCol (h : Jvm.JvmHeap Empty) (cls : String) (elems : Array CsVal) : Nat × Jvm.JvmHeap Empty :=
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" elems)
  h1.alloc (.instance cls [("arr", .heapRef arrAddr)])

def getCsCol? (h : Jvm.JvmHeap Empty) (colAddr : Nat) : Option (Array CsVal) :=
  match csGetField? h colAddr "java/lang/Object" "arr" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

private def setCsCol (h : Jvm.JvmHeap Empty) (colAddr : Nat) (elems : Array CsVal) : Jvm.JvmHeap Empty :=
  match csGetField? h colAddr "java/lang/Object" "arr" with
  | some (.heapRef arrAddr) => csSetHeapAt h arrAddr (.objArray "java/lang/Object" elems)
  | _ => h

private def csValEq : CsVal → CsVal → Bool
  | .boxedLong a, .boxedLong b => a == b
  | .i64 a, .i64 b => a == b
  | .i32 a, .i32 b => a == b
  | .str a, .str b => a == b
  | .heapRef a, .heapRef b => a == b
  | _, _ => false

private def arrayContainsVal (arr : Array CsVal) (v : CsVal) : Bool :=
  arr.toList.any (csValEq · v)

private def arrayUnionVals (a b : Array CsVal) : Array CsVal :=
  Array.mk (b.toList.foldl (fun acc x => if acc.any (csValEq · x) then acc else acc ++ [x]) a.toList)

private def arraySubVals (a b : Array CsVal) : Array CsVal :=
  Array.mk (a.toList.filter (fun x => !b.toList.any (csValEq · x)))

private def arrayContainsAll (a b : Array CsVal) : Bool :=
  b.toList.all (fun x => a.toList.any (csValEq · x))

private def arrayDedupVals (a : Array CsVal) : Array CsVal :=
  Array.mk (a.toList.foldl (fun acc x => if acc.any (csValEq · x) then acc else acc ++ [x]) [])

/-- Format a Compose `IntOffset` (`UInt64`) as `"(x, y)"`, matching `IntOffset.toString()`. -/
def formatCellOffset (p : UInt64) : String :=
  "(" ++ Jvm.i32ToDecimalString (cellOffsetX p).toUInt32 ++ ", " ++
    Jvm.i32ToDecimalString (cellOffsetY p).toUInt32 ++ ")"

private def formatCsVal : CsVal → Option String
  | .boxedLong p => some (formatCellOffset p)
  | .str s => some s
  | .null => some "null"
  | .i32 n | .boxedInt n => some (Jvm.i32ToDecimalString n)
  | .i64 n => some (Jvm.i64ToDecimalString n)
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
  | .boxedLong _ =>
    if cls == "androidx/compose/ui/unit/IntOffset" || cls == "java/lang/Long" ||
       cls == "java/lang/Number" || cls == "java/lang/Object" ||
       cls == "java/io/Serializable" || cls == "java/lang/Comparable" then some v else none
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
  | _ => if cls == "java/lang/Object" then some v else none

/-- Hooks for `CellState`, `CellStateKt`, and `CellStateImpl`. -/
def mkCellStateHooks
    (hashCodeFn : CsVal → UInt32 := fun _ => 0)
    (windowPointsFn : CsVal → Array UInt64 := fun _ => #[]) :
    Jvm.JvmHooks Empty Unit where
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
    | "androidx/compose/ui/unit/IntOffset", .boxedLong _ => true
    | "kotlin/Pair", .pair _ _ => true
    | "java/lang/String", .str _ => true
    | "java/lang/Object", .boxedLong _
    | "java/lang/Object", .pair _ _
    | "java/lang/Object", .str _
    | "java/lang/Object", .boxedInt _
    | "java/lang/Object", .boxedBool _ => true
    | _, _ => false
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
        setRef :: .heapRef addr :: rest =>
      if csHasInstanceType st.jvmHeap addr csImplCls && !setRef.isNull then
        let h' := csSetField st.jvmHeap addr csImplCls "aliveCells" setRef
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      else .inr none
    | "java/util/ArrayList", "<init>", "(I)V", cap :: .heapRef addr :: rest =>
      if cap.asI32?.isSome && csHasInstanceType st.jvmHeap addr "java/util/ArrayList" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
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
      match delta.asI64?, csGetField? st.jvmHeap addr csCls "aliveCells" with
      | some vd, some (.heapRef setAddr) =>
        match getCsCol? st.jvmHeap setAddr with
        | some elems =>
          let shifted := elems.map fun x => match x with
            | .boxedLong v => .boxedLong (addCellOffset v vd)
            | other => other
          let (newSet, h1) := allocCsCol st.jvmHeap "java/util/Set" (arrayDedupVals shifted)
          let (newCs, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef newSet)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef newCs :: rest, jvmHeap := h2 })
        | none => .inr none
      | _, _ => .inr none
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/unit/IntRect$Companion", "getZero", "()Landroidx/compose/ui/unit/IntRect;",
        .allocRef "androidx/compose/ui/unit/IntRect$Companion" :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance intRectCls
        [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/lang/Object", "hashCode", "()I", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (hashCodeFn v) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/util/Set", "isEmpty", "()Z", .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems.isEmpty then 1 else 0) :: rest })
      | none => .inr none
    | "java/util/Set", "size", "()I", .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | none => .inr none
    | "java/util/Set", "contains", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if arrayContainsVal elems elem then 1 else 0) :: rest })
      | none => .inr none
    | "java/util/Set", "containsAll", "(Ljava/util/Collection;)Z",
        .heapRef otherAddr :: .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr, getCsCol? st.jvmHeap otherAddr with
      | some a, some b =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if arrayContainsAll a b then 1 else 0) :: rest })
      | _, _ => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef addr :: rest =>
      match getCsCol? st.jvmHeap addr with
      | some elems =>
        let h' := setCsCol st.jvmHeap addr (Array.mk (elems.toList ++ [elem]))
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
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
      | some p => .inl (some { st with pc := st.pc + 1, stack := .boxedLong p :: rest })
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
          (Array.mk ((windowPointsFn (.heapRef winAddr)).toList.map Jvm.JvmVal.boxedLong))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      else .inr none
    | "kotlin/collections/SetsKt", "emptySet", "()Ljava/util/Set;", rest =>
      let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" #[]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "kotlin/collections/SetsKt", "plus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        elem :: .heapRef setAddr :: rest =>
      match getCsCol? st.jvmHeap setAddr with
      | some elems =>
        let next := if arrayContainsVal elems elem then elems else Array.mk (elems.toList ++ [elem])
        let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" next
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "kotlin/collections/SetsKt", "minus", "(Ljava/util/Set;Ljava/lang/Object;)Ljava/util/Set;",
        elem :: .heapRef setAddr :: rest =>
      match getCsCol? st.jvmHeap setAddr with
      | some elems =>
        let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" (Array.mk (elems.toList.filter (fun x => !csValEq x elem)))
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "union", "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef bAddr :: .heapRef aAddr :: rest =>
      match getCsCol? st.jvmHeap aAddr, getCsCol? st.jvmHeap bAddr with
      | some a, some b =>
        let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" (arrayUnionVals a b)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | "kotlin/collections/CollectionsKt", "subtract", "(Ljava/lang/Iterable;Ljava/lang/Iterable;)Ljava/util/Set;",
        .heapRef bAddr :: .heapRef aAddr :: rest =>
      match getCsCol? st.jvmHeap aAddr, getCsCol? st.jvmHeap bAddr with
      | some a, some b =>
        let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" (arraySubVals a b)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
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
        let (addr, h') := allocCsCol st.jvmHeap "java/util/Set" (arrayDedupVals elems)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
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
          let eq := elemsA.size == elemsB.size && arrayContainsAll elemsA elemsB
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
        | _, _ => .inr none
      | _, _ => .inr none
    | _, _, _, _ => .inr none

abbrev cellStateHooks : Jvm.JvmHooks Empty Unit := mkCellStateHooks

private instance : Jvm.HasDefaultIsZero cellStateHooks where
  isZero?_eq := rfl

private instance (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64) :
    Jvm.HasDefaultIsZero (mkCellStateHooks hashCodeFn windowPointsFn) where
  isZero?_eq := rfl

/-! ### Helper lemmas for collections, IntOffset arithmetic, and JVM stepping -/

private theorem csHooks_iteZ (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (v : CsVal) (t e : Option CsVal) :
    (mkCellStateHooks hashCodeFn windowPointsFn).iteZero? v t e =
      match (mkCellStateHooks hashCodeFn windowPointsFn).isZero? v with
      | some true => t | some false => e | none => none := by
  dsimp only [mkCellStateHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem csHooks_iteNZ (hashCodeFn : CsVal → UInt32) (windowPointsFn : CsVal → Array UInt64)
    (v : CsVal) (t e : Option CsVal) :
    (mkCellStateHooks hashCodeFn windowPointsFn).iteNonZero? v t e =
      match (mkCellStateHooks hashCodeFn windowPointsFn).isZero? v with
      | some true => e | some false => t | none => none := by
  dsimp only [mkCellStateHooks]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h, Jvm.defaultIteVal] <;> split <;> rfl

private theorem any_csValEq_map_boxedLong (xs : List UInt64) (p : UInt64) :
    (xs.map (@Jvm.JvmVal.boxedLong Empty)).any (csValEq · (.boxedLong p)) = xs.contains p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.any_cons, List.contains_cons, ih]
    have hcomm : (x == p) = (p == x) := by
      by_cases h : x = p
      · subst h; simp
      · simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
    change (x == p || xs.contains p) = (p == x || xs.contains p)
    rw [hcomm]

private theorem arrayContainsVal_map_boxedLong (xs : List UInt64) (p : UInt64) :
    arrayContainsVal (Array.mk (xs.map (@Jvm.JvmVal.boxedLong Empty))) (.boxedLong p) = xs.contains p :=
  any_csValEq_map_boxedLong xs p

private theorem arrayUnionVals_map_boxedLong (a b : List UInt64) :
    arrayUnionVals (Array.mk (a.map (@Jvm.JvmVal.boxedLong Empty))) (Array.mk (b.map (@Jvm.JvmVal.boxedLong Empty))) =
      Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map (@Jvm.JvmVal.boxedLong Empty)) := by
  unfold arrayUnionVals
  suffices ∀ acc : List UInt64,
      List.foldl (fun (acc' : List CsVal) x => if acc'.any (csValEq · x) then acc' else acc' ++ [x])
        (acc.map (@Jvm.JvmVal.boxedLong Empty)) (b.map (@Jvm.JvmVal.boxedLong Empty)) =
      (List.foldl (fun acc' x => if acc'.contains x then acc' else acc' ++ [x]) acc b).map (@Jvm.JvmVal.boxedLong Empty) by
    exact congrArg Array.mk (this a)
  induction b with
  | nil => intro acc; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.map_cons, List.foldl_cons, any_csValEq_map_boxedLong]
    cases hc : acc.contains x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have happ : (acc.map (@Jvm.JvmVal.boxedLong Empty)) ++ [(@Jvm.JvmVal.boxedLong Empty) x] =
          (acc ++ [x]).map (@Jvm.JvmVal.boxedLong Empty) := by simp
      rw [happ]; exact ih (acc ++ [x])
    · simp only [↓reduceIte]; exact ih acc

private theorem arraySubVals_map_boxedLong (a b : List UInt64) :
    arraySubVals (Array.mk (a.map (@Jvm.JvmVal.boxedLong Empty))) (Array.mk (b.map (@Jvm.JvmVal.boxedLong Empty))) =
      Array.mk ((a.filter fun x => !b.contains x).map (@Jvm.JvmVal.boxedLong Empty)) := by
  unfold arraySubVals
  apply congrArg Array.mk
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    change (if !((b.map (@Jvm.JvmVal.boxedLong Empty)).any (csValEq · (.boxedLong x))) then
        Jvm.JvmVal.boxedLong x ::
          List.filter (fun y => !((b.map (@Jvm.JvmVal.boxedLong Empty)).any (csValEq · y)))
            (xs.map (@Jvm.JvmVal.boxedLong Empty))
      else List.filter (fun y => !((b.map (@Jvm.JvmVal.boxedLong Empty)).any (csValEq · y)))
          (xs.map (@Jvm.JvmVal.boxedLong Empty))) =
      List.map (@Jvm.JvmVal.boxedLong Empty)
        (if !b.contains x then x :: xs.filter (fun y => !b.contains y) else xs.filter (fun y => !b.contains y))
    rw [any_csValEq_map_boxedLong]
    cases b.contains x <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih]

private theorem arrayContainsAll_map_boxedLong (a b : List UInt64) :
    arrayContainsAll (Array.mk (a.map (@Jvm.JvmVal.boxedLong Empty))) (Array.mk (b.map (@Jvm.JvmVal.boxedLong Empty))) =
      b.all (fun x => a.contains x) := by
  unfold arrayContainsAll
  induction b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.all_cons, any_csValEq_map_boxedLong, ih]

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
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap Empty}
    (h : a.toBitVec.sle b.toBitVec = true) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmple_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap Empty}
    (h : a.toBitVec.sle b.toBitVec = false) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmple target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmpge_branch {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap Empty}
    (h : b.toBitVec.sle a.toBitVec = true) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog target (prog.drop target) ⟨target, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_if_icmpge_fallthrough {f pc target : Nat} {prog rest : List Jvm.JvmInstr}
    {a b : UInt32} {stk : List CsVal} {locs : Nat → CsVal} {jh : Jvm.JvmHeap Empty}
    (h : b.toBitVec.sle a.toBitVec = false) :
    Jvm.runJvmResFast cellStateHooks (f + 1) prog pc (.if_icmpge target :: rest)
        ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast cellStateHooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons cellStateHooks (hbr := rfl)]
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, h]

private theorem step_aload_cs (hooks : Jvm.JvmHooks Empty Unit) {f pc idx : Nat}
    {prog rest : List Jvm.JvmInstr} {stk : List CsVal} {locs : Nat → CsVal}
    {jh : Jvm.JvmHeap Empty} {v : CsVal} (hv : locs idx = v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.aload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

private theorem step_iload_cs (hooks : Jvm.JvmHooks Empty Unit) {f pc idx : Nat}
    {prog rest : List Jvm.JvmInstr} {stk : List CsVal} {locs : Nat → CsVal}
    {jh : Jvm.JvmHeap Empty} {v : UInt32} (hv : locs idx = .i32 v) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.iload idx :: rest) ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .i32 v :: stk, locs, jh, ()⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr hooks rfl (by simp)
    (by dsimp only [Jvm.stepInstr]; rw [hv]) rfl

/-! ### CellState / CellStateImpl constructors, accessors, and static init -/

theorem cellState_init_equiv :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance csCls [])
    Jvm.runJvm cellStateHooks 10 CellState_init_prog (initCsState [(0, .heapRef selfAddr)] h) =
      some .unit := rfl

theorem cellState_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes cellStateHooks 15 CellState_clinit_prog (initCsState []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? csCls "Companion" = some (.heapRef 0) :=
  ⟨_, rfl, rfl⟩

theorem cellStateImpl_init_equiv (setRef : CsVal) (hnn : setRef.isNull = false) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance csImplCls [])
    ∃ endSt,
      Jvm.runJvmRes cellStateHooks 15 CellStateImpl_init_prog
        (initCsState [(0, .heapRef selfAddr), (1, setRef)] h) = some (.unit, endSt) ∧
      csGetField? endSt.jvmHeap selfAddr csImplCls "aliveCells" = some setRef := by
  dsimp only
  let h0 : Jvm.JvmHeap Empty := ⟨#[.instance csImplCls []], []⟩
  let h1 : Jvm.JvmHeap Empty := ⟨#[.instance csImplCls [("aliveCells", setRef)]], []⟩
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
    let (selfAddr, h) := ({} : Jvm.JvmHeap Empty).alloc (.instance csImplCls [("aliveCells", setRef)])
    Jvm.runJvm cellStateHooks 10 CellStateImpl_getAliveCells_prog
      (initCsState [(0, .heapRef selfAddr)] h) = some setRef := rfl

theorem cellStateImpl_toString_empty_equiv :
    let (setAddr, h0) := allocCsCol {} "java/util/Set" #[]
    let (selfAddr, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef setAddr)])
    Jvm.runJvm cellStateHooks 20 CellStateImpl_toString_prog
      (initCsState [(0, .heapRef selfAddr)] h1) = some (.str "CellStateImpl([])") := rfl

set_option maxHeartbeats 600000 in
theorem cellStateImpl_toString_equiv (p : UInt64) :
    let (setAddr, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p]
    let (selfAddr, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef setAddr)])
    Jvm.runJvm cellStateHooks 20 CellStateImpl_toString_prog
      (initCsState [(0, .heapRef selfAddr)] h1) =
      some (.str ("CellStateImpl([" ++ formatCellOffset p ++ "])")) := by
  dsimp only
  change some (@Jvm.JvmVal.str Empty ("CellStateImpl(" ++ ("[" ++ formatCellOffset p ++ "]") ++ ")")) =
    some (@Jvm.JvmVal.str Empty ("CellStateImpl([" ++ formatCellOffset p ++ "])"))
  have hstr : "CellStateImpl(" ++ ("[" ++ formatCellOffset p ++ "]") ++ ")" =
      "CellStateImpl([" ++ formatCellOffset p ++ "])" := by
    simp only [String.append_assoc]
    rw [← @String.append_assoc "CellStateImpl(" "["]
    rfl
  rw [hstr]

theorem cellStateKt_cellState_equiv (cells : List UInt64) :
    let (setAddr, h) := allocCsCol {} "java/util/Set" (Array.mk (cells.map .boxedLong))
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
      getCsCol? endSt.jvmHeap resSet = some #[.boxedLong (packCellOffset x y)] := by
  have hx : x.toUInt32.toInt32 = x := by cases x; rfl
  have hy : y.toUInt32.toInt32 = y := by cases y; rfl
  have hrun :
      let (setAddr, h) := allocCsCol {} "java/util/Set"
        #[.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)]
      ∃ csAddr resSet endSt,
        Jvm.runJvmResFast cellStateHooks 120 CellStateKt_toCellState_prog 0 CellStateKt_toCellState_prog
          (initCsState [(0, .heapRef setAddr)] h) = some (.heapRef csAddr, endSt) ∧
        csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
        getCsCol? endSt.jvmHeap resSet = some #[.boxedLong (packCellOffset x.toUInt32.toInt32 y.toUInt32.toInt32)] :=
    ⟨7, 6, _, rfl, rfl, rfl⟩
  dsimp only at hrun ⊢
  rcases hrun with ⟨csAddr, resSet, endSt, hr, hf, hc⟩
  rw [hx, hy] at hc
  exact ⟨csAddr, resSet, endSt, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 120 _ _ _ rfl hr, hf, hc⟩

/-! ### CellState operations -/

theorem cellState_union_equiv (a b : List UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map .boxedLong))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_union_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet =
        some (Array.mk ((b.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) a).map .boxedLong)) := by
  refine ⟨8, 7, _, rfl, rfl, ?_⟩
  change some (arrayUnionVals (Array.mk (a.map .boxedLong)) (Array.mk (b.map .boxedLong))) = _
  rw [arrayUnionVals_map_boxedLong]

theorem cellState_subtract_equiv (a b : List UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map .boxedLong))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_subtract_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet =
        some (Array.mk ((a.filter fun x => !b.contains x).map .boxedLong)) := by
  refine ⟨8, 7, _, rfl, rfl, ?_⟩
  change some (arraySubVals (Array.mk (a.map .boxedLong)) (Array.mk (b.map .boxedLong))) = _
  rw [arraySubVals_map_boxedLong]

set_option maxHeartbeats 1200000 in
theorem cellState_offsetBy_singleton_equiv (p d : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 120 CellState_offsetBy_prog
        (initCsState [(0, .heapRef c1), (1, .i64 d)] h1) = some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some #[.boxedLong (addCellOffset p d)] := by
  have hfast :
      let (s1, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p]
      let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
      ∃ csAddr resSet endSt,
        Jvm.runJvmResFast cellStateHooks 120 CellState_offsetBy_prog 0 CellState_offsetBy_prog
          (initCsState [(0, .heapRef c1), (1, .i64 d)] h1) = some (.heapRef csAddr, endSt) ∧
        csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
        getCsCol? endSt.jvmHeap resSet = some #[.boxedLong (addCellOffset p d)] :=
    ⟨8, 7, _, rfl, rfl, rfl⟩
  dsimp only at hfast ⊢
  rcases hfast with ⟨csAddr, resSet, endSt, hrun, hf, hc⟩
  exact ⟨csAddr, resSet, endSt, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 120 _ _ _ rfl hrun, hf, hc⟩

theorem cellState_withCell_equiv (cells : List UInt64) (p : UInt64) (isAlive : Bool) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map .boxedLong))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    ∃ csAddr resSet endSt,
      Jvm.runJvmRes cellStateHooks 30 CellState_withCell_prog
        (initCsState [(0, .heapRef c1), (1, .i64 p), (3, .i32 (if isAlive then 1 else 0))] h1) =
        some (.heapRef csAddr, endSt) ∧
      csGetField? endSt.jvmHeap csAddr csImplCls "aliveCells" = some (.heapRef resSet) ∧
      getCsCol? endSt.jvmHeap resSet = some (Array.mk ((withCellModel cells p isAlive).map .boxedLong)) := by
  cases isAlive
  · refine ⟨5, 4, _, rfl, rfl, ?_⟩
    change some (Array.mk ((cells.map (@Jvm.JvmVal.boxedLong Empty)).filter (fun x => !csValEq x (.boxedLong p)))) = _
    congr 1
    apply congrArg Array.mk
    induction cells with
    | nil => rfl
    | cons x xs ih =>
      simp only [withCellModel, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.filter_cons]
      change (if !(x == p) then
          Jvm.JvmVal.boxedLong x ::
            List.filter (fun y => !csValEq y (.boxedLong p)) (xs.map (@Jvm.JvmVal.boxedLong Empty))
        else List.filter (fun y => !csValEq y (.boxedLong p)) (xs.map (@Jvm.JvmVal.boxedLong Empty))) =
        List.map (@Jvm.JvmVal.boxedLong Empty) (if !(x == p) then x :: xs.filter (· != p) else xs.filter (· != p))
      cases (x == p) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, ih, withCellModel]
  · refine ⟨5, 4, _, rfl, rfl, ?_⟩
    change some (if arrayContainsVal (Array.mk (cells.map (@Jvm.JvmVal.boxedLong Empty))) (.boxedLong p) then
      Array.mk (cells.map (@Jvm.JvmVal.boxedLong Empty))
      else Array.mk (cells.map (@Jvm.JvmVal.boxedLong Empty) ++ [(@Jvm.JvmVal.boxedLong Empty) p])) = _
    rw [arrayContainsVal_map_boxedLong]
    unfold withCellModel
    simp only [↓reduceIte]
    cases cells.contains p <;> simp only [Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]

/-! ### `CellState.getAliveCellsInWindow` -/

private def winHeap (alive winPts outPts : Array CsVal) (idx : UInt32) : Jvm.JvmHeap Empty :=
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
    (hlt : idx.toNat < winPts.size)
    (hget : winPts[idx.toNat] = .boxedLong p)
    (h0 : locs 0 = .heapRef 2)
    (h5 : locs 5 = .heapRef 7)
    (h7 : locs 7 = .heapRef 8) :
    let hooks := mkCellStateHooks (windowPointsFn := winFn)
    let nextOut := if arrayContainsVal alive (.boxedLong p) then outPts.push (.boxedLong p) else outPts
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (.boxedLong p)) 9 (.i64 p)) 11 (.i32 0)
    Jvm.runJvmResFast hooks (f + 24) CellState_getAliveCellsInWindow_prog 21
      (CellState_getAliveCellsInWindow_prog.drop 21) ⟨21, [], locs, winHeap alive winPts outPts idx, ()⟩ =
    Jvm.runJvmResFast hooks (if arrayContainsVal alive (.boxedLong p) then f + 1 else f + 6)
      CellState_getAliveCellsInWindow_prog 21
      (CellState_getAliveCellsInWindow_prog.drop 21) ⟨21, [], locs', winHeap alive winPts nextOut (idx + 1), ()⟩ := by
  dsimp only
  let hooks := mkCellStateHooks (windowPointsFn := winFn)
  let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (.boxedLong p)) 9 (.i64 p)) 11 (.i32 0)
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
  -- PC 25: Iterator.next -> .boxedLong p
  rw [show f + 20 = (f + 19) + 1 from rfl]
  rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.boxedLong p])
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
  -- PC 34..37: getAliveCells, lload 9, box-impl, Set.contains
  rw [Jvm.runJvmResFast_stepBlockChunk hooks 4 (f + 11)]
  change Jvm.runJvmResFast hooks (f + 7) CellState_getAliveCellsInWindow_prog 38
    (CellState_getAliveCellsInWindow_prog.drop 38)
    ⟨38, [.i32 (if arrayContainsVal alive (.boxedLong p) then 1 else 0)], locs',
      winHeap alive winPts outPts (idx + 1), ()⟩ = _
  conv => lhs; arg 5; whnf
  cases hc : arrayContainsVal alive (.boxedLong p)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show f + 7 = (f + 6) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch hooks rfl]
  · simp only [↓reduceIte]
    rw [show f + 7 = (f + 6) + 1 from rfl, Jvm.runJvmResFast_ifeq_fallthrough hooks (by decide)]
    -- PC 39: aload 5
    rw [show f + 6 = (f + 5) + 1 from rfl, step_aload_cs hooks (v := .heapRef 7) (by simp [locs', Jvm.setLocal, h5])]
    -- PC 40: aload 8
    rw [show f + 5 = (f + 4) + 1 from rfl, step_aload_cs hooks (v := .boxedLong p) (by simp [locs', Jvm.setLocal])]
    -- PC 41: Collection.add
    rw [show f + 4 = (f + 3) + 1 from rfl]
    rw [Jvm.runJvmResFast_invokeinterface_step hooks (stk' := [.i32 1])
      (jh' := winHeap alive winPts (outPts.push (.boxedLong p)) (idx + 1)) (hp' := ()) (by rfl)]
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
            winHeap (Array.mk (alive.map .boxedLong)) (Array.mk (winPts.map .boxedLong))
              (Array.mk (outPts.map .boxedLong)) (UInt32.ofNat k), ()⟩ =
          some (.heapRef 7, endSt) ∧
        getCsCol? endSt.jvmHeap 7 =
          some (Array.mk ((outPts ++ (winPts.drop k).filter (fun p => alive.contains p)).map .boxedLong)) := by
  intro k _hk
  induction hrem : winPts.length - k generalizing k with
  | zero =>
    intro outPts locs extra h0 h5 h7
    have hk_eq : k = winPts.length := by omega
    subst hk_eq
    refine ⟨⟨48, [.heapRef 7], locs,
      winHeap (Array.mk (alive.map .boxedLong)) (Array.mk (winPts.map .boxedLong))
        (Array.mk (outPts.map .boxedLong)) (UInt32.ofNat winPts.length), ()⟩, ?_, ?_⟩
    · rw [show extra + 24 * 0 + 8 = extra + 8 from by omega]
      conv => lhs; arg 5; whnf
      rw [show extra + 8 = (extra + 7) + 1 from rfl, step_aload_cs _ h7]
      rw [show extra + 7 = (extra + 6) + 1 from rfl]
      rw [Jvm.runJvmResFast_invokeinterface_step _ (stk' := [.i32 0])
        (jh' := winHeap (Array.mk (alive.map .boxedLong)) (Array.mk (winPts.map .boxedLong))
          (Array.mk (outPts.map .boxedLong)) (UInt32.ofNat winPts.length)) (hp' := ())
        (by
          change Sum.inl (some (Jvm.JvmState.mk 23
            [.i32 (if (UInt32.ofNat winPts.length).toNat < (Array.mk (winPts.map (@Jvm.JvmVal.boxedLong Empty))).size then 1 else 0)]
            locs (winHeap (Array.mk (alive.map .boxedLong)) (Array.mk (winPts.map .boxedLong))
              (Array.mk (outPts.map .boxedLong)) (UInt32.ofNat winPts.length)) ())) = _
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
    have hltArr : (UInt32.ofNat k).toNat < (Array.mk (winPts.map (@Jvm.JvmVal.boxedLong Empty))).size := by
      simp [htoNat, hklt]
    have hget : (Array.mk (winPts.map (@Jvm.JvmVal.boxedLong Empty)))[(UInt32.ofNat k).toNat] =
        .boxedLong winPts[k] := by
      simp [htoNat]
    have hdrop : winPts.drop k = winPts[k] :: winPts.drop (k + 1) := List.drop_eq_getElem_cons hklt
    have hidxNext : UInt32.ofNat k + 1 = UInt32.ofNat (k + 1) := by
      simp [UInt32.ofNat_add]
    have hstep := win_loop_step (winFn := winFn) (f := extra + 24 * m + 8)
      (alive := Array.mk (alive.map .boxedLong))
      (winPts := Array.mk (winPts.map .boxedLong))
      (outPts := Array.mk (outPts.map .boxedLong))
      (idx := UInt32.ofNat k) (p := winPts[k]) (locs := locs) hltArr hget h0 h5 h7
    dsimp only at hstep
    rw [arrayContainsVal_map_boxedLong] at hstep
    rw [show extra + 24 * (m + 1) + 8 = (extra + 24 * m + 8) + 24 from by omega]
    rw [hstep, hidxNext]
    let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 8 (.boxedLong winPts[k])) 9 (.i64 winPts[k])) 11 (.i32 0)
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
      have happ : (Array.mk (outPts.map (@Jvm.JvmVal.boxedLong Empty))).push ((@Jvm.JvmVal.boxedLong Empty) winPts[k]) =
          Array.mk ((outPts ++ [winPts[k]]).map (@Jvm.JvmVal.boxedLong Empty)) := by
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
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (alive.map .boxedLong))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (winAddr, h2) := h1.alloc (.instance intRectCls
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
    ∃ listAddr endSt,
      Jvm.runJvmRes (mkCellStateHooks (windowPointsFn := fun _ => Array.mk winPts))
        (24 * winPts.length + 30) CellState_getAliveCellsInWindow_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef winAddr)] h2) =
        some (.heapRef listAddr, endSt) ∧
      getCsCol? endSt.jvmHeap listAddr =
        some (Array.mk ((winPts.filter fun p => alive.contains p).map .boxedLong)) := by
  dsimp only
  let hooks := mkCellStateHooks (windowPointsFn := fun _ => Array.mk winPts)
  let hInit : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (alive.map .boxedLong)),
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
          winHeap (Array.mk (alive.map .boxedLong)) (Array.mk (winPts.map .boxedLong))
            (Array.mk ([].map .boxedLong)) (UInt32.ofNat 0), ()⟩ := by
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
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (alive.map .boxedLong))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (winAddr, h2) := h1.alloc (.instance intRectCls
      [("left", .i32 0), ("top", .i32 0), ("right", .i32 0), ("bottom", .i32 0)])
    ∃ listAddr endSt,
      Jvm.runJvmRes (mkCellStateHooks (windowPointsFn := fun _ => #[pOut, pIn]))
        78 CellState_getAliveCellsInWindow_prog
        (initCsState [(0, .heapRef c1), (1, .heapRef winAddr)] h2) =
        some (.heapRef listAddr, endSt) ∧
      getCsCol? endSt.jvmHeap listAddr = some #[.boxedLong pIn] := by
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

set_option maxHeartbeats 800000 in
theorem cellState_getBoundingBox_singleton_equiv (p : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel [p]
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks 150 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) := by
  dsimp only
  let x := cellOffsetX p; let y := cellOffsetY p
  let hBase : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.boxedLong p],
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  let h1 : Jvm.JvmHeap Empty :=
    ⟨hBase.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 1)]), []⟩
  let h2 : Jvm.JvmHeap Empty :=
    ⟨h1.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 1)]), []⟩
  let h3 : Jvm.JvmHeap Empty :=
    ⟨h2.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 1)]), []⟩
  let h4 : Jvm.JvmHeap Empty :=
    ⟨h3.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 1)]), []⟩
  let l1 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (initCsState [(0, .heapRef 2)] hBase).locals 2 (.heapRef 3)) 3 (.i64 p)) 5 (.i32 0)) 6 (.i32 x.toUInt32)
  let l2 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal l1 1 (.heapRef 1)) 11 (.i32 x.toUInt32)) 2 (.heapRef 4))
    3 (.i64 p)) 5 (.i32 0)) 6 (.i32 y.toUInt32)
  let l3 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal l2 12 (.i32 y.toUInt32)) 1 (.heapRef 1))
    12 (.i32 y.toUInt32)) 11 (.i32 x.toUInt32)) 2 (.heapRef 5))
    3 (.i64 p)) 5 (.i32 0)) 6 (.i32 x.toUInt32)
  let l4 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal l3 13 (.i32 x.toUInt32)) 1 (.heapRef 1))
    13 (.i32 (x.toUInt32 + 1))) 12 (.i32 y.toUInt32)) 11 (.i32 x.toUInt32)) 2 (.heapRef 6))
    3 (.i64 p)) 5 (.i32 0)) 6 (.i32 y.toUInt32)
  have hs1 : ∀ g, Jvm.runJvmResFast cellStateHooks (g + 25) CellState_getBoundingBox_prog 0
      CellState_getBoundingBox_prog (initCsState [(0, .heapRef 2)] hBase) =
    Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 48
      (CellState_getBoundingBox_prog.drop 48) ⟨48, [], l1, h1, ()⟩ := fun _ => rfl
  have hs2 : ∀ g, Jvm.runJvmResFast cellStateHooks (g + 25) CellState_getBoundingBox_prog 48
      (CellState_getBoundingBox_prog.drop 48) ⟨48, [], l1, h1, ()⟩ =
    Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 93
      (CellState_getBoundingBox_prog.drop 93) ⟨93, [], l2, h2, ()⟩ := fun _ => rfl
  have hs3 : ∀ g, Jvm.runJvmResFast cellStateHooks (g + 29) CellState_getBoundingBox_prog 93
      (CellState_getBoundingBox_prog.drop 93) ⟨93, [], l2, h2, ()⟩ =
    Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 142
      (CellState_getBoundingBox_prog.drop 142) ⟨142, [], l3, h3, ()⟩ := fun _ => rfl
  have hs4 : ∀ g, Jvm.runJvmResFast cellStateHooks (g + 33) CellState_getBoundingBox_prog 142
      (CellState_getBoundingBox_prog.drop 142) ⟨142, [], l3, h3, ()⟩ =
    Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 195
      (CellState_getBoundingBox_prog.drop 195) ⟨195, [], l4, h4, ()⟩ := fun _ => rfl
  have hs5 : ∃ endSt,
      Jvm.runJvmResFast cellStateHooks 38 CellState_getBoundingBox_prog 195
        (CellState_getBoundingBox_prog.drop 195) ⟨195, [], l4, h4, ()⟩ = some (.heapRef 7, endSt) ∧
      csGetField? endSt.jvmHeap 7 intRectCls "left" = some (.i32 x.toUInt32) ∧
      csGetField? endSt.jvmHeap 7 intRectCls "top" = some (.i32 y.toUInt32) ∧
      csGetField? endSt.jvmHeap 7 intRectCls "right" = some (.i32 (x.toUInt32 + 1)) ∧
      csGetField? endSt.jvmHeap 7 intRectCls "bottom" = some (.i32 (y.toUInt32 + 1)) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rcases hs5 with ⟨endSt, hfin, hf1, hf2, hf3, hf4⟩
  have hrun : Jvm.runJvmResFast cellStateHooks 150 CellState_getBoundingBox_prog 0 CellState_getBoundingBox_prog
      (initCsState [(0, .heapRef 2)] hBase) = some (.heapRef 7, endSt) :=
    (hs1 125).trans ((hs2 100).trans ((hs3 71).trans ((hs4 38).trans hfin)))
  have haddX : (x + 1).toUInt32 = x.toUInt32 + 1 := by cases x; rfl
  have haddY : (y + 1).toUInt32 = y.toUInt32 + 1 := by cases y; rfl
  exact ⟨7, endSt, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 150 _ _ _ rfl hrun,
    hf1, hf2, by simpa [boundingBoxModel, x, haddX] using hf3, by simpa [boundingBoxModel, y, haddY] using hf4⟩

set_option maxHeartbeats 1200000 in
theorem cellState_getBoundingBox_pair_equiv (p1 p2 : UInt64) :
    let (s1, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p1, .boxedLong p2]
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let bb := boundingBoxModel [p1, p2]
    ∃ rectAddr endSt,
      Jvm.runJvmRes cellStateHooks 260 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef c1)] h1) = some (.heapRef rectAddr, endSt) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "left" = some (.i32 bb.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "top" = some (.i32 bb.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "right" = some (.i32 bb.2.2.1.toUInt32) ∧
      csGetField? endSt.jvmHeap rectAddr intRectCls "bottom" = some (.i32 bb.2.2.2.toUInt32) := by
  dsimp only
  let x1 := cellOffsetX p1; let x2 := cellOffsetX p2
  let y1 := cellOffsetY p1; let y2 := cellOffsetY p2
  let minX := if x2 < x1 then x2 else x1
  let minY := if y2 < y1 then y2 else y1
  let maxX := if x1 < x2 then x2 else x1
  let maxY := if y1 < y2 then y2 else y1
  let hBase : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" #[.boxedLong p1, .boxedLong p2],
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .instance csImplCls [("aliveCells", .heapRef 1)]], []⟩
  let hAfter1 : Jvm.JvmHeap Empty :=
    ⟨hBase.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 2)]), []⟩
  let hAfter2 : Jvm.JvmHeap Empty :=
    ⟨hAfter1.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 2)]), []⟩
  let hAfter3 : Jvm.JvmHeap Empty :=
    ⟨hAfter2.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 2)]), []⟩
  let hAfter4 : Jvm.JvmHeap Empty :=
    ⟨hAfter3.objects.push (.instance "java/util/Iterator" [("arr", .heapRef 0), ("idx", .i32 2)]), []⟩
  let hFinal : Jvm.JvmHeap Empty :=
    ⟨hAfter4.objects.push (.instance intRectCls
      [("bottom", .i32 (maxY.toUInt32 + 1)), ("right", .i32 (maxX.toUInt32 + 1)),
       ("top", .i32 minY.toUInt32), ("left", .i32 minX.toUInt32)]), []⟩
  -- Finalization (PC 195 -> return): construct IntRect(minX, minY, maxX + 1, maxY + 1)
  have hEnd : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 6 = .i32 maxY.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      locs 13 = .i32 (maxX.toUInt32 + 1) →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 25) CellState_getBoundingBox_prog 195
          (CellState_getBoundingBox_prog.drop 195) ⟨195, [], locs, hAfter4, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl6 hl11 hl12 hl13
    have hpre :
        Jvm.runJvmResFast cellStateHooks (f + 25) CellState_getBoundingBox_prog 195
          (CellState_getBoundingBox_prog.drop 195) ⟨195, [], locs, hAfter4, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 20) CellState_getBoundingBox_prog 200
          (CellState_getBoundingBox_prog.drop 200)
          ⟨200, [.i32 (maxX.toUInt32 + 1), .i32 minY.toUInt32, .i32 minX.toUInt32],
            Jvm.setLocal locs 14 (.i32 maxY.toUInt32), hAfter4, ()⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 25 = (f + 24) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 24)]
      change Jvm.runJvmResFast cellStateHooks (f + 23) CellState_getBoundingBox_prog 197
        (CellState_getBoundingBox_prog.drop 197)
        ⟨197, [], Jvm.setLocal locs 14 (.i32 maxY.toUInt32), hAfter4, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 23 = (f + 22) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [show f + 22 = (f + 21) + 1 from rfl, step_iload_cs cellStateHooks (v := minY.toUInt32) (by simp [Jvm.setLocal, hl12])]
      rw [show f + 21 = (f + 20) + 1 from rfl, step_iload_cs cellStateHooks (v := maxX.toUInt32 + 1) (by simp [Jvm.setLocal, hl13])]
      rfl
    have hfin : ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 20) CellState_getBoundingBox_prog 200
          (CellState_getBoundingBox_prog.drop 200)
          ⟨200, [.i32 (maxX.toUInt32 + 1), .i32 minY.toUInt32, .i32 minX.toUInt32],
            Jvm.setLocal locs 14 (.i32 maxY.toUInt32), hAfter4, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 15 (f + 20)]
      exact ⟨_, rfl, rfl⟩
    rcases hfin with ⟨endSt, hr, hjh⟩
    exact ⟨endSt, hpre.trans hr, hjh⟩
  -- Segment 4 (PC 191 -> return): finish maxY loop
  have hSeg4 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 2 = .heapRef 6 →
      locs 6 = .i32 y1.toUInt32 →
      locs 10 = .i32 y2.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      locs 13 = .i32 (maxX.toUInt32 + 1) →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 35) CellState_getBoundingBox_prog 191
          (CellState_getBoundingBox_prog.drop 191)
          ⟨191, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs, hAfter4, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl2 hl6 hl10 hl11 hl12 hl13
    cases hy : y2.toUInt32.toBitVec.sle y1.toUInt32.toBitVec
    · have hlt : y1 < y2 := (int32_sle_false_iff_lt y2 y1).mp hy
      have hmax : maxY = y2 := by simp [maxY, hlt]
      obtain ⟨endSt, hrun, hjh⟩ := hEnd (f + 3) (Jvm.setLocal locs 6 (.i32 y2.toUInt32))
        (by simp [Jvm.setLocal, hmax]) (by simp [Jvm.setLocal, hl11])
        (by simp [Jvm.setLocal, hl12]) (by simp [Jvm.setLocal, hl13])
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 35 = (f + 34) + 1 from rfl, step_if_icmpge_fallthrough hy]
      rw [show f + 34 = (f + 33) + 1 from rfl, step_iload_cs cellStateHooks hl10]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 33)]
      change Jvm.runJvmResFast cellStateHooks (f + 32) CellState_getBoundingBox_prog 194
        (CellState_getBoundingBox_prog.drop 194) ⟨194, [], Jvm.setLocal locs 6 (.i32 y2.toUInt32), hAfter4, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 32 = (f + 31) + 1 from rfl, Jvm.runJvmResFast_goto cellStateHooks]
      conv => lhs; arg 5; whnf
      rw [show f + 31 = (f + 30) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 6) (by simp [Jvm.setLocal, hl2])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 30)]
      change Jvm.runJvmResFast cellStateHooks (f + 29) CellState_getBoundingBox_prog 178
        (CellState_getBoundingBox_prog.drop 178) ⟨178, [.i32 0], Jvm.setLocal locs 6 (.i32 y2.toUInt32), hAfter4, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 29 = (f + 28) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
    · have hge : ¬(y1 < y2) := fun h => by
        have hf := (int32_sle_false_iff_lt y2 y1).mpr h
        rw [hf] at hy; cases hy
      have hmax : maxY = y1 := by simp [maxY, hge]
      obtain ⟨endSt, hrun, hjh⟩ := hEnd (f + 6) locs (by simpa [hmax] using hl6) hl11 hl12 hl13
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 35 = (f + 34) + 1 from rfl, step_if_icmpge_branch hy]
      conv => lhs; arg 5; whnf
      rw [show f + 34 = (f + 33) + 1 from rfl, step_aload_cs cellStateHooks hl2]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 33)]
      change Jvm.runJvmResFast cellStateHooks (f + 32) CellState_getBoundingBox_prog 178
        (CellState_getBoundingBox_prog.drop 178) ⟨178, [.i32 0], locs, hAfter4, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 32 = (f + 31) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
  -- Loop 4 (PC 142 -> return): store maxX + 1, run maxY loop
  have hLoop4 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 maxX.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 85) CellState_getBoundingBox_prog 142
          (CellState_getBoundingBox_prog.drop 142) ⟨142, [], locs, hAfter3, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl6 hl11 hl12
    let locs' :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal locs 13 (.i32 maxX.toUInt32))
          1 (.heapRef 1)) 13 (.i32 (maxX.toUInt32 + 1))) 12 (.i32 minY.toUInt32)) 11 (.i32 minX.toUInt32))
        2 (.heapRef 6)) 3 (.i64 p1)) 5 (.i32 0)) 6 (.i32 y1.toUInt32))
        7 (.i64 p2)) 9 (.i32 0)) 10 (.i32 y2.toUInt32)
    have hstep4 :
        Jvm.runJvmResFast cellStateHooks (f + 85) CellState_getBoundingBox_prog 142
          (CellState_getBoundingBox_prog.drop 142) ⟨142, [], locs, hAfter3, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 40) CellState_getBoundingBox_prog 191
          (CellState_getBoundingBox_prog.drop 191)
          ⟨191, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs', hAfter4, ()⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 85 = (f + 84) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 84)]
      change Jvm.runJvmResFast cellStateHooks (f + 83) CellState_getBoundingBox_prog 144
        (CellState_getBoundingBox_prog.drop 144)
        ⟨144, [], Jvm.setLocal locs 13 (.i32 maxX.toUInt32), hAfter3, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 83 = (f + 82) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [show f + 82 = (f + 81) + 1 from rfl, step_iload_cs cellStateHooks (v := minY.toUInt32) (by simp [Jvm.setLocal, hl12])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 3 (f + 81)]
      change Jvm.runJvmResFast cellStateHooks (f + 78) CellState_getBoundingBox_prog 149
        (CellState_getBoundingBox_prog.drop 149)
        ⟨149, [.i32 (maxX.toUInt32 + 1), .i32 minY.toUInt32, .i32 minX.toUInt32],
          Jvm.setLocal locs 13 (.i32 maxX.toUInt32), hAfter3, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 78 = (f + 77) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 2) (by simp [Jvm.setLocal, hl0])]
      have hrun4 : ∀ g,
          Jvm.runJvmResFast cellStateHooks (g + 37) CellState_getBoundingBox_prog 150
            (CellState_getBoundingBox_prog.drop 150)
            ⟨150, [.heapRef 2, .i32 (maxX.toUInt32 + 1), .i32 minY.toUInt32, .i32 minX.toUInt32],
              Jvm.setLocal locs 13 (.i32 maxX.toUInt32), hAfter3, ()⟩ =
          Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 191
            (CellState_getBoundingBox_prog.drop 191)
            ⟨191, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs', hAfter4, ()⟩ := fun _ => rfl
      exact hrun4 (f + 40)
    obtain ⟨endSt, hrun, hjh⟩ := hSeg4 (f + 5) locs' rfl rfl rfl rfl rfl rfl
    exact ⟨endSt, hstep4.trans hrun, hjh⟩
  -- Segment 3 (PC 138 -> return): finish maxX loop
  have hSeg3 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 2 = .heapRef 5 →
      locs 6 = .i32 x1.toUInt32 →
      locs 10 = .i32 x2.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      locs 12 = .i32 minY.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 95) CellState_getBoundingBox_prog 138
          (CellState_getBoundingBox_prog.drop 138)
          ⟨138, [.i32 x2.toUInt32, .i32 x1.toUInt32], locs, hAfter3, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl2 hl6 hl10 hl11 hl12
    cases hx : x2.toUInt32.toBitVec.sle x1.toUInt32.toBitVec
    · have hlt : x1 < x2 := (int32_sle_false_iff_lt x2 x1).mp hx
      have hmax : maxX = x2 := by simp [maxX, hlt]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop4 (f + 3) (Jvm.setLocal locs 6 (.i32 x2.toUInt32))
        (by simp [Jvm.setLocal, hl0]) (by simp [Jvm.setLocal, hmax])
        (by simp [Jvm.setLocal, hl11]) (by simp [Jvm.setLocal, hl12])
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 95 = (f + 94) + 1 from rfl, step_if_icmpge_fallthrough hx]
      rw [show f + 94 = (f + 93) + 1 from rfl, step_iload_cs cellStateHooks hl10]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 93)]
      change Jvm.runJvmResFast cellStateHooks (f + 92) CellState_getBoundingBox_prog 141
        (CellState_getBoundingBox_prog.drop 141) ⟨141, [], Jvm.setLocal locs 6 (.i32 x2.toUInt32), hAfter3, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 92 = (f + 91) + 1 from rfl, Jvm.runJvmResFast_goto cellStateHooks]
      conv => lhs; arg 5; whnf
      rw [show f + 91 = (f + 90) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 5) (by simp [Jvm.setLocal, hl2])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 90)]
      change Jvm.runJvmResFast cellStateHooks (f + 89) CellState_getBoundingBox_prog 125
        (CellState_getBoundingBox_prog.drop 125) ⟨125, [.i32 0], Jvm.setLocal locs 6 (.i32 x2.toUInt32), hAfter3, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 89 = (f + 88) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
    · have hge : ¬(x1 < x2) := fun h => by
        have hf := (int32_sle_false_iff_lt x2 x1).mpr h
        rw [hf] at hx; cases hx
      have hmax : maxX = x1 := by simp [maxX, hge]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop4 (f + 6) locs hl0 (by simpa [hmax] using hl6) hl11 hl12
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 95 = (f + 94) + 1 from rfl, step_if_icmpge_branch hx]
      conv => lhs; arg 5; whnf
      rw [show f + 94 = (f + 93) + 1 from rfl, step_aload_cs cellStateHooks hl2]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 93)]
      change Jvm.runJvmResFast cellStateHooks (f + 92) CellState_getBoundingBox_prog 125
        (CellState_getBoundingBox_prog.drop 125) ⟨125, [.i32 0], locs, hAfter3, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 92 = (f + 91) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
  -- Loop 3 (PC 93 -> return): store minY, run maxX loop
  have hLoop3 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 minY.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 140) CellState_getBoundingBox_prog 93
          (CellState_getBoundingBox_prog.drop 93) ⟨93, [], locs, hAfter2, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl6 hl11
    let locs' :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal locs 12 (.i32 minY.toUInt32))
          1 (.heapRef 1)) 12 (.i32 minY.toUInt32)) 11 (.i32 minX.toUInt32))
        2 (.heapRef 5)) 3 (.i64 p1)) 5 (.i32 0)) 6 (.i32 x1.toUInt32))
        7 (.i64 p2)) 9 (.i32 0)) 10 (.i32 x2.toUInt32)
    have hstep3 :
        Jvm.runJvmResFast cellStateHooks (f + 140) CellState_getBoundingBox_prog 93
          (CellState_getBoundingBox_prog.drop 93) ⟨93, [], locs, hAfter2, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 99) CellState_getBoundingBox_prog 138
          (CellState_getBoundingBox_prog.drop 138)
          ⟨138, [.i32 x2.toUInt32, .i32 x1.toUInt32], locs', hAfter3, ()⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 140 = (f + 139) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 139)]
      change Jvm.runJvmResFast cellStateHooks (f + 138) CellState_getBoundingBox_prog 95
        (CellState_getBoundingBox_prog.drop 95)
        ⟨95, [], Jvm.setLocal locs 12 (.i32 minY.toUInt32), hAfter2, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 138 = (f + 137) + 1 from rfl, step_iload_cs cellStateHooks (v := minX.toUInt32) (by simp [Jvm.setLocal, hl11])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 137)]
      change Jvm.runJvmResFast cellStateHooks (f + 136) CellState_getBoundingBox_prog 97
        (CellState_getBoundingBox_prog.drop 97)
        ⟨97, [.i32 minY.toUInt32, .i32 minX.toUInt32], Jvm.setLocal locs 12 (.i32 minY.toUInt32), hAfter2, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 136 = (f + 135) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 2) (by simp [Jvm.setLocal, hl0])]
      have hrun3 : ∀ g,
          Jvm.runJvmResFast cellStateHooks (g + 36) CellState_getBoundingBox_prog 98
            (CellState_getBoundingBox_prog.drop 98)
            ⟨98, [.heapRef 2, .i32 minY.toUInt32, .i32 minX.toUInt32],
              Jvm.setLocal locs 12 (.i32 minY.toUInt32), hAfter2, ()⟩ =
          Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 138
            (CellState_getBoundingBox_prog.drop 138)
            ⟨138, [.i32 x2.toUInt32, .i32 x1.toUInt32], locs', hAfter3, ()⟩ := fun _ => rfl
      exact hrun3 (f + 99)
    obtain ⟨endSt, hrun, hjh⟩ := hSeg3 (f + 4) locs' (by simp [locs', Jvm.setLocal, hl0]) rfl rfl rfl rfl rfl
    exact ⟨endSt, hstep3.trans hrun, hjh⟩
  -- Segment 2 (PC 89 -> return): finish minY loop
  have hSeg2 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 2 = .heapRef 4 →
      locs 6 = .i32 y1.toUInt32 →
      locs 10 = .i32 y2.toUInt32 →
      locs 11 = .i32 minX.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 150) CellState_getBoundingBox_prog 89
          (CellState_getBoundingBox_prog.drop 89)
          ⟨89, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs, hAfter2, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl2 hl6 hl10 hl11
    cases hy : y1.toUInt32.toBitVec.sle y2.toUInt32.toBitVec
    · have hlt : y2 < y1 := (int32_sle_false_iff_lt y1 y2).mp hy
      have hmin : minY = y2 := by simp [minY, hlt]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop3 (f + 3) (Jvm.setLocal locs 6 (.i32 y2.toUInt32))
        (by simp [Jvm.setLocal, hl0]) (by simp [Jvm.setLocal, hmin]) (by simp [Jvm.setLocal, hl11])
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 150 = (f + 149) + 1 from rfl, step_if_icmple_fallthrough hy]
      rw [show f + 149 = (f + 148) + 1 from rfl, step_iload_cs cellStateHooks hl10]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 148)]
      change Jvm.runJvmResFast cellStateHooks (f + 147) CellState_getBoundingBox_prog 92
        (CellState_getBoundingBox_prog.drop 92) ⟨92, [], Jvm.setLocal locs 6 (.i32 y2.toUInt32), hAfter2, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 147 = (f + 146) + 1 from rfl, Jvm.runJvmResFast_goto cellStateHooks]
      conv => lhs; arg 5; whnf
      rw [show f + 146 = (f + 145) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 4) (by simp [Jvm.setLocal, hl2])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 145)]
      change Jvm.runJvmResFast cellStateHooks (f + 144) CellState_getBoundingBox_prog 76
        (CellState_getBoundingBox_prog.drop 76) ⟨76, [.i32 0], Jvm.setLocal locs 6 (.i32 y2.toUInt32), hAfter2, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 144 = (f + 143) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
    · have hge : ¬(y2 < y1) := fun h => by
        have hf := (int32_sle_false_iff_lt y1 y2).mpr h
        rw [hf] at hy; cases hy
      have hmin : minY = y1 := by simp [minY, hge]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop3 (f + 6) locs hl0 (by simpa [hmin] using hl6) hl11
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 150 = (f + 149) + 1 from rfl, step_if_icmple_branch hy]
      conv => lhs; arg 5; whnf
      rw [show f + 149 = (f + 148) + 1 from rfl, step_aload_cs cellStateHooks hl2]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 148)]
      change Jvm.runJvmResFast cellStateHooks (f + 147) CellState_getBoundingBox_prog 76
        (CellState_getBoundingBox_prog.drop 76) ⟨76, [.i32 0], locs, hAfter2, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 147 = (f + 146) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
  -- Loop 2 (PC 48 -> return): store minX, run minY loop
  have hLoop2 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 6 = .i32 minX.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 190) CellState_getBoundingBox_prog 48
          (CellState_getBoundingBox_prog.drop 48) ⟨48, [], locs, hAfter1, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl6
    let locs' :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal
          (Jvm.setLocal locs 1 (.heapRef 1)) 11 (.i32 minX.toUInt32))
        2 (.heapRef 4)) 3 (.i64 p1)) 5 (.i32 0)) 6 (.i32 y1.toUInt32))
        7 (.i64 p2)) 9 (.i32 0)) 10 (.i32 y2.toUInt32)
    have hstep2 :
        Jvm.runJvmResFast cellStateHooks (f + 190) CellState_getBoundingBox_prog 48
          (CellState_getBoundingBox_prog.drop 48) ⟨48, [], locs, hAfter1, ()⟩ =
        Jvm.runJvmResFast cellStateHooks (f + 153) CellState_getBoundingBox_prog 89
          (CellState_getBoundingBox_prog.drop 89)
          ⟨89, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs', hAfter2, ()⟩ := by
      conv => lhs; arg 5; whnf
      rw [show f + 190 = (f + 189) + 1 from rfl, step_iload_cs cellStateHooks hl6]
      rw [show f + 189 = (f + 188) + 1 from rfl, step_aload_cs cellStateHooks hl0]
      have hrun2 : ∀ g,
          Jvm.runJvmResFast cellStateHooks (g + 35) CellState_getBoundingBox_prog 50
            (CellState_getBoundingBox_prog.drop 50)
            ⟨50, [.heapRef 2, .i32 minX.toUInt32], locs, hAfter1, ()⟩ =
          Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 89
            (CellState_getBoundingBox_prog.drop 89)
            ⟨89, [.i32 y2.toUInt32, .i32 y1.toUInt32], locs', hAfter2, ()⟩ := fun _ => rfl
      exact hrun2 (f + 153)
    obtain ⟨endSt, hrun, hjh⟩ := hSeg2 (f + 3) locs' (by simp [locs', Jvm.setLocal, hl0]) rfl rfl rfl rfl
    exact ⟨endSt, hstep2.trans hrun, hjh⟩
  -- Segment 1 (PC 44 -> return): finish minX loop
  have hSeg1 : ∀ (f : Nat) (locs : Nat → CsVal),
      locs 0 = .heapRef 2 →
      locs 2 = .heapRef 3 →
      locs 6 = .i32 x1.toUInt32 →
      locs 10 = .i32 x2.toUInt32 →
      ∃ endSt,
        Jvm.runJvmResFast cellStateHooks (f + 200) CellState_getBoundingBox_prog 44
          (CellState_getBoundingBox_prog.drop 44)
          ⟨44, [.i32 x2.toUInt32, .i32 x1.toUInt32], locs, hAfter1, ()⟩ =
          some (.heapRef 7, endSt) ∧ endSt.jvmHeap = hFinal := by
    intro f locs hl0 hl2 hl6 hl10
    cases hx : x1.toUInt32.toBitVec.sle x2.toUInt32.toBitVec
    · have hlt : x2 < x1 := (int32_sle_false_iff_lt x1 x2).mp hx
      have hmin : minX = x2 := by simp [minX, hlt]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop2 (f + 3) (Jvm.setLocal locs 6 (.i32 x2.toUInt32))
        (by simp [Jvm.setLocal, hl0]) (by simp [Jvm.setLocal, hmin])
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 200 = (f + 199) + 1 from rfl, step_if_icmple_fallthrough hx]
      rw [show f + 199 = (f + 198) + 1 from rfl, step_iload_cs cellStateHooks hl10]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 198)]
      change Jvm.runJvmResFast cellStateHooks (f + 197) CellState_getBoundingBox_prog 47
        (CellState_getBoundingBox_prog.drop 47) ⟨47, [], Jvm.setLocal locs 6 (.i32 x2.toUInt32), hAfter1, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 197 = (f + 196) + 1 from rfl, Jvm.runJvmResFast_goto cellStateHooks]
      conv => lhs; arg 5; whnf
      rw [show f + 196 = (f + 195) + 1 from rfl, step_aload_cs cellStateHooks (v := .heapRef 3) (by simp [Jvm.setLocal, hl2])]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 195)]
      change Jvm.runJvmResFast cellStateHooks (f + 194) CellState_getBoundingBox_prog 31
        (CellState_getBoundingBox_prog.drop 31) ⟨31, [.i32 0], Jvm.setLocal locs 6 (.i32 x2.toUInt32), hAfter1, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 194 = (f + 193) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
    · have hge : ¬(x2 < x1) := fun h => by
        have hf := (int32_sle_false_iff_lt x1 x2).mpr h
        rw [hf] at hx; cases hx
      have hmin : minX = x1 := by simp [minX, hge]
      obtain ⟨endSt, hrun, hjh⟩ := hLoop2 (f + 6) locs hl0 (by simpa [hmin] using hl6)
      refine ⟨endSt, ?_, hjh⟩
      conv => lhs; arg 5; whnf
      rw [show f + 200 = (f + 199) + 1 from rfl, step_if_icmple_branch hx]
      conv => lhs; arg 5; whnf
      rw [show f + 199 = (f + 198) + 1 from rfl, step_aload_cs cellStateHooks hl2]
      rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 1 (f + 198)]
      change Jvm.runJvmResFast cellStateHooks (f + 197) CellState_getBoundingBox_prog 31
        (CellState_getBoundingBox_prog.drop 31) ⟨31, [.i32 0], locs, hAfter1, ()⟩ = _
      conv => lhs; arg 5; whnf
      rw [show f + 197 = (f + 196) + 1 from rfl, Jvm.runJvmResFast_ifeq_branch cellStateHooks rfl]
      exact hrun
  -- Entry (PC 0 -> PC 44 -> return)
  let locs0 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (initCsState [(0, .heapRef 2)] hBase).locals
      2 (.heapRef 3)) 3 (.i64 p1)) 5 (.i32 0)) 6 (.i32 x1.toUInt32))
      7 (.i64 p2)) 9 (.i32 0)) 10 (.i32 x2.toUInt32)
  have hst : ∀ g,
      Jvm.runJvmResFast cellStateHooks (g + 37) CellState_getBoundingBox_prog 0 CellState_getBoundingBox_prog
        (initCsState [(0, .heapRef 2)] hBase) =
        Jvm.runJvmResFast cellStateHooks g CellState_getBoundingBox_prog 44
          (CellState_getBoundingBox_prog.drop 44)
          ⟨44, [.i32 x2.toUInt32, .i32 x1.toUInt32], locs0, hAfter1, ()⟩ := fun _ => rfl
  obtain ⟨endSt, hrun, hjh⟩ := hSeg1 23 locs0 rfl rfl rfl rfl
  have haddX : (maxX + 1).toUInt32 = maxX.toUInt32 + 1 := by cases maxX; rfl
  have haddY : (maxY + 1).toUInt32 = maxY.toUInt32 + 1 := by cases maxY; rfl
  refine ⟨7, endSt, Jvm.runJvmRes_of_runJvmResFast0 cellStateHooks 260 _ _ _ rfl ((hst 223).trans hrun), ?_, ?_, ?_, ?_⟩
  · rw [hjh]; rfl
  · rw [hjh]; rfl
  · rw [hjh]; change some (@Jvm.JvmVal.i32 Empty (maxX.toUInt32 + 1)) = some (@Jvm.JvmVal.i32 Empty (maxX + 1).toUInt32); rw [haddX]
  · rw [hjh]; change some (@Jvm.JvmVal.i32 Empty (maxY.toUInt32 + 1)) = some (@Jvm.JvmVal.i32 Empty (maxY + 1).toUInt32); rw [haddY]

theorem cellState_equals_nonCellState_false (cells : List UInt64) (s : String) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (cells.map .boxedLong))
    let (c1, h1) := h0.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    Jvm.runJvm cellStateHooks 30 CellState_equals_prog
      (initCsState [(0, .heapRef c1), (1, .str s)] h1) = some (.i32 0) := rfl

theorem cellState_equals_equiv (a b : List UInt64) (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32) :
    let (s1, h0) := allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))
    let (s2, h1) := allocCsCol h0 "java/util/Set" (Array.mk (b.map .boxedLong))
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks 40 CellState_equals_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) =
      some (.i32 (if cellStateEqualsModel a b then 1 else 0)) := by
  dsimp only
  let hHeap : Jvm.JvmHeap Empty :=
    ⟨#[.objArray "java/lang/Object" (Array.mk (a.map .boxedLong)),
       .instance "java/util/Set" [("arr", .heapRef 0)],
       .objArray "java/lang/Object" (Array.mk (b.map .boxedLong)),
       .instance "java/util/Set" [("arr", .heapRef 2)],
       .instance csImplCls [("aliveCells", .heapRef 1)],
       .instance csImplCls [("aliveCells", .heapRef 3)]], []⟩
  let locs := (initCsState [(0, .heapRef 4), (1, .heapRef 5)] hHeap).locals
  have hst :
      initCsState
        [(0, .heapRef ((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).2
            "java/util/Set" (Array.mk (b.map .boxedLong))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).1)])).1),
         (1, .heapRef (((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).2
            "java/util/Set" (Array.mk (b.map .boxedLong))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).1)])).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).2
            "java/util/Set" (Array.mk (b.map .boxedLong))).1)])).1)]
        (((allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).2
            "java/util/Set" (Array.mk (b.map .boxedLong))).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).1)])).2.alloc
            (.instance csImplCls [("aliveCells", .heapRef (allocCsCol (allocCsCol {} "java/util/Set" (Array.mk (a.map .boxedLong))).2
            "java/util/Set" (Array.mk (b.map .boxedLong))).1)])).2 =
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
        ⟨12, [.i32 (UInt32.ofNat (Array.mk (b.map Jvm.JvmVal.boxedLong)).size),
              .i32 (UInt32.ofNat (Array.mk (a.map Jvm.JvmVal.boxedLong)).size)], locs, hHeap, ()⟩ = _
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
        rw [Jvm.runJvmResFast_stepBlockChunk cellStateHooks 7 29]
        change Jvm.runJvmResFast cellStateHooks 22 CellState_equals_prog 20
          (CellState_equals_prog.drop 20)
          ⟨20, [.i32 (if arrayContainsAll (Array.mk (a.map .boxedLong)) (Array.mk (b.map .boxedLong)) then 1 else 0)],
            locs, hHeap, ()⟩ = _
        rw [arrayContainsAll_map_boxedLong]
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
    let (s1, h0) := allocCsCol {} "java/util/Set" #[.boxedLong p]
    let (s2, h1) := allocCsCol h0 "java/util/Set" #[]
    let (c1, h2) := h1.alloc (.instance csImplCls [("aliveCells", .heapRef s1)])
    let (c2, h3) := h2.alloc (.instance csImplCls [("aliveCells", .heapRef s2)])
    Jvm.runJvm cellStateHooks 40 CellStateKt_equalsModuloOffset_prog
      (initCsState [(0, .heapRef c1), (1, .heapRef c2)] h3) = some (.i32 0) := rfl

end Algorithm.KotlinJvmVerification

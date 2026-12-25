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

import Jvm.FastExec
import Jvm.Proofs
import JvmSemantics
import KotlinJvmBytecode
import models.GeometryExtensionsModel

namespace Geometry.KotlinJvmVerification
open Geometry.JvmVerification
open Geometry.KotlinJvmBytecode
open Geometry.KotlinModel

set_option maxRecDepth 2000

private def pathCls : String := "com/alexvanyo/composelife/geometry/LineSegmentPath"

/-- Distinct boxed value-class wrappers so `Offset` and `IntOffset` never alias at runtime. -/
inductive LineSegExt where
  | boxedOffset (v : UInt64)
  | boxedIntOffset (v : UInt64)
  deriving DecidableEq, Repr, Inhabited

abbrev LineSegVal := Jvm.JvmVal LineSegExt
abbrev LineSegState := Jvm.JvmState LineSegExt Unit

def boxOffset (v : UInt64) : LineSegVal := .ext (.boxedOffset v)
def boxIntOffset (v : UInt64) : LineSegVal := .ext (.boxedIntOffset v)

def initLineSegState (slots : List (Nat × LineSegVal))
    (jvmHeap : Jvm.JvmHeap LineSegExt := {}) : LineSegState :=
  Jvm.initJvmState slots (.i32 0) () jvmHeap

/-- Helper to read an instance field from a `JvmHeap`. -/
def heapGetField? (h : Jvm.JvmHeap LineSegExt) (addr : Nat) (cls field : String) : Option LineSegVal :=
  match h.get? addr with
  | some obj => obj.getField? (fun a b => a == b) cls field
  | none => none

/-- Helper to write an instance field in a `JvmHeap`. -/
def heapSetField (h : Jvm.JvmHeap LineSegExt) (addr : Nat) (cls field : String) (v : LineSegVal) : Jvm.JvmHeap LineSegExt :=
  match h.get? addr with
  | some obj =>
    match obj.setField (fun a b => a == b) cls field v with
    | some obj' => h.set addr obj'
    | none => h
  | none => h

/-- Allocate a JVM `List` or `Set` wrapper instance backed by an `.objArray`. -/
def allocCollection (h : Jvm.JvmHeap LineSegExt) (cls : String) (elems : Array LineSegVal) : Nat × Jvm.JvmHeap LineSegExt :=
  let (arrAddr, h1) := h.alloc (.objArray "java/lang/Object" elems)
  h1.alloc (.instance cls [("arr", .heapRef arrAddr)])

/-- Read the backing elements of a `List` or `Set` wrapper instance. -/
def getCollectionElems? (h : Jvm.JvmHeap LineSegExt) (colAddr : Nat) (cls : String) : Option (Array LineSegVal) :=
  match heapGetField? h colAddr cls "arr" with
  | some (.heapRef arrAddr) =>
    match h.get? arrAddr with
    | some (.objArray _ elems) => some elems
    | _ => none
  | _ => none

/-- Update the backing elements of a `List` or `Set` wrapper instance. -/
def setCollectionElems (h : Jvm.JvmHeap LineSegExt) (colAddr : Nat) (cls : String) (elems : Array LineSegVal) : Jvm.JvmHeap LineSegExt :=
  match heapGetField? h colAddr cls "arr" with
  | some (.heapRef arrAddr) => h.set arrAddr (.objArray "java/lang/Object" elems)
  | _ => h

/-- Insert `elem` into a backing set array if not already present under `LineSegVal.beqVal`.
Returns `(true, elems.push elem)` if newly inserted, `(false, elems)` if already present. -/
def setAddElem (elems : Array LineSegVal) (elem : LineSegVal) : Bool × Array LineSegVal :=
  if elems.any (fun y => Jvm.JvmVal.beqVal (fun a b => a == b) y elem) then
    (false, elems)
  else
    (true, elems.push elem)

/-- Insert a packed `UInt64` cell into a set list if not already present (preserving insertion order). -/
def insertU64 (acc : List UInt64) (x : UInt64) : List UInt64 :=
  if acc.any (· == x) then acc else acc ++ [x]

/-- Insert a list of packed `UInt64` cells into a set list with deduplication. -/
def insertAllU64 (acc : List UInt64) (xs : List UInt64) : List UInt64 :=
  xs.foldl insertU64 acc

/-- Deduplicate a list of packed `UInt64` cells preserving insertion order. -/
def dedupU64 (xs : List UInt64) : List UInt64 :=
  insertAllU64 [] xs

/-- Pure specification of consecutive-segment accumulation for `LineSegmentKt.cellIntersections(List<Offset>)`. -/
def consecutiveSegmentsModel (segOracle : UInt64 → UInt64 → Array UInt64)
    (acc : List UInt64) : List UInt64 → List UInt64
  | [] => acc
  | [_] => acc
  | a :: b :: rest =>
    consecutiveSegmentsModel segOracle (insertAllU64 acc (segOracle a b).toList) (b :: rest)

/-- Pure specification of `LineSegmentKt.cellIntersections(List<Offset>)` for non-empty polylines. -/
def polylineIntersectionsModel
    (floorFn : UInt64 → UInt64)
    (segOracle : UInt64 → UInt64 → Array UInt64) : List UInt64 → List UInt64
  | [] => []
  | [p] => [floorFn p]
  | p :: q :: rest => consecutiveSegmentsModel segOracle [] (p :: q :: rest)

/--
Hooks for `LineSegmentKt`, `LineSegmentPath`, and `LineSegmentPathKt`.
- `List<Offset>` / `MutableSet<IntOffset>` are represented as `.instance "java/util/List"` /
  `.instance "java/util/Set"` pointing to a backing `.objArray`.
- `Set.add` deduplicates elements using `LineSegVal.beqVal`, returning `1` on new insertion and `0` on duplicate.
- `LineSegmentKt.cellIntersections-Wko1d7g(Offset, Offset, MutableSet)` deduplicates `segOracle` cells into the set.
- `LineSegmentKt.cellIntersections(List<Offset>)` decodes boxed `Offset` elements and delegates to the
  parameterized `listIntersectionsOracle` (defaulting to `polylineIntersectionsModel floorFn segOracle`),
  boxing deduplicated `IntOffset` results into a new `"java/util/Set"`.
-/
def mkLineSegHooks
    (hashCodeFn : LineSegVal → UInt32 := fun _ => 0)
    (rayMarchFn : Float → Float → Float → Float → Int32 → Int32 → Int32 → Int32 →
      Array (Int32 × Int32) := Geometry.rayMarchSegmentCoords)
    (floorFn : UInt64 → UInt64 := floorModel)
    (segOracle : UInt64 → UInt64 → Array UInt64 := fun a b =>
      let sa := floorFn a
      let sb := floorFn b
      (rayMarchFn
        (offsetFloatX a).toFloat (offsetFloatY a).toFloat
        (offsetFloatX b).toFloat (offsetFloatY b).toFloat
        (offsetX sa) (offsetY sa) (offsetX sb) (offsetY sb)).map fun (x, y) => packOffset x y)
    (listIntersectionsOracle : List UInt64 → List UInt64 := polylineIntersectionsModel floorFn segOracle) :
    Jvm.JvmHooks LineSegExt Unit where
  beqExt a b := a == b
  beqRefExt a b :=
    match a, b with
    | .boxedOffset _, .boxedIntOffset _ | .boxedIntOffset _, .boxedOffset _ => some false
    | _, _ => none
  isSubtypeOf sub sup :=
    sub == sup ||
    (sub == "java/util/List" && sup == "java/util/Collection") ||
    (sub == "java/util/Set" && sup == "java/util/Collection") ||
    sup == "java/lang/Object"
  checkInstanceOf cls v :=
    match cls, v with
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => true
    | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => true
    | "java/lang/Object", .ext _ => true
    | "kotlin/Pair", .pair _ _ => true
    | "java/lang/Integer", .boxedInt _ => true
    | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v
  checkCast cls v :=
    match cls, v with
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "androidx/compose/ui/unit/IntOffset", .ext (.boxedIntOffset _) => some v
    | "java/lang/Object", .ext _ => some v
    | "kotlin/Pair", .pair _ _ => some v
    | "java/lang/Integer", .boxedInt _ => some v
    | _, _ =>
      Jvm.defaultCheckCast (fun c e =>
        match c, e with
        | "androidx/compose/ui/geometry/Offset", .boxedOffset _
        | "androidx/compose/ui/unit/IntOffset", .boxedIntOffset _
        | "java/lang/Object", _ => some (.ext e)
        | _, _ => none) cls v
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "java/lang/IllegalArgumentException", "<init>", "(Ljava/lang/String;)V",
        msg :: .heapRef addr :: rest =>
      match msg, st.jvmHeap.get? addr with
      | .str _, some (.instance "java/lang/IllegalArgumentException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | .null, some (.instance "java/lang/IllegalArgumentException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/geometry/LineSegmentPath", "<init>", "(Ljava/util/List;)V",
        .heapRef listAddr :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, getCollectionElems? st.jvmHeap listAddr "java/util/List" with
      | some (.instance objCls _), some elems =>
        if objCls != pathCls || elems.isEmpty then .inr none
        else
          let h' := heapSetField st.jvmHeap addr pathCls "points" (.heapRef listAddr)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J", .ext (.boxedOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "androidx/compose/ui/unit/IntOffset", "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .str s :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s :: rest })
    | "java/lang/Object", "hashCode", "()I", v :: rest =>
      if v.isRef && !v.isNull then
        .inl (some { st with pc := st.pc + 1, stack := .i32 (hashCodeFn v) :: rest })
      else .inr none
    | "java/lang/Integer", "intValue", "()I", .boxedInt v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | "com/alexvanyo/composelife/geometry/LineSegmentPath", "getPoints", "()Ljava/util/List;",
        .heapRef addr :: rest =>
      match heapGetField? st.jvmHeap addr pathCls "points" with
      | some pts => .inl (some { st with pc := st.pc + 1, stack := pts :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/geometry/LineSegmentPath", "copy",
        "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;",
        .heapRef listAddr :: .heapRef selfAddr :: rest =>
      match st.jvmHeap.get? selfAddr, getCollectionElems? st.jvmHeap listAddr "java/util/List" with
      | some (.instance objCls _), some elems =>
        if objCls != pathCls || elems.isEmpty then .inr none
        else
          let (newAddr, h') := st.jvmHeap.alloc (.instance pathCls [("points", .heapRef listAddr)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := h' })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/util/Collection", "isEmpty", "()Z", .heapRef addr :: rest =>
      match getCollectionElems? st.jvmHeap addr "java/util/List" with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems.isEmpty then 1 else 0) :: rest })
      | none =>
        match getCollectionElems? st.jvmHeap addr "java/util/Set" with
        | some elems =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (if elems.isEmpty then 1 else 0) :: rest })
        | none => .inr none
    | "java/util/List", "size", "()I", .heapRef addr :: rest =>
      match getCollectionElems? st.jvmHeap addr "java/util/List" with
      | some elems =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat elems.size) :: rest })
      | none => .inr none
    | "java/util/List", "get", "(I)Ljava/lang/Object;", idx :: .heapRef addr :: rest =>
      match idx.asI32?, getCollectionElems? st.jvmHeap addr "java/util/List" with
      | some vi, some elems =>
        if vi.toBitVec.slt 0#32 then .inr none
        else
          match elems[vi.toNat]? with
          | some elem => .inl (some { st with pc := st.pc + 1, stack := elem :: rest })
          | none => .inr none
      | _, _ => .inr none
    | "java/util/Set", "add", "(Ljava/lang/Object;)Z", elem :: .heapRef setAddr :: rest =>
      match getCollectionElems? st.jvmHeap setAddr "java/util/Set" with
      | some elems =>
        if !elem.equalsModeled st.jvmHeap (fun _ => true) ||
            !elems.toList.all (·.equalsModeled st.jvmHeap (fun _ => true)) then
          .inr none
        else
          let (added, elems') := setAddElem elems elem
          if added then
            let h' := setCollectionElems st.jvmHeap setAddr "java/util/Set" elems'
            .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := h' })
          else
            .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/unit/IntOffset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/unit/IntOffset", "getX-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackIntOffsetX p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "getY-impl", "(J)I", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .i32 (unpackIntOffsetY p).toUInt32 :: rest })
      | none => .inr none
    | "androidx/compose/ui/unit/IntOffset", "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset p) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "constructor-impl", "(J)J", .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 p :: rest })
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", v :: rest =>
      match v.asI64? with
      | some p => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset p) :: rest })
      | none => .inr none
    | "kotlin/collections/SetsKt", "createSetBuilder", "()Ljava/util/Set;", rest =>
      let (addr, h') := allocCollection st.jvmHeap "java/util/Set" #[]
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "kotlin/collections/SetsKt", "build", "(Ljava/util/Set;)Ljava/util/Set;",
        .heapRef setAddr :: rest =>
      match getCollectionElems? st.jvmHeap setAddr "java/util/Set" with
      | some _ => .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest })
      | none => .inr none
    | "kotlin/collections/CollectionsKt", "first", "(Ljava/util/List;)Ljava/lang/Object;",
        .heapRef addr :: rest =>
      match getCollectionElems? st.jvmHeap addr "java/util/List" with
      | some elems =>
        match elems[0]? with
        | some e => .inl (some { st with pc := st.pc + 1, stack := e :: rest })
        | none => .inr none
      | none => .inr none
    | "com/alexvanyo/composelife/geometry/GeometryExtensionsKt", "floor-k-4lQ0M", "(J)J",
        .i64 p :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (floorFn p) :: rest })
    | "com/alexvanyo/composelife/geometry/LineSegmentLeanKt", "f_Geometry_rayMarchSegmentCoords",
        "(DDDDIIII)[Ljava/lang/Object;",
        ey' :: ex' :: cy :: cx :: ey :: ex :: sy :: sx :: rest =>
      match sx.asF64?, sy.asF64?, ex.asF64?, ey.asF64?,
          cx.asI32?, cy.asI32?, ex'.asI32?, ey'.asI32? with
      | some vsx, some vsy, some vex, some vey, some vcx, some vcy, some vex', some vey' =>
        if !(2 + (Geometry.absInt (vex'.toInt32 - vcx.toInt32) +
            Geometry.absInt (vey'.toInt32 - vcy.toInt32) + 2).toNat < 2 ^ 31) then
          .inr none
        else
          let coords := rayMarchFn vsx vsy vex vey
            vcx.toInt32 vcy.toInt32 vex'.toInt32 vey'.toInt32
          let pairs := Array.mk (coords.toList.map fun (x, y) =>
            Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))
          let (addr, h') := st.jvmHeap.alloc (.objArray "java/lang/Object" pairs)
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | _, _, _, _, _, _, _, _ => .inr none
    | "com/alexvanyo/composelife/geometry/IntOffset_jbKt", "IntOffset", "(II)J",
        y :: x :: rest =>
      match x.asI32?, y.asI32? with
      | some vx, some vy =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (packOffset vx.toInt32 vy.toInt32) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/geometry/LineSegmentKt", "cellIntersections-Wko1d7g",
        "(JJLjava/util/Set;)V", .heapRef setAddr :: .i64 pb :: .i64 pa :: rest =>
      match getCollectionElems? st.jvmHeap setAddr "java/util/Set" with
      | some elems =>
        if !elems.toList.all (·.equalsModeled st.jvmHeap (fun _ => true)) then .inr none
        else
          let elems' := (segOracle pa pb).toList.foldl
            (fun acc cell => (setAddElem acc (boxIntOffset cell)).2) elems
          let h' := setCollectionElems st.jvmHeap setAddr "java/util/Set" elems'
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | none => .inr none
    | "com/alexvanyo/composelife/geometry/LineSegmentKt", "cellIntersections",
        "(Ljava/util/List;)Ljava/util/Set;", .heapRef listAddr :: rest =>
      match getCollectionElems? st.jvmHeap listAddr "java/util/List" with
      | some elems =>
        match elems.toList.mapM (fun | .ext (.boxedOffset v) => some v | _ => none) with
        | some pts =>
          if pts.isEmpty then .inr none
          else
            let out := Array.mk ((dedupU64 (listIntersectionsOracle pts)).map boxIntOffset)
            let (setAddr, h') := allocCollection st.jvmHeap "java/util/Set" out
            .inl (some { st with pc := st.pc + 1, stack := .heapRef setAddr :: rest, jvmHeap := h' })
        | none => .inr none
      | none => .inr none
    | _, _, _, _ => .inr none

abbrev lineSegHooks : Jvm.JvmHooks LineSegExt Unit := mkLineSegHooks

/-! ### Pure helper lemmas -/

private theorem boxedIntOffset_list_all_modeled (h : Jvm.JvmHeap LineSegExt) (xs : List UInt64) :
    (xs.map boxIntOffset).all (·.equalsModeled h (fun _ => true)) = true := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [boxIntOffset, Jvm.JvmVal.equalsModeled, ih]

private theorem setAddElem_boxedIntOffset (acc : List UInt64) (x : UInt64) :
    setAddElem (Array.mk (acc.map boxIntOffset)) (boxIntOffset x) =
      (!(acc.any (· == x)), Array.mk ((insertU64 acc x).map boxIntOffset)) := by
  unfold setAddElem insertU64
  have hany : (Array.mk (acc.map boxIntOffset)).any
      (fun y => Jvm.JvmVal.beqVal (fun a b => a == b) y (boxIntOffset x)) = acc.any (· == x) := by
    by_cases h : acc.any (· == x) = true
    · rw [h, Array.any_eq_true]
      rw [List.any_eq_true] at h
      rcases h with ⟨a, ha, haeq⟩
      rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
      refine ⟨i, by simpa using hi, ?_⟩
      simpa [boxIntOffset, Jvm.JvmVal.beqVal] using haeq
    · have hf : acc.any (· == x) = false := Bool.eq_false_iff.mpr h
      rw [hf, Bool.eq_false_iff]
      intro htrue
      rw [Array.any_eq_true] at htrue
      rcases htrue with ⟨i, hi, hbeq⟩
      have hi' : i < acc.length := by simpa using hi
      have heq : acc[i] == x := by simpa [boxIntOffset, Jvm.JvmVal.beqVal] using hbeq
      exact h (List.any_eq_true.mpr ⟨acc[i], List.getElem_mem hi', heq⟩)
  rw [hany]
  cases acc.any (· == x)
  · simp [Array.push, List.map_append]
  · simp

private theorem foldl_setAddElem_boxedIntOffset (acc xs : List UInt64) :
    xs.foldl (fun cur cell => (setAddElem cur (boxIntOffset cell)).2)
        (Array.mk (acc.map boxIntOffset)) =
      Array.mk ((insertAllU64 acc xs).map boxIntOffset) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, insertAllU64]
    rw [setAddElem_boxedIntOffset]
    exact ih (insertU64 acc x)

private theorem u64_lshr32_toUInt32 (v : UInt64) :
    (UInt64.ofBitVec (v.toBitVec.sshiftRight ((32 : UInt32) &&& 63).toNat)).toUInt32 =
      (v >>> 32).toUInt32 := by
  change (UInt64.ofBitVec (v.toBitVec.sshiftRight 32)).toUInt32 = (v >>> 32).toUInt32
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((v.toBitVec.sshiftRight 32).setWidth 32).getLsbD i = ((v.toBitVec >>> 32).setWidth 32).getLsbD i
  have hle : ¬ (64 ≤ i) := by omega
  have hadd : 32 + i < 64 := by omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_sshiftRight, BitVec.getLsbD_ushiftRight,
    hi, hle, hadd, decide_true, decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

private theorem u64_land_mask32_toUInt32 (v : UInt64) :
    (v &&& (4294967295 : UInt64)).toUInt32 = v.toUInt32 := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((v.toBitVec &&& 4294967295#64).setWidth 32).getLsbD i = (v.toBitVec.setWidth 32).getLsbD i
  have h64 : i < 64 := by omega
  have hmask : (4294967295#64).getLsbD i = true := by
    rw [BitVec.getLsbD_ofNat, show (4294967295 : Nat) = 2 ^ 32 - 1 by rfl, Nat.testBit_two_pow_sub_one]
    simp [hi, h64]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, hi, hmask, decide_true, Bool.true_and, Bool.and_true]

private theorem mapM_boxedOffset (xs : List UInt64) :
    (xs.map boxOffset).mapM
        (fun (v : LineSegVal) => match v with | .ext (.boxedOffset x) => some x | _ => none) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [boxOffset, ih]

private theorem ui32_sle_iff_le_of_lt (a b : Nat) (ha : a < 2 ^ 31) (hb : b < 2 ^ 31) :
    (UInt32.ofNat b).toBitVec.sle (UInt32.ofNat a).toBitVec = decide (b ≤ a) := by
  have haInt : (UInt32.ofNat a).toBitVec.toInt = (a : Int) := by
    change (BitVec.ofNat 32 a).toInt = (a : Int)
    simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega)]
    split <;> omega
  have hbInt : (UInt32.ofNat b).toBitVec.toInt = (b : Int) := by
    change (BitVec.ofNat 32 b).toInt = (b : Int)
    simp only [BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega)]
    split <;> omega
  simp only [BitVec.sle, haInt, hbInt]
  by_cases h : b ≤ a
  · have h' : (b : Int) ≤ (a : Int) := by omega
    simp [h, h']
  · have h' : ¬ ((b : Int) ≤ (a : Int)) := by omega
    simp [h, h']

private theorem getCollectionElems?_of_parts {h : Jvm.JvmHeap LineSegExt} {colAddr arrAddr : Nat}
    {cls arrCls : String} {elems : Array LineSegVal}
    (hcol : h.get? colAddr = some (.instance cls [("arr", .heapRef arrAddr)]))
    (harr : h.get? arrAddr = some (.objArray arrCls elems)) :
    getCollectionElems? h colAddr cls = some elems := by
  simp [getCollectionElems?, heapGetField?, hcol, Jvm.HeapObj.getField?, harr]

private theorem ui32_ofNat_toNat_of_lt (a : Nat) (ha : a < 2 ^ 31) :
    (UInt32.ofNat a).toNat = a := by
  change a % 2 ^ 32 = a
  exact Nat.mod_eq_of_lt (by omega)

private theorem ui32_ofNat_add_one (a : Nat) :
    UInt32.ofNat a + (1 : UInt32) = UInt32.ofNat (a + 1) := by
  apply UInt32.eq_of_toBitVec_eq
  simp

private theorem ui32_ofNat_sub_one (a : Nat) (ha : 1 ≤ a) :
    UInt32.ofNat a - (1 : UInt32) = UInt32.ofNat (a - 1) := by
  have h1 : UInt32.ofNat (a - 1) + (1 : UInt32) = UInt32.ofNat a := by
    rw [ui32_ofNat_add_one, Nat.sub_add_cancel ha]
  rw [← h1]
  apply UInt32.eq_of_toBitVec_eq
  simp

private theorem setCollectionElems_get_self {h : Jvm.JvmHeap LineSegExt} {colAddr arrAddr : Nat}
    {cls : String} {elems elems' : Array LineSegVal}
    (hcol : h.get? colAddr = some (.instance cls [("arr", .heapRef arrAddr)]))
    (harr : h.get? arrAddr = some (.objArray "java/lang/Object" elems))
    (hne : arrAddr ≠ colAddr) :
    let h' := setCollectionElems h colAddr cls elems'
    h'.get? colAddr = some (.instance cls [("arr", .heapRef arrAddr)]) ∧
    h'.get? arrAddr = some (.objArray "java/lang/Object" elems') := by
  have hgf : heapGetField? h colAddr cls "arr" = some (.heapRef arrAddr) := by
    simp [heapGetField?, hcol, Jvm.HeapObj.getField?]
  dsimp only [setCollectionElems]
  rw [hgf]
  refine ⟨?_, ?_⟩
  · rw [Jvm.jvmHeap_get?_set_ne _ _ hne.symm]; exact hcol
  · exact Jvm.jvmHeap_get?_set_self harr

/-! ### Fast single-instruction `runJvmRes` stepping lemmas (never unfold `hooks`) -/

private theorem ls_iload {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.iload idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_aload {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.aload idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_lload {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.lload idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, locs idx :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_istore {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.istore idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_astore {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.astore idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_lstore {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.lstore idx)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, Jvm.setLocal locs idx v, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_iconst {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {c : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.iconst c)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i32 c :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_lconst {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {c : UInt64} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.lconst c)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i64 c :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_ldcStr {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {s : String} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.ldcStr s)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .str s :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_dup {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .dup)
    (hcat : Jvm.JvmVal.isCat2 v = false) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, v :: v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  dsimp only [Jvm.stepInstr]
  rw [hcat]; rfl

private theorem ls_pop {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .pop)
    (hcat : Jvm.JvmVal.isCat2 v = false) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  dsimp only [Jvm.stepInstr]
  rw [hcat]; rfl

private theorem ls_nop {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .nop) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_iadd {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {a b : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .iadd) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i32 (a + b) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_isub {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {a b : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .isub) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i32 (a - b) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_iinc1 {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc idx : Nat} {prog : List JvmInstr}
    {x : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.iinc idx 1))
    (hloc : locs idx = .i32 x) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, Jvm.setLocal locs idx (.i32 (x + 1)), jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  dsimp only [Jvm.stepInstr]
  rw [hloc]
  rfl

private theorem ls_lshr {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {va : UInt64} {vb : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .lshr) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog
        ⟨pc + 1, .i64 (UInt64.ofBitVec (va.toBitVec.sshiftRight (vb &&& 63).toNat)) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_land {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {va vb : UInt64} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .land) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i64 vb :: .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i64 (va &&& vb) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_l2i {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {va : UInt64} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .l2i) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i64 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i32 va.toUInt32 :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_f2d {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {va : Float32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .f2d) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .f32 va :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .f64 va.toFloat :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_intBitsToFloat {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {bits : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "java/lang/Float" "intBitsToFloat" "(I)F")) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 bits :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .f32 (Float32.ofBits bits) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_checkNotNullParam {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {msg : String} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNullParameter"
      "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hnn : Jvm.JvmVal.isNull v = false) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .str msg :: v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  simp [hnn]

private theorem ls_checkNotNull {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {msg : String} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "kotlin/jvm/internal/Intrinsics" "checkNotNull"
      "(Ljava/lang/Object;Ljava/lang/String;)V"))
    (hnn : Jvm.JvmVal.isNull v = false) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .str msg :: v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  unfold Jvm.stepInstr Jvm.stepInvokeStaticGeneric
  simp [hnn]

private theorem ls_pair_getFirst {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {a b : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual "kotlin/Pair" "getFirst" "()Ljava/lang/Object;")) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .pair a b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, a :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_pair_getSecond {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {a b : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual "kotlin/Pair" "getSecond" "()Ljava/lang/Object;")) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .pair a b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, b :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_aaload {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc addr idx : Nat} {prog : List JvmInstr}
    {cls : String} {elems : Array LineSegVal} {elem : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .aaload)
    (harr : jh.get? addr = some (.objArray cls elems))
    (hlt : idx < 2 ^ 31)
    (hidx : idx < elems.size)
    (helem : elems[idx] = elem) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 (UInt32.ofNat idx) :: .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, elem :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  have hslt := Jvm.ui32_slt_zero_of_lt idx hlt
  have hnat := ui32_ofNat_toNat_of_lt idx hlt
  have hlt' : (UInt32.ofNat idx).toNat < elems.size := by rw [hnat]; exact hidx
  rw [Jvm.stepInstr_aaload hooks harr hslt hlt']
  simp only [hnat, helem]

private theorem ls_arraylength {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc addr : Nat} {prog : List JvmInstr}
    {cls : String} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .arraylength)
    (harr : jh.get? addr = some (.objArray cls elems)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]
  dsimp only [Jvm.stepInstr]
  rw [harr]; rfl

private theorem ls_if_acmpne {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc target a1 a2 : Nat}
    {prog : List JvmInstr} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.if_acmpne target))
    (hne : (a1 == a2) = false) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .heapRef a2 :: .heapRef a1 :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [Jvm.JvmVal.refEq?]
  rw [hne]

private theorem ls_areturn {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {v : LineSegVal} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .areturn) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, v :: stk, locs, jh, ()⟩ =
      some (v, ⟨pc, v :: stk, locs, jh, ()⟩) := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_vreturn {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .vreturn) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      some (.unit, ⟨pc, stk, locs, jh, ()⟩) := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ _ hget rfl]; rfl

private theorem ls_ifne {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc target : Nat}
    {prog : List JvmInstr} {x : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal}
    {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.ifne target))
    (hzero : hooks.isZero? (.i32 x) = some (x == 0)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨if !(x == 0) then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only
  rw [hzero]
  cases (x == 0) <;> rfl

private theorem ls_if_icmpge {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc target : Nat}
    {prog : List JvmInstr} {a b : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal}
    {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.if_icmpge target)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨if b.toBitVec.sle a.toBitVec then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?]
  cases b.toBitVec.sle a.toBitVec <;> rfl

private theorem ls_if_icmpne {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc target : Nat}
    {prog : List JvmInstr} {a b : UInt32} {stk : List LineSegVal} {locs : Nat → LineSegVal}
    {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.if_icmpne target)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, .i32 b :: .i32 a :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨if !(a == b) then target else pc + 1, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  dsimp only [Jvm.JvmVal.asI32?]
  cases (a == b) <;> rfl

private theorem ls_goto {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc target : Nat}
    {prog : List JvmInstr} {stk : List LineSegVal} {locs : Nat → LineSegVal}
    {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.goto target)) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ =
      Jvm.runJvmRes hooks f prog ⟨target, stk, locs, jh, ()⟩ := by
  conv => lhs; unfold Jvm.runJvmRes
  rw [hget]
  rfl

private theorem ls_nonbranch {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc : Nat} {prog : List JvmInstr}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    {st' : LineSegState} {instr : JvmInstr}
    (hget : prog[pc]? = some instr)
    (hbr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr ⟨pc, stk, locs, jh, ()⟩ = .inl (some st')) :
    Jvm.runJvmRes hooks (f + 1) prog ⟨pc, stk, locs, jh, ()⟩ = Jvm.runJvmRes hooks f prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks f prog _ instr hget hbr, hstep]

/-! ### Specialized hook-stepping lemmas for `mkLineSegHooks` (never unfold `rayMarchFn` or `segOracle`) -/

section HookStepLemmas
variable {hc : LineSegVal → UInt32}
  {rm : Float → Float → Float → Float → Int32 → Int32 → Int32 → Int32 → Array (Int32 × Int32)}
  {fl : UInt64 → UInt64} {so : UInt64 → UInt64 → Array UInt64} {lo : List UInt64 → List UInt64}

private theorem ls_h_isZero (x : UInt32) :
    (mkLineSegHooks hc rm fl so lo).isZero? (.i32 x) = some (x == 0) := rfl

private theorem ls_h_checkcast_offset {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.checkcast "androidx/compose/ui/geometry/Offset")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, boxOffset v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, boxOffset v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_checkcast_pair {f pc : Nat} {prog : List JvmInstr} {a b : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.checkcast "kotlin/Pair")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .pair a b :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .pair a b :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_checkcast_integer {f pc : Nat} {prog : List JvmInstr} {v : UInt32}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.checkcast "java/lang/Integer")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .boxedInt v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .boxedInt v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_offset_unbox {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual "androidx/compose/ui/geometry/Offset" "unbox-impl" "()J")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, boxOffset v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i64 v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_integer_intValue {f pc : Nat} {prog : List JvmInstr} {v : UInt32}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual "java/lang/Integer" "intValue" "()I")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .boxedInt v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i32 v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_floor {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/geometry/GeometryExtensionsKt"
      "floor-k-4lQ0M" "(J)J")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i64 (fl v) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_intOffset_getX {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "androidx/compose/ui/unit/IntOffset" "getX-impl" "(J)I")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i32 (v >>> 32).toUInt32 :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_intOffset_getY {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "androidx/compose/ui/unit/IntOffset" "getY-impl" "(J)I")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i32 v.toUInt32 :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_intOffset_ctor {f pc : Nat} {prog : List JvmInstr} {x y : UInt32}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/geometry/IntOffset_jbKt"
      "IntOffset" "(II)J")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i32 y :: .i32 x :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .i64 (packOffset x.toInt32 y.toInt32) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_intOffset_box {f pc : Nat} {prog : List JvmInstr} {v : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "androidx/compose/ui/unit/IntOffset"
      "box-impl" "(J)Landroidx/compose/ui/unit/IntOffset;")) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i64 v :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, boxIntOffset v :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_ireturn {f pc : Nat} {prog : List JvmInstr} {v : UInt32}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some .ireturn) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .i32 v :: stk, locs, jh, ()⟩ =
      some (.i32 v, ⟨pc, .i32 v :: stk, locs, jh, ()⟩) := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]; rfl

private theorem ls_h_getfield_points {f pc addr : Nat} {prog : List JvmInstr} {pts : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.getfield pathCls "points" "Ljava/util/List;"))
    (hobj : jh.get? addr = some (.instance pathCls [("points", pts)])) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, pts :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.getfield pathCls "points" "Ljava/util/List;") ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, pts :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr
    dsimp only
    rw [hobj]
    rfl
  rw [hstep]

private theorem ls_h_hashCode {f pc : Nat} {prog : List JvmInstr} {pts : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual "java/lang/Object" "hashCode" "()I"))
    (href : Jvm.JvmVal.isRef pts = true) (hnn : Jvm.JvmVal.isNull pts = false) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, pts :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .i32 (hc pts) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokevirtual "java/lang/Object" "hashCode" "()I") ⟨pc, pts :: stk, locs, jh, ()⟩ =
      if (Jvm.JvmVal.isRef pts && !Jvm.JvmVal.isNull pts) = true then
        .inl (some ⟨pc + 1, .i32 (hc pts) :: stk, locs, jh, ()⟩)
      else .inr none := rfl
  rw [hstep, href, hnn]; rfl

private theorem ls_h_instanceof_path {f pc addr : Nat} {prog : List JvmInstr}
    {objCls : String} {fields : List (String × LineSegVal)}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.instanceof pathCls))
    (hobj : jh.get? addr = some (.instance objCls fields)) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .i32 (if (pathCls == objCls || objCls == pathCls) then 1 else 0) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo) (.instanceof pathCls)
      ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .i32 (if (pathCls == objCls || objCls == pathCls) then 1 else 0) :: stk,
        locs, jh, ()⟩) := by
    unfold Jvm.stepInstr Jvm.evalInstanceOf?
    dsimp only
    rw [hobj]
    simp [Jvm.HeapObj.matchesType, mkLineSegHooks, pathCls]
  rw [hstep]

private theorem ls_h_checkcast_path {f pc addr : Nat} {prog : List JvmInstr}
    {fields : List (String × LineSegVal)}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.checkcast pathCls))
    (hobj : jh.get? addr = some (.instance pathCls fields)) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .heapRef addr :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo) (.checkcast pathCls)
      ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: stk, locs, jh, ()⟩) := by
    unfold Jvm.stepInstr Jvm.evalCheckCast
    dsimp only
    have hchk : jh.checkCast pathCls addr (mkLineSegHooks hc rm fl so lo).isSubtypeOf = some (.heapRef addr) := by
      simp [Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hobj, Jvm.HeapObj.matchesType, pathCls]
    rw [hchk]
  rw [hstep]

private theorem ls_h_path_init {f pc listAddr addr : Nat} {prog : List JvmInstr}
    {fields : List (String × LineSegVal)} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokespecial pathCls "<init>" "(Ljava/util/List;)V"))
    (hobj : jh.get? addr = some (.instance pathCls fields))
    (hlist : getCollectionElems? jh listAddr "java/util/List" = some elems)
    (hne : elems.isEmpty = false) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .heapRef listAddr :: .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, stk, locs, heapSetField jh addr pathCls "points" (.heapRef listAddr), ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokespecial pathCls "<init>" "(Ljava/util/List;)V")
      ⟨pc, .heapRef listAddr :: .heapRef addr :: stk, locs, jh, ()⟩ =
      match jh.get? addr, getCollectionElems? jh listAddr "java/util/List" with
      | some (.instance objCls _), some es =>
        if (objCls != pathCls || es.isEmpty) = true then .inr none
        else .inl (some ⟨pc + 1, stk, locs, heapSetField jh addr pathCls "points" (.heapRef listAddr), ()⟩)
      | _, _ => .inr none := rfl
  rw [hstep, hobj, hlist]; dsimp only; rw [hne]; rfl

private theorem ls_h_path_copy {f pc listAddr selfAddr : Nat} {prog : List JvmInstr}
    {fields : List (String × LineSegVal)} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokevirtual pathCls "copy"
      "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;"))
    (hobj : jh.get? selfAddr = some (.instance pathCls fields))
    (hlist : getCollectionElems? jh listAddr "java/util/List" = some elems)
    (hne : elems.isEmpty = false) :
    let (newAddr, h') := jh.alloc (.instance pathCls [("points", .heapRef listAddr)])
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .heapRef listAddr :: .heapRef selfAddr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .heapRef newAddr :: stk, locs, h', ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokevirtual pathCls "copy" "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;")
      ⟨pc, .heapRef listAddr :: .heapRef selfAddr :: stk, locs, jh, ()⟩ =
      match jh.get? selfAddr, getCollectionElems? jh listAddr "java/util/List" with
      | some (.instance objCls _), some es =>
        if (objCls != pathCls || es.isEmpty) = true then .inr none
        else
          let (newAddr, h') := jh.alloc (.instance pathCls [("points", .heapRef listAddr)])
          .inl (some ⟨pc + 1, .heapRef newAddr :: stk, locs, h', ()⟩)
      | _, _ => .inr none := rfl
  rw [hstep, hobj, hlist]; dsimp only; rw [hne]; rfl

private theorem ls_h_list_isEmpty {f pc addr : Nat} {prog : List JvmInstr} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokeinterface "java/util/Collection" "isEmpty" "()Z"))
    (hlist : getCollectionElems? jh addr "java/util/List" = some elems) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .i32 (if elems.isEmpty then 1 else 0) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokeinterface "java/util/Collection" "isEmpty" "()Z") ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh addr "java/util/List" with
      | some es => .inl (some ⟨pc + 1, .i32 (if es.isEmpty then 1 else 0) :: stk, locs, jh, ()⟩)
      | none =>
        match getCollectionElems? jh addr "java/util/Set" with
        | some es => .inl (some ⟨pc + 1, .i32 (if es.isEmpty then 1 else 0) :: stk, locs, jh, ()⟩)
        | none => .inr none := rfl
  rw [hstep, hlist]

private theorem ls_h_list_size {f pc addr : Nat} {prog : List JvmInstr} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokeinterface "java/util/List" "size" "()I"))
    (hlist : getCollectionElems? jh addr "java/util/List" = some elems) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .i32 (UInt32.ofNat elems.size) :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokeinterface "java/util/List" "size" "()I") ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh addr "java/util/List" with
      | some es => .inl (some ⟨pc + 1, .i32 (UInt32.ofNat es.size) :: stk, locs, jh, ()⟩)
      | none => .inr none := rfl
  rw [hstep, hlist]

private theorem ls_h_list_get {f pc addr idx : Nat} {prog : List JvmInstr}
    {elems : Array LineSegVal} {elem : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;"))
    (hlist : getCollectionElems? jh addr "java/util/List" = some elems)
    (hlt : idx < 2 ^ 31)
    (helem : elems[idx]? = some elem) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .i32 (UInt32.ofNat idx) :: .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, elem :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokeinterface "java/util/List" "get" "(I)Ljava/lang/Object;")
      ⟨pc, .i32 (UInt32.ofNat idx) :: .heapRef addr :: stk, locs, jh, ()⟩ =
      match some (UInt32.ofNat idx), getCollectionElems? jh addr "java/util/List" with
      | some vi, some es =>
        if vi.toBitVec.slt 0#32 = true then .inr none
        else match es[vi.toNat]? with
          | some e => .inl (some ⟨pc + 1, e :: stk, locs, jh, ()⟩)
          | none => .inr none
      | _, _ => .inr none := rfl
  rw [hstep, hlist]
  simp only [Jvm.ui32_slt_zero_of_lt idx hlt, ui32_ofNat_toNat_of_lt idx hlt,
    Bool.false_eq_true, ↓reduceIte, helem]

private theorem ls_h_list_first {f pc addr : Nat} {prog : List JvmInstr}
    {elems : Array LineSegVal} {elem : LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "kotlin/collections/CollectionsKt" "first"
      "(Ljava/util/List;)Ljava/lang/Object;"))
    (hlist : getCollectionElems? jh addr "java/util/List" = some elems)
    (helem : elems[0]? = some elem) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, elem :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokestatic "kotlin/collections/CollectionsKt" "first" "(Ljava/util/List;)Ljava/lang/Object;")
      ⟨pc, .heapRef addr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh addr "java/util/List" with
      | some es =>
        match es[0]? with
        | some e => .inl (some ⟨pc + 1, e :: stk, locs, jh, ()⟩)
        | none => .inr none
      | none => .inr none := rfl
  rw [hstep, hlist]
  dsimp only
  rw [helem]

private theorem ls_h_set_build {f pc setAddr : Nat} {prog : List JvmInstr} {elems : Array LineSegVal}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "kotlin/collections/SetsKt" "build"
      "(Ljava/util/Set;)Ljava/util/Set;"))
    (hset : getCollectionElems? jh setAddr "java/util/Set" = some elems) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog ⟨pc, .heapRef setAddr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog ⟨pc + 1, .heapRef setAddr :: stk, locs, jh, ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokestatic "kotlin/collections/SetsKt" "build" "(Ljava/util/Set;)Ljava/util/Set;")
      ⟨pc, .heapRef setAddr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh setAddr "java/util/Set" with
      | some _ => .inl (some ⟨pc + 1, .heapRef setAddr :: stk, locs, jh, ()⟩)
      | none => .inr none := rfl
  rw [hstep, hset]

private theorem ls_h_set_add_boxedIntOffset {f pc setAddr : Nat} {prog : List JvmInstr}
    {acc : List UInt64} {cell : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokeinterface "java/util/Set" "add" "(Ljava/lang/Object;)Z"))
    (hset : getCollectionElems? jh setAddr "java/util/Set" =
      some (Array.mk (acc.map boxIntOffset))) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, boxIntOffset cell :: .heapRef setAddr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1,
          .i32 (if acc.any (· == cell) then 0 else 1) :: stk,
          locs,
          if acc.any (· == cell) then jh
          else setCollectionElems jh setAddr "java/util/Set"
            (Array.mk ((insertU64 acc cell).map boxIntOffset)),
          ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokeinterface "java/util/Set" "add" "(Ljava/lang/Object;)Z")
      ⟨pc, boxIntOffset cell :: .heapRef setAddr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh setAddr "java/util/Set" with
      | some elems =>
        if !((boxIntOffset cell).equalsModeled jh (fun _ => true)) ||
            !(elems.toList.all (·.equalsModeled jh (fun _ => true))) then
          .inr none
        else
          let (added, elems') := setAddElem elems (boxIntOffset cell)
          if added then
            .inl (some ⟨pc + 1, .i32 1 :: stk, locs, setCollectionElems jh setAddr "java/util/Set" elems', ()⟩)
          else
            .inl (some ⟨pc + 1, .i32 0 :: stk, locs, jh, ()⟩)
      | none => .inr none := rfl
  rw [hstep, hset]
  have hall := boxedIntOffset_list_all_modeled jh acc
  have hadd := setAddElem_boxedIntOffset acc cell
  dsimp only
  rw [hall, hadd]
  dsimp only [boxIntOffset, Jvm.JvmVal.equalsModeled]
  cases acc.any (· == cell) <;> rfl

private theorem ls_h_cellIntersections_Wko1d7g {f pc setAddr : Nat} {prog : List JvmInstr}
    {acc : List UInt64} {pa pb : UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentKt"
      "cellIntersections-Wko1d7g" "(JJLjava/util/Set;)V"))
    (hset : getCollectionElems? jh setAddr "java/util/Set" =
      some (Array.mk (acc.map boxIntOffset))) :
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .heapRef setAddr :: .i64 pb :: .i64 pa :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, stk, locs,
          setCollectionElems jh setAddr "java/util/Set"
            (Array.mk ((insertAllU64 acc (so pa pb).toList).map boxIntOffset)),
          ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentKt"
        "cellIntersections-Wko1d7g" "(JJLjava/util/Set;)V")
      ⟨pc, .heapRef setAddr :: .i64 pb :: .i64 pa :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh setAddr "java/util/Set" with
      | some elems =>
        if !(elems.toList.all (·.equalsModeled jh (fun _ => true))) then .inr none
        else
          let elems' := (so pa pb).toList.foldl (fun cur cell => (setAddElem cur (boxIntOffset cell)).2) elems
          .inl (some ⟨pc + 1, stk, locs, setCollectionElems jh setAddr "java/util/Set" elems', ()⟩)
      | none => .inr none := rfl
  rw [hstep, hset]
  have hall := boxedIntOffset_list_all_modeled jh acc
  have hfold := foldl_setAddElem_boxedIntOffset acc (so pa pb).toList
  dsimp only
  rw [hall]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hfold]

private theorem ls_h_cellIntersections_list {f pc listAddr : Nat} {prog : List JvmInstr}
    {p : UInt64} {ps : List UInt64}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentKt"
      "cellIntersections" "(Ljava/util/List;)Ljava/util/Set;"))
    (hlist : getCollectionElems? jh listAddr "java/util/List" =
      some (Array.mk ((p :: ps).map boxOffset))) :
    let out : Array LineSegVal := Array.mk ((dedupU64 (lo (p :: ps))).map boxIntOffset)
    let (setAddr, h') := allocCollection jh "java/util/Set" out
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .heapRef listAddr :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .heapRef setAddr :: stk, locs, h', ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentKt"
        "cellIntersections" "(Ljava/util/List;)Ljava/util/Set;")
      ⟨pc, .heapRef listAddr :: stk, locs, jh, ()⟩ =
      match getCollectionElems? jh listAddr "java/util/List" with
      | some elems =>
        match elems.toList.mapM (fun | .ext (.boxedOffset v) => some v | _ => none) with
        | some pts =>
          if pts.isEmpty then .inr none
          else
            let out := Array.mk ((dedupU64 (lo pts)).map boxIntOffset)
            let (setAddr, h') := allocCollection jh "java/util/Set" out
            .inl (some ⟨pc + 1, .heapRef setAddr :: stk, locs, h', ()⟩)
        | none => .inr none
      | none => .inr none := rfl
  rw [hstep, hlist]
  dsimp only
  rw [mapM_boxedOffset (p :: ps)]
  rfl

private theorem ls_h_rayMarch {f pc : Nat} {prog : List JvmInstr}
    {sx sy ex ey : Float} {cx cy ex' ey' : UInt32}
    {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hget : prog[pc]? = some (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentLeanKt"
      "f_Geometry_rayMarchSegmentCoords" "(DDDDIIII)[Ljava/lang/Object;"))
    (hbound : 2 + (Geometry.absInt (ex'.toInt32 - cx.toInt32) +
      Geometry.absInt (ey'.toInt32 - cy.toInt32) + 2).toNat < 2 ^ 31) :
    let coords := rm sx sy ex ey cx.toInt32 cy.toInt32 ex'.toInt32 ey'.toInt32
    let pairs : Array LineSegVal := Array.mk (coords.toList.map fun (x, y) =>
      Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))
    let (addr, h') := jh.alloc (.objArray "java/lang/Object" pairs)
    Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) (f + 1) prog
        ⟨pc, .i32 ey' :: .i32 ex' :: .i32 cy :: .i32 cx ::
          .f64 ey :: .f64 ex :: .f64 sy :: .f64 sx :: stk, locs, jh, ()⟩ =
      Jvm.runJvmRes (mkLineSegHooks hc rm fl so lo) f prog
        ⟨pc + 1, .heapRef addr :: stk, locs, h', ()⟩ := by
  rw [Jvm.runJvmRes_nonbranch _ f prog _ _ hget rfl]
  have hstep : Jvm.stepInstr (mkLineSegHooks hc rm fl so lo)
      (.invokestatic "com/alexvanyo/composelife/geometry/LineSegmentLeanKt"
        "f_Geometry_rayMarchSegmentCoords" "(DDDDIIII)[Ljava/lang/Object;")
      ⟨pc, .i32 ey' :: .i32 ex' :: .i32 cy :: .i32 cx ::
        .f64 ey :: .f64 ex :: .f64 sy :: .f64 sx :: stk, locs, jh, ()⟩ =
      if !(2 + (Geometry.absInt (ex'.toInt32 - cx.toInt32) +
          Geometry.absInt (ey'.toInt32 - cy.toInt32) + 2).toNat < 2 ^ 31) then
        .inr none
      else
        let coords := rm sx sy ex ey cx.toInt32 cy.toInt32 ex'.toInt32 ey'.toInt32
        let pairs := Array.mk (coords.toList.map fun (x, y) =>
          Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))
        let (addr, h') := jh.alloc (.objArray "java/lang/Object" pairs)
        .inl (some ⟨pc + 1, .heapRef addr :: stk, locs, h', ()⟩) := rfl
  rw [hstep]
  simp only [hbound, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

end HookStepLemmas

/-! ### LineSegmentPath data class & init guard -/

theorem lineSegmentPath_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lineSegHooks 10 LineSegmentPath_clinit_prog (initLineSegState []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? pathCls "$stable" = some (.i32 8) :=
  ⟨_, rfl, rfl⟩

theorem lineSegmentPath_init_empty_throws :
    let (listAddr, h0) := allocCollection {} "java/util/List" #[]
    let (selfAddr, h1) := h0.alloc (.instance pathCls [])
    Jvm.runJvm lineSegHooks 40 LineSegmentPath_init_prog
      (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr)] h1) = none := rfl

/-- Universally quantified `LineSegmentPath.<init>`: succeeds for ANY non-empty backing `elems`. -/
theorem lineSegmentPath_init_nonempty_equiv (elems : Array LineSegVal) (hne : elems.isEmpty = false) :
    let (listAddr, h0) := allocCollection {} "java/util/List" elems
    let (selfAddr, h1) := h0.alloc (.instance pathCls [])
    ∃ endSt,
      Jvm.runJvmRes lineSegHooks 40 LineSegmentPath_init_prog
        (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr)] h1) = some (.unit, endSt) ∧
      heapGetField? endSt.jvmHeap selfAddr pathCls "points" = some (.heapRef listAddr) := by
  dsimp only [allocCollection]
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls []], statics := [] }
  have hrun : Jvm.runJvmRes lineSegHooks 40 LineSegmentPath_init_prog
      (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1) =
      some (.unit, ⟨28, [], (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals,
        { objects := #[.objArray "java/lang/Object" elems,
            .instance "java/util/List" [("arr", .heapRef 0)],
            .instance pathCls [("points", .heapRef 1)]], statics := [] }, ()⟩) := by
    have h0_14 : Jvm.runJvmRes lineSegHooks 40 LineSegmentPath_init_prog
        (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1) =
        Jvm.runJvmRes lineSegHooks 26 LineSegmentPath_init_prog
          ⟨14, [.i32 (if elems.isEmpty then 1 else 0)],
            (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals,
            { objects := #[.objArray "java/lang/Object" elems,
                .instance "java/util/List" [("arr", .heapRef 0)],
                .instance pathCls [("points", .heapRef 1)]], statics := [] }, ()⟩ := rfl
    rw [h0_14, hne]
    rfl
  exact ⟨_, hrun, rfl⟩

theorem lineSegmentPath_getPoints_equiv (pts : LineSegVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    Jvm.runJvm lineSegHooks 10 LineSegmentPath_getPoints_prog
      (initLineSegState [(0, .heapRef selfAddr)] h) = some pts := rfl

theorem lineSegmentPath_component1_equiv (pts : LineSegVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    Jvm.runJvm lineSegHooks 10 LineSegmentPath_component1_prog
      (initLineSegState [(0, .heapRef selfAddr)] h) = some pts := rfl

theorem lineSegmentPath_copy_empty_throws (selfPts : LineSegVal) :
    let (listAddr, h0) := allocCollection {} "java/util/List" #[]
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", selfPts)])
    Jvm.runJvm lineSegHooks 20 LineSegmentPath_copy_prog
      (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr)] h1) = none := rfl

/-- Universally quantified `LineSegmentPath.copy`: succeeds for ANY non-empty `elems`. -/
theorem lineSegmentPath_copy_nonempty_equiv (selfPts : LineSegVal) (elems : Array LineSegVal)
    (hne : elems.isEmpty = false) :
    let (listAddr, h0) := allocCollection {} "java/util/List" elems
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", selfPts)])
    ∃ newAddr endSt,
      Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_prog
        (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr)] h1) =
        some (.heapRef newAddr, endSt) ∧
      heapGetField? endSt.jvmHeap newAddr pathCls "points" = some (.heapRef listAddr) := by
  dsimp only [allocCollection]
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", selfPts)]], statics := [] }
  let h2 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", selfPts)],
        .instance pathCls []], statics := [] }
  let h3 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", selfPts)],
        .instance pathCls [("points", .heapRef 1)]], statics := [] }
  have hrun : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_prog
      (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1) =
      some (.heapRef 3, ⟨7, [.heapRef 3], (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h3, ()⟩) := by
    have h0_6 : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_prog
        (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1) =
        Jvm.runJvmRes lineSegHooks 14 LineSegmentPath_copy_prog
          ⟨6, [.heapRef 1, .heapRef 3, .heapRef 3],
            (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h2, ()⟩ := rfl
    rw [h0_6]
    have hstep6 : Jvm.stepInstr lineSegHooks (.invokespecial pathCls "<init>" "(Ljava/util/List;)V")
        ⟨6, [.heapRef 1, .heapRef 3, .heapRef 3],
          (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h2, ()⟩ =
        .inl (some ⟨7, [.heapRef 3], (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h3, ()⟩) := by
      have hstep6' : Jvm.stepInstr lineSegHooks (.invokespecial pathCls "<init>" "(Ljava/util/List;)V")
          ⟨6, [.heapRef 1, .heapRef 3, .heapRef 3],
            (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h2, ()⟩ =
          if elems.isEmpty then .inr none
          else .inl (some ⟨7, [.heapRef 3], (initLineSegState [(0, .heapRef 2), (1, .heapRef 1)] h1).locals, h3, ()⟩) := rfl
      rw [hstep6', hne]; rfl
    rw [ls_nonbranch (prog := LineSegmentPath_copy_prog) (pc := 6) rfl rfl hstep6]
    exact ls_areturn (prog := LineSegmentPath_copy_prog) (pc := 7) rfl
  exact ⟨3, _, hrun, rfl⟩

/-- Universally quantified `LineSegmentPath.copy$default` with mask bit 0 set (defaults to `this.points`). -/
theorem lineSegmentPath_copy_default_equiv (elems : Array LineSegVal) (hne : elems.isEmpty = false)
    (arg1 : LineSegVal := .null) :
    let (listAddr, h0) := allocCollection {} "java/util/List" elems
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", .heapRef listAddr)])
    ∃ newAddr endSt,
      Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
        (initLineSegState [(0, .heapRef selfAddr), (1, arg1), (2, .i32 1)] h1) =
        some (.heapRef newAddr, endSt) ∧
      heapGetField? endSt.jvmHeap newAddr pathCls "points" = some (.heapRef listAddr) := by
  dsimp only [allocCollection]
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", .heapRef 1)]], statics := [] }
  let h2 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" elems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", .heapRef 1)],
        .instance pathCls [("points", .heapRef 1)]], statics := [] }
  let locs9 := Jvm.setLocal (initLineSegState [(0, .heapRef 2), (1, arg1), (2, .i32 1)] h1).locals 1 (.heapRef 1)
  have hrun : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
      (initLineSegState [(0, .heapRef 2), (1, arg1), (2, .i32 1)] h1) =
      some (.heapRef 3, ⟨10, [.heapRef 3], locs9, h2, ()⟩) := by
    have h0_9 : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
        (initLineSegState [(0, .heapRef 2), (1, arg1), (2, .i32 1)] h1) =
        Jvm.runJvmRes lineSegHooks 11 LineSegmentPath_copy_default_prog
          ⟨9, [.heapRef 1, .heapRef 2], locs9, h1, ()⟩ := rfl
    rw [h0_9]
    have hstep9 : Jvm.stepInstr lineSegHooks (.invokevirtual pathCls "copy"
        "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;")
        ⟨9, [.heapRef 1, .heapRef 2], locs9, h1, ()⟩ =
        .inl (some ⟨10, [.heapRef 3], locs9, h2, ()⟩) := by
      have hstep9' : Jvm.stepInstr lineSegHooks (.invokevirtual pathCls "copy"
          "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;")
          ⟨9, [.heapRef 1, .heapRef 2], locs9, h1, ()⟩ =
          if elems.isEmpty then .inr none
          else .inl (some ⟨10, [.heapRef 3], locs9, h2, ()⟩) := rfl
      rw [hstep9', hne]; rfl
    rw [ls_nonbranch (prog := LineSegmentPath_copy_default_prog) (pc := 9) rfl rfl hstep9]
    exact ls_areturn (prog := LineSegmentPath_copy_default_prog) (pc := 10) rfl
  exact ⟨3, _, hrun, rfl⟩

/-- Universally quantified `LineSegmentPath.copy$default` with mask bit 0 clear (overrides `points`). -/
theorem lineSegmentPath_copy_default_override_equiv (selfPts : LineSegVal)
    (newElems : Array LineSegVal) (hne : newElems.isEmpty = false) :
    let (listAddr, h0) := allocCollection {} "java/util/List" newElems
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", selfPts)])
    ∃ newAddr endSt,
      Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
        (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef listAddr), (2, .i32 0)] h1) =
        some (.heapRef newAddr, endSt) ∧
      heapGetField? endSt.jvmHeap newAddr pathCls "points" = some (.heapRef listAddr) := by
  dsimp only [allocCollection]
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" newElems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", selfPts)]], statics := [] }
  let h2 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" newElems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", selfPts)],
        .instance pathCls [("points", .heapRef 1)]], statics := [] }
  let locs0 := (initLineSegState [(0, .heapRef 2), (1, .heapRef 1), (2, .i32 0)] h1).locals
  have hrun : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
      (initLineSegState [(0, .heapRef 2), (1, .heapRef 1), (2, .i32 0)] h1) =
      some (.heapRef 3, ⟨10, [.heapRef 3], locs0, h2, ()⟩) := by
    have h0_9 : Jvm.runJvmRes lineSegHooks 20 LineSegmentPath_copy_default_prog
        (initLineSegState [(0, .heapRef 2), (1, .heapRef 1), (2, .i32 0)] h1) =
        Jvm.runJvmRes lineSegHooks 14 LineSegmentPath_copy_default_prog
          ⟨9, [.heapRef 1, .heapRef 2], locs0, h1, ()⟩ := rfl
    rw [h0_9]
    have hstep9 : Jvm.stepInstr lineSegHooks (.invokevirtual pathCls "copy"
        "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;")
        ⟨9, [.heapRef 1, .heapRef 2], locs0, h1, ()⟩ =
        .inl (some ⟨10, [.heapRef 3], locs0, h2, ()⟩) := by
      have hstep9' : Jvm.stepInstr lineSegHooks (.invokevirtual pathCls "copy"
          "(Ljava/util/List;)Lcom/alexvanyo/composelife/geometry/LineSegmentPath;")
          ⟨9, [.heapRef 1, .heapRef 2], locs0, h1, ()⟩ =
          if newElems.isEmpty then .inr none
          else .inl (some ⟨10, [.heapRef 3], locs0, h2, ()⟩) := rfl
      rw [hstep9', hne]; rfl
    rw [ls_nonbranch (prog := LineSegmentPath_copy_default_prog) (pc := 9) rfl rfl hstep9]
    exact ls_areturn (prog := LineSegmentPath_copy_default_prog) (pc := 10) rfl
  exact ⟨3, _, hrun, rfl⟩

theorem lineSegmentPath_toString_equiv (s : String) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", .str s)])
    Jvm.runJvm lineSegHooks 10 LineSegmentPath_toString_prog
      (initLineSegState [(0, .heapRef selfAddr)] h) = some (.str ("LineSegmentPath(points=" ++ s ++ ")")) := rfl

private theorem ls_runJvm_eq_map_fst {hooks : Jvm.JvmHooks LineSegExt Unit}
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none := by
        intro v t e
        dsimp [lineSegHooks, mkLineSegHooks, Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none := by
        intro v t e
        dsimp [lineSegHooks, mkLineSegHooks, Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
        cases hv : Jvm.JvmVal.asI32? v with
        | none => rfl
        | some x => by_cases hx : (x == 0) = true <;> simp [Jvm.defaultIteVal, hx] <;> split <;> rfl)
    (fuel : Nat) (prog : List JvmInstr) (st : LineSegState) :
    Jvm.runJvm hooks fuel prog st = (Jvm.runJvmRes hooks fuel prog st).map Prod.fst :=
  Jvm.runJvm_eq_runJvmRes hooks hiteZ hiteNZ fuel prog st

theorem lineSegmentPath_hashCode_equiv (hashCodeFn : LineSegVal → UInt32) (pts : LineSegVal)
    (href : Jvm.JvmVal.isRef pts = true) (hnn : Jvm.JvmVal.isNull pts = false) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    Jvm.runJvm (mkLineSegHooks hashCodeFn) 10 LineSegmentPath_hashCode_prog
      (initLineSegState [(0, .heapRef selfAddr)] h) = some (.i32 (hashCodeFn pts)) := by
  let h : Jvm.JvmHeap LineSegExt := { objects := #[.instance pathCls [("points", pts)]], statics := [] }
  let locs := (initLineSegState [(0, .heapRef 0)] h).locals
  let prog := LineSegmentPath_hashCode_prog
  dsimp only [Jvm.JvmHeap.alloc]
  rw [ls_runJvm_eq_map_fst]
  change (Jvm.runJvmRes (mkLineSegHooks hashCodeFn) 10 prog ⟨0, [], locs, h, ()⟩).map Prod.fst = _
  rw [ls_aload (prog := prog) (pc := 0) rfl]
  rw [show locs 0 = .heapRef 0 from rfl]
  rw [ls_h_getfield_points (prog := prog) (pc := 1) rfl rfl]
  rw [ls_h_hashCode (prog := prog) (pc := 2) rfl href hnn]
  rfl

theorem lineSegmentPath_equals_refl (pts : LineSegVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    Jvm.runJvm lineSegHooks 20 LineSegmentPath_equals_prog
      (initLineSegState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] h) = some (.i32 1) := rfl

/-- Universally quantified `LineSegmentPath.equals` on two distinct instances with arbitrary modeled fields. -/
theorem lineSegmentPath_equals_distinct (h0 : Jvm.JvmHeap LineSegExt) (v1 v2 : LineSegVal)
    (hv1 : v1.equalsModeled h0 (fun _ => true) = true)
    (hv2 : v2.equalsModeled h0 (fun _ => true) = true) :
    let (a1, h1) := h0.alloc (.instance pathCls [("points", v1)])
    let (a2, h2) := h1.alloc (.instance pathCls [("points", v2)])
    Jvm.runJvm lineSegHooks 30 LineSegmentPath_equals_prog
      (initLineSegState [(0, .heapRef a1), (1, .heapRef a2)] h2) =
      some (.i32 (if Jvm.JvmVal.beqVal (fun a b => a == b) v1 v2 then 1 else 0)) := by
  let a1 := h0.objects.size
  let h1 := (h0.alloc (.instance pathCls [("points", v1)])).2
  let a2 := h1.objects.size
  let h2 := (h1.alloc (.instance pathCls [("points", v2)])).2
  let prog := LineSegmentPath_equals_prog
  let locs0 := (initLineSegState [(0, .heapRef a1), (1, .heapRef a2)] h2).locals
  have ha1_ne_a2 : a1 ≠ a2 := by
    have : a2 = a1 + 1 := by simp [a1, a2, h1, Jvm.JvmHeap.alloc]
    omega
  have ha1_beq : (a1 == a2) = false := beq_false_of_ne ha1_ne_a2
  have hg1_h1 : h1.get? a1 = some (.instance pathCls [("points", v1)]) :=
    Jvm.jvmHeap_get?_alloc_self h0 _
  have hg1_h2 : h2.get? a1 = some (.instance pathCls [("points", v1)]) := by
    rw [Jvm.jvmHeap_get?_alloc_old h1 _ (by simp [a1, h1, Jvm.JvmHeap.alloc])]
    exact hg1_h1
  have hg2_h2 : h2.get? a2 = some (.instance pathCls [("points", v2)]) :=
    Jvm.jvmHeap_get?_alloc_self h1 _
  have hv1_h2 : v1.equalsModeled h2 (fun _ => true) = true :=
    Jvm.jvmVal_equalsModeled_alloc _ v1 (Jvm.jvmVal_equalsModeled_alloc _ v1 hv1)
  have hv2_h2 : v2.equalsModeled h2 (fun _ => true) = true :=
    Jvm.jvmVal_equalsModeled_alloc _ v2 (Jvm.jvmVal_equalsModeled_alloc _ v2 hv2)
  dsimp only [Jvm.JvmHeap.alloc]
  rw [ls_runJvm_eq_map_fst]
  change (Jvm.runJvmRes lineSegHooks 30 prog ⟨0, [], locs0, h2, ()⟩).map Prod.fst = _
  rw [ls_aload (prog := prog) (pc := 0) rfl, show locs0 0 = .heapRef a1 from rfl]
  rw [ls_aload (prog := prog) (pc := 1) rfl, show locs0 1 = .heapRef a2 from rfl]
  rw [ls_if_acmpne (prog := prog) (pc := 2) (target := 5) rfl ha1_beq]
  rw [ls_aload (prog := prog) (pc := 5) rfl, show locs0 1 = .heapRef a2 from rfl]
  have h6 : Jvm.stepInstr lineSegHooks (.instanceof pathCls) ⟨6, [.heapRef a2], locs0, h2, ()⟩ =
      .inl (some ⟨7, [.i32 1], locs0, h2, ()⟩) := by
    dsimp only [Jvm.stepInstr, Jvm.evalInstanceOf?, Jvm.JvmHeap.checkInstanceOf]
    rw [hg2_h2]; rfl
  rw [ls_nonbranch (prog := prog) (pc := 6) rfl rfl h6]
  rw [ls_ifne (prog := prog) (pc := 7) (target := 10) rfl rfl]
  simp only [show ((1 : UInt32) == 0) = false from rfl, Bool.not_false, ↓reduceIte]
  rw [ls_aload (prog := prog) (pc := 10) rfl, show locs0 1 = .heapRef a2 from rfl]
  have h11 : Jvm.stepInstr lineSegHooks (.checkcast pathCls) ⟨11, [.heapRef a2], locs0, h2, ()⟩ =
      .inl (some ⟨12, [.heapRef a2], locs0, h2, ()⟩) := by
    unfold Jvm.stepInstr
    simp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf, hg2_h2]
    rfl
  rw [ls_nonbranch (prog := prog) (pc := 11) rfl rfl h11]
  rw [ls_astore (prog := prog) (pc := 12) rfl]
  rw [ls_aload (prog := prog) (pc := 13) rfl]
  rw [show Jvm.setLocal locs0 2 (.heapRef a2) 0 = .heapRef a1 from rfl]
  rw [ls_h_getfield_points (prog := prog) (pc := 14) rfl hg1_h2]
  rw [ls_aload (prog := prog) (pc := 15) rfl]
  rw [show Jvm.setLocal locs0 2 (.heapRef a2) 2 = .heapRef a2 from rfl]
  rw [ls_h_getfield_points (prog := prog) (pc := 16) rfl hg2_h2]
  have hbeq_self : (fun e : LineSegExt => lineSegHooks.beqExt e e) = (fun _ => true) :=
    funext fun e => beq_self_eq_true e
  have hm1 : v1.equalsModeled h2 (fun e => lineSegHooks.beqExt e e) = true := by
    rw [hbeq_self]; exact hv1_h2
  have hm2 : v2.equalsModeled h2 (fun e => lineSegHooks.beqExt e e) = true := by
    rw [hbeq_self]; exact hv2_h2
  have h17 := Jvm.stepInstr_areEqual lineSegHooks (pc := 17)
    (stkRest := []) (locs := Jvm.setLocal locs0 2 (.heapRef a2)) (jh := h2) (hp := ()) hm1 hm2
  rw [ls_nonbranch (prog := prog) (pc := 17) rfl rfl h17]
  rw [show lineSegHooks.beqExt = (fun a b => a == b) from rfl]
  cases hEq : Jvm.JvmVal.beqVal (fun a b => a == b) v1 v2
  · rfl
  · rfl

theorem lineSegmentPath_equals_null (pts : LineSegVal) :
    let (selfAddr, h) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    Jvm.runJvm lineSegHooks 20 LineSegmentPath_equals_prog
      (initLineSegState [(0, .heapRef selfAddr), (1, .null)] h) = some (.i32 0) := rfl

theorem lineSegmentPath_equals_other_class (pts : LineSegVal) (otherCls : String) (hne : otherCls ≠ pathCls) :
    let (a1, h1) := ({} : Jvm.JvmHeap LineSegExt).alloc (.instance pathCls [("points", pts)])
    let (a2, h2) := h1.alloc (.instance otherCls [])
    Jvm.runJvm lineSegHooks 20 LineSegmentPath_equals_prog
      (initLineSegState [(0, .heapRef a1), (1, .heapRef a2)] h2) = some (.i32 0) := by
  have hneq : (otherCls == pathCls) = false := beq_false_of_ne hne
  have hobj : (pathCls == otherCls) = false := beq_false_of_ne hne.symm
  let prog := LineSegmentPath_equals_prog
  let h : Jvm.JvmHeap LineSegExt := { objects := #[.instance pathCls [("points", pts)], .instance otherCls []], statics := [] }
  let locs := (initLineSegState [(0, .heapRef 0), (1, .heapRef 1)] h).locals
  dsimp only [Jvm.JvmHeap.alloc]
  rw [ls_runJvm_eq_map_fst]
  change (Jvm.runJvmRes lineSegHooks 20 prog ⟨0, [], locs, h, ()⟩).map Prod.fst = _
  rw [ls_aload (prog := prog) (pc := 0) rfl, show locs 0 = .heapRef 0 from rfl]
  rw [ls_aload (prog := prog) (pc := 1) rfl, show locs 1 = .heapRef 1 from rfl]
  rw [ls_if_acmpne (prog := prog) (pc := 2) (target := 5) rfl rfl]
  rw [ls_aload (prog := prog) (pc := 5) rfl, show locs 1 = .heapRef 1 from rfl]
  have h6 : Jvm.stepInstr lineSegHooks (.instanceof pathCls) ⟨6, [.heapRef 1], locs, h, ()⟩ =
      .inl (some ⟨7, [.i32 0], locs, h, ()⟩) := by
    have h6' : Jvm.stepInstr lineSegHooks (.instanceof pathCls) ⟨6, [.heapRef 1], locs, h, ()⟩ =
        .inl (some ⟨7, [.i32 (if (pathCls == otherCls || false || lineSegHooks.isSubtypeOf otherCls pathCls) then 1 else 0)],
          locs, h, ()⟩) := rfl
    have hsub : lineSegHooks.isSubtypeOf otherCls pathCls = false := by
      change (otherCls == pathCls ||
        (otherCls == "java/util/List" && pathCls == "java/util/Collection") ||
        (otherCls == "java/util/Set" && pathCls == "java/util/Collection") ||
        pathCls == "java/lang/Object") = false
      rw [hneq]; simp [pathCls]
    rw [h6', hobj, hsub]; rfl
  rw [ls_nonbranch (prog := prog) (pc := 6) rfl rfl h6]
  rw [ls_ifne (prog := prog) (pc := 7) (target := 10) rfl rfl]
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [ls_iconst (prog := prog) (pc := 8) rfl]
  rfl

/-! ### LineSegmentKt.cellIntersections(List<Offset>) — universally quantified -/

theorem lineSegment_cellIntersections_empty_throws
    (floorFn : UInt64 → UInt64) (segOracle : UInt64 → UInt64 → Array UInt64) :
    let (listAddr, h) := allocCollection {} "java/util/List" #[]
    Jvm.runJvm (mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)) 40
      LineSegmentKt_cellIntersections_prog
      (initLineSegState [(0, .heapRef listAddr)] h) = none := rfl

private def segmentsFromIdx (segOracle : UInt64 → UInt64 → Array UInt64)
    (pts : List UInt64) : Nat → List UInt64 → List UInt64
  | i, acc =>
    if h : i + 1 < pts.length then
      segmentsFromIdx segOracle pts (i + 1) (insertAllU64 acc (segOracle pts[i] pts[i + 1]).toList)
    else acc
termination_by i => pts.length - i

private theorem segmentsFromIdx_eq_consecutiveSegmentsModel
    (segOracle : UInt64 → UInt64 → Array UInt64) (pts : List UInt64) (i : Nat) (acc : List UInt64) :
    segmentsFromIdx segOracle pts i acc =
      consecutiveSegmentsModel segOracle acc (pts.drop i) := by
  induction n : pts.length - i generalizing i acc with
  | zero =>
    unfold segmentsFromIdx
    have hge : ¬ (i + 1 < pts.length) := by omega
    simp only [hge, ↓reduceDIte]
    cases hd : pts.drop i with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => rfl
      | cons b rest =>
        have hlen := congrArg List.length hd
        simp at hlen
        omega
  | succ k ih =>
    unfold segmentsFromIdx
    by_cases hlt : i + 1 < pts.length
    · simp only [hlt, ↓reduceDIte]
      have hdrop : pts.drop i = pts[i] :: pts[i + 1] :: pts.drop (i + 2) := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hlt]
      rw [hdrop, consecutiveSegmentsModel]
      have hdrop1 : pts.drop (i + 1) = pts[i + 1] :: pts.drop (i + 2) :=
        List.drop_eq_getElem_cons hlt
      rw [← hdrop1]
      exact ih (i + 1) _ (by omega)
    · simp only [hlt, ↓reduceDIte]
      have hdrop : pts.drop i = [pts[i]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [hdrop, consecutiveSegmentsModel]

private theorem lineSegment_cellIntersections_loop
    (floorFn : UInt64 → UInt64)
    (segOracle : UInt64 → UInt64 → Array UInt64)
    (pts : List UInt64) (hlen : pts.length < 2 ^ 31) (hne : 1 ≤ pts.length)
    (listAddr setAddr : Nat)
    (i : Nat) (hi : i ≤ pts.length - 1)
    (acc : List UInt64)
    (h : Jvm.JvmHeap LineSegExt) (locs : Nat → LineSegVal)
    (hlist : getCollectionElems? h listAddr "java/util/List" = some (Array.mk (pts.map boxOffset)))
    (hset : getCollectionElems? h setAddr "java/util/Set" = some (Array.mk (acc.map boxIntOffset)))
    (hset_inst : ∃ arrAddr, h.get? setAddr = some (.instance "java/util/Set" [("arr", .heapRef arrAddr)]) ∧
      h.get? arrAddr = some (.objArray "java/lang/Object" (Array.mk (acc.map boxIntOffset))) ∧
      arrAddr ≠ setAddr ∧ arrAddr ≠ listAddr ∧
      (∀ la, heapGetField? h listAddr "java/util/List" "arr" = some (.heapRef la) → arrAddr ≠ la))
    (hl0 : locs 0 = .heapRef listAddr)
    (hl1 : locs 1 = .heapRef setAddr)
    (hl2 : locs 2 = .heapRef setAddr)
    (hl4 : locs 4 = .i32 (UInt32.ofNat i))
    (hl5 : locs 5 = .i32 (UInt32.ofNat (pts.length - 1)))
    (extraFuel : Nat) :
    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
    ∃ h_end locs_end,
      Jvm.runJvmRes hooks (((pts.length - 1) - i) * 19 + 3 + extraFuel)
        LineSegmentKt_cellIntersections_prog
        ⟨34, [], locs, h, ()⟩ =
        Jvm.runJvmRes hooks extraFuel LineSegmentKt_cellIntersections_prog
          ⟨53, [], locs_end, h_end, ()⟩ ∧
      getCollectionElems? h_end listAddr "java/util/List" = some (Array.mk (pts.map boxOffset)) ∧
      getCollectionElems? h_end setAddr "java/util/Set" =
        some (Array.mk ((segmentsFromIdx segOracle pts i acc).map boxIntOffset)) ∧
      locs_end 0 = .heapRef listAddr ∧
      locs_end 1 = .heapRef setAddr ∧
      locs_end 2 = .heapRef setAddr := by
  let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
  let prog := LineSegmentKt_cellIntersections_prog
  induction rem : (pts.length - 1) - i generalizing i acc h locs with
  | zero =>
    have hnot : ¬ (i + 1 < pts.length) := by omega
    have hseg : segmentsFromIdx segOracle pts i acc = acc := by
      unfold segmentsFromIdx; simp only [hnot, ↓reduceDIte]
    refine ⟨h, locs, ?_, hlist, by rw [hseg]; exact hset, hl0, hl1, hl2⟩
    have hf : 0 * 19 + 3 + extraFuel = extraFuel + 1 + 1 + 1 := by omega
    rw [hf]
    rw [ls_iload (prog := prog) (pc := 34) rfl, hl4]
    rw [ls_iload (prog := prog) (pc := 35) rfl, hl5]
    rw [ls_if_icmpge (prog := prog) (pc := 36) (target := 53) rfl]
    rw [ui32_sle_iff_le_of_lt i (pts.length - 1) (by omega) (by omega)]
    have hle : pts.length - 1 ≤ i := by omega
    simp only [hle, decide_true, ↓reduceIte]
    rfl
  | succ k ih =>
    have hilt : i + 1 < pts.length := by omega
    have hi_lt : i < pts.length := by omega
    have hseg : segmentsFromIdx segOracle pts i acc =
        segmentsFromIdx segOracle pts (i + 1) (insertAllU64 acc (segOracle pts[i] pts[i + 1]).toList) := by
      conv => lhs; unfold segmentsFromIdx
      simp only [hilt, ↓reduceDIte]
    rcases hset_inst with ⟨setArrAddr, hsetObj, hsetArr, hne_sa, hne_la, hne_listArr⟩
    let acc' := insertAllU64 acc (segOracle pts[i] pts[i + 1]).toList
    let h' := setCollectionElems h setAddr "java/util/Set" (Array.mk (acc'.map boxIntOffset))
    have hset_upd := setCollectionElems_get_self (elems' := Array.mk (acc'.map boxIntOffset))
      hsetObj hsetArr hne_sa
    have hset'_col : getCollectionElems? h' setAddr "java/util/Set" =
        some (Array.mk (acc'.map boxIntOffset)) :=
      getCollectionElems?_of_parts hset_upd.1 hset_upd.2
    have hlist'_col : getCollectionElems? h' listAddr "java/util/List" =
        some (Array.mk (pts.map boxOffset)) := by
      have hgf_set : heapGetField? h setAddr "java/util/Set" "arr" = some (.heapRef setArrAddr) := by
        simp [heapGetField?, hsetObj, Jvm.HeapObj.getField?]
      have hh' : h' = h.set setArrAddr (.objArray "java/lang/Object" (Array.mk (acc'.map boxIntOffset))) := by
        simp [h', setCollectionElems, hgf_set]
      dsimp only [getCollectionElems?, heapGetField?] at hlist ⊢
      rw [hh', Jvm.jvmHeap_get?_set_ne _ _ hne_la.symm]
      cases hgl : h.get? listAddr with
      | none => simp [hgl] at hlist
      | some lobj =>
        simp only [hgl] at hlist ⊢
        cases hgf : lobj.getField? (fun a b => a == b) "java/util/List" "arr" with
        | none => simp [hgf] at hlist
        | some v =>
          cases v with
          | heapRef la =>
            have hne_la' : setArrAddr ≠ la := hne_listArr la (by simp [heapGetField?, hgl, hgf])
            simp only [hgf] at hlist ⊢
            rw [Jvm.jvmHeap_get?_set_ne _ _ hne_la'.symm]
            exact hlist
          | _ => simp [hgf] at hlist
    have hlistArr_pres : ∀ la, heapGetField? h' listAddr "java/util/List" "arr" = some (.heapRef la) →
        setArrAddr ≠ la := by
      intro la hla
      have hgf_set : heapGetField? h setAddr "java/util/Set" "arr" = some (.heapRef setArrAddr) := by
        simp [heapGetField?, hsetObj, Jvm.HeapObj.getField?]
      have hh' : h' = h.set setArrAddr (.objArray "java/lang/Object" (Array.mk (acc'.map boxIntOffset))) := by
        simp [h', setCollectionElems, hgf_set]
      apply hne_listArr la
      dsimp only [heapGetField?] at hla ⊢
      rw [hh', Jvm.jvmHeap_get?_set_ne _ _ hne_la.symm] at hla
      exact hla
    let locs' := Jvm.setLocal locs 4 (.i32 (UInt32.ofNat (i + 1)))
    have hstep_body :
        Jvm.runJvmRes hooks ((k + 1) * 19 + 3 + extraFuel) prog ⟨34, [], locs, h, ()⟩ =
        Jvm.runJvmRes hooks (k * 19 + 3 + extraFuel) prog ⟨34, [], locs', h', ()⟩ := by
      have hf : (k + 1) * 19 + 3 + extraFuel =
          (k * 19 + 3 + extraFuel) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [hf]
      rw [ls_iload (prog := prog) (pc := 34) rfl, hl4]
      rw [ls_iload (prog := prog) (pc := 35) rfl, hl5]
      rw [ls_if_icmpge (prog := prog) (pc := 36) (target := 53) rfl]
      rw [ui32_sle_iff_le_of_lt i (pts.length - 1) (by omega) (by omega)]
      have hnotle : ¬ (pts.length - 1 ≤ i) := by omega
      simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ls_aload (prog := prog) (pc := 37) rfl, hl0]
      rw [ls_iload (prog := prog) (pc := 38) rfl, hl4]
      rw [ls_h_list_get (prog := prog) (pc := 39) (elem := boxOffset pts[i]) rfl hlist (by omega) (by simp [hi_lt])]
      rw [ls_h_checkcast_offset (prog := prog) (pc := 40) rfl]
      rw [ls_h_offset_unbox (prog := prog) (pc := 41) rfl]
      rw [ls_aload (prog := prog) (pc := 42) rfl, hl0]
      rw [ls_iload (prog := prog) (pc := 43) rfl, hl4]
      rw [ls_iconst (prog := prog) (pc := 44) rfl]
      rw [ls_iadd (prog := prog) (pc := 45) rfl, ui32_ofNat_add_one]
      rw [ls_h_list_get (prog := prog) (pc := 46) (elem := boxOffset pts[i + 1]) rfl hlist (by omega) (by simp [hilt])]
      rw [ls_h_checkcast_offset (prog := prog) (pc := 47) rfl]
      rw [ls_h_offset_unbox (prog := prog) (pc := 48) rfl]
      rw [ls_aload (prog := prog) (pc := 49) rfl, hl2]
      rw [ls_h_cellIntersections_Wko1d7g (prog := prog) (pc := 50) rfl hset]
      rw [ls_iinc1 (prog := prog) (pc := 51) rfl hl4, ui32_ofNat_add_one]
      exact ls_goto (prog := prog) (pc := 52) (target := 34) rfl
    rcases ih (i + 1) (by omega) acc' h' locs' hlist'_col hset'_col
        ⟨setArrAddr, hset_upd.1, hset_upd.2, hne_sa, hne_la, hlistArr_pres⟩
        (by simp [locs', Jvm.setLocal, hl0])
        (by simp [locs', Jvm.setLocal, hl1])
        (by simp [locs', Jvm.setLocal, hl2])
        (by simp [locs', Jvm.setLocal])
        (by simp [locs', Jvm.setLocal, hl5])
        (by omega) with
      ⟨h_end, locs_end, hloop_rest, hlist_e, hset_e, hl0_e, hl1_e, hl2_e⟩
    refine ⟨h_end, locs_end, ?_, hlist_e, ?_, hl0_e, hl1_e, hl2_e⟩
    · rw [hstep_body, hloop_rest]
    · rw [hseg]; exact hset_e

/-- Universally quantified equivalence for `LineSegmentKt.cellIntersections(List<Offset>)`:
holds for ALL non-empty `pts : List UInt64`, ALL `floorFn`, and ALL `segOracle`. -/
theorem lineSegment_cellIntersections_equiv
    (floorFn : UInt64 → UInt64)
    (segOracle : UInt64 → UInt64 → Array UInt64)
    (pts : List UInt64) (hne : pts ≠ []) (hlen : pts.length < 2 ^ 31) :
    let (listAddr, h) := allocCollection {} "java/util/List" (Array.mk (pts.map boxOffset))
    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
    ∃ setAddr endSt,
      Jvm.runJvmRes hooks (pts.length * 19 + 40)
        LineSegmentKt_cellIntersections_prog
        (initLineSegState [(0, .heapRef listAddr)] h) = some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((polylineIntersectionsModel floorFn segOracle pts).map boxIntOffset)) := by
  let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
  let prog := LineSegmentKt_cellIntersections_prog
  have hpos : 1 ≤ pts.length := List.length_pos_iff.mpr hne
  have hne_arr : (Array.mk (pts.map boxOffset)).isEmpty = false := by
    cases pts with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  let listElems : Array LineSegVal := Array.mk (pts.map boxOffset)
  let h0 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" listElems,
        .instance "java/util/List" [("arr", .heapRef 0)]], statics := [] }
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" listElems,
        .instance "java/util/List" [("arr", .heapRef 0)],
        .objArray "java/lang/Object" #[],
        .instance "java/util/Set" [("arr", .heapRef 2)]], statics := [] }
  let locs0 := (initLineSegState [(0, .heapRef 1)] h0).locals
  let locs34 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0
      1 (.heapRef 3)) 2 (.heapRef 3)) 3 (.i32 0)) 4 (.i32 0)) 5 (.i32 (UInt32.ofNat (pts.length - 1)))
  have hlist_h1 : getCollectionElems? h1 1 "java/util/List" = some listElems := rfl
  have hset_h1 : getCollectionElems? h1 3 "java/util/Set" = some (Array.mk (([] : List UInt64).map boxIntOffset)) := rfl
  have hprologue : ∀ fuelRem : Nat,
      Jvm.runJvmRes hooks (fuelRem + 23) prog (initLineSegState [(0, .heapRef 1)] h0) =
      Jvm.runJvmRes hooks fuelRem prog ⟨34, [], locs34, h1, ()⟩ := by
    intro fuelRem
    have hf : fuelRem + 23 =
        fuelRem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hf]
    change Jvm.runJvmRes hooks _ prog ⟨0, [], locs0, h0, ()⟩ = _
    rw [ls_aload (prog := prog) (pc := 0) rfl, show locs0 0 = .heapRef 1 from rfl]
    rw [ls_ldcStr (prog := prog) (pc := 1) rfl]
    rw [ls_checkNotNullParam (prog := prog) (pc := 2) rfl rfl]
    rw [ls_aload (prog := prog) (pc := 3) rfl, show locs0 0 = .heapRef 1 from rfl]
    have h4 : Jvm.stepInstr hooks (.checkcast "java/util/Collection") ⟨4, [.heapRef 1], locs0, h0, ()⟩ =
        .inl (some ⟨5, [.heapRef 1], locs0, h0, ()⟩) := by
      unfold Jvm.stepInstr; rfl
    rw [ls_nonbranch (prog := prog) (pc := 4) rfl rfl h4]
    have h5 : Jvm.stepInstr hooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
        ⟨5, [.heapRef 1], locs0, h0, ()⟩ =
        .inl (some ⟨6, [.i32 0], locs0, h0, ()⟩) := by
      have h5' : Jvm.stepInstr hooks (.invokeinterface "java/util/Collection" "isEmpty" "()Z")
          ⟨5, [.heapRef 1], locs0, h0, ()⟩ =
          .inl (some ⟨6, [.i32 (if listElems.isEmpty then 1 else 0)], locs0, h0, ()⟩) := rfl
      rw [h5', hne_arr]; rfl
    rw [ls_nonbranch (prog := prog) (pc := 5) rfl rfl h5]
    rw [ls_ifne (prog := prog) (pc := 6) (target := 9) rfl (ls_h_isZero 0)]
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [ls_iconst (prog := prog) (pc := 7) rfl]
    rw [ls_goto (prog := prog) (pc := 8) (target := 10) rfl]
    rw [ls_ifne (prog := prog) (pc := 10) (target := 21) rfl (ls_h_isZero 1)]
    simp only [show ((1 : UInt32) == 0) = false from rfl, Bool.not_false, ↓reduceIte]
    have h21 : Jvm.stepInstr hooks (.invokestatic "kotlin/collections/SetsKt" "createSetBuilder" "()Ljava/util/Set;")
        ⟨21, [], locs0, h0, ()⟩ =
        .inl (some ⟨22, [.heapRef 3], locs0, h1, ()⟩) := by
      dsimp only [Jvm.stepInstr, Jvm.stepInvokeStaticGeneric]; rfl
    rw [ls_nonbranch (prog := prog) (pc := 21) rfl rfl h21]
    rw [ls_astore (prog := prog) (pc := 22) rfl]
    rw [ls_aload (prog := prog) (pc := 23) rfl]
    rw [ls_astore (prog := prog) (pc := 24) rfl]
    rw [ls_iconst (prog := prog) (pc := 25) rfl]
    rw [ls_istore (prog := prog) (pc := 26) rfl]
    rw [ls_iconst (prog := prog) (pc := 27) rfl]
    rw [ls_istore (prog := prog) (pc := 28) rfl]
    rw [ls_aload (prog := prog) (pc := 29) rfl]
    have hloc29 : Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs0 1 (.heapRef 3)) 2 (.heapRef 3))
        3 (.i32 0)) 4 (.i32 0) 0 = .heapRef 1 := rfl
    rw [show Jvm.setLocal locs0 1 (.heapRef 3) 1 = .heapRef 3 from rfl, hloc29]
    rw [ls_h_list_size (prog := prog) (pc := 30) rfl hlist_h1]
    rw [ls_iconst (prog := prog) (pc := 31) rfl]
    have hsz : listElems.size = pts.length := by simp [listElems]
    rw [ls_isub (prog := prog) (pc := 32) rfl, hsz, ui32_ofNat_sub_one pts.length hpos]
    rw [ls_istore (prog := prog) (pc := 33) rfl]
  have hfuel_split : pts.length * 19 + 40 = (((pts.length - 1) - 0) * 19 + 3 + 33) + 23 := by omega
  have hset_inst_h1 : ∃ arrAddr, h1.get? 3 = some (.instance "java/util/Set" [("arr", .heapRef arrAddr)]) ∧
      h1.get? arrAddr = some (.objArray "java/lang/Object" (Array.mk (([] : List UInt64).map boxIntOffset))) ∧
      arrAddr ≠ 3 ∧ arrAddr ≠ 1 ∧
      (∀ la, heapGetField? h1 1 "java/util/List" "arr" = some (.heapRef la) → arrAddr ≠ la) := by
    refine ⟨2, rfl, rfl, by omega, by omega, ?_⟩
    intro la hla
    simp [heapGetField?, Jvm.HeapObj.getField?, Jvm.JvmHeap.get?, h1] at hla
    omega
  rcases lineSegment_cellIntersections_loop floorFn segOracle pts hlen hpos 1 3 0 (Nat.zero_le _) []
      h1 locs34 hlist_h1 hset_h1 hset_inst_h1
      (by simp [locs34, Jvm.setLocal, locs0, initLineSegState, Jvm.initJvmState])
      (by simp [locs34, Jvm.setLocal])
      (by simp [locs34, Jvm.setLocal])
      (by simp [locs34, Jvm.setLocal])
      (by simp [locs34, Jvm.setLocal])
      33 with
    ⟨h_end, locs_end, hloop, hlist_e, hset_e, hl0_e, hl1_e, hl2_e⟩
  have hrun53 :
      Jvm.runJvmRes hooks (pts.length * 19 + 40) prog (initLineSegState [(0, .heapRef 1)] h0) =
      Jvm.runJvmRes hooks 33 prog ⟨53, [], locs_end, h_end, ()⟩ := by
    rw [hfuel_split, hprologue, hloop]
  dsimp only [allocCollection]
  change ∃ setAddr endSt,
      Jvm.runJvmRes hooks (pts.length * 19 + 40) prog (initLineSegState [(0, .heapRef 1)] h0) =
        some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((polylineIntersectionsModel floorFn segOracle pts).map boxIntOffset))
  rw [hrun53]
  have h53_56 :
      Jvm.runJvmRes hooks 33 prog ⟨53, [], locs_end, h_end, ()⟩ =
      Jvm.runJvmRes hooks 29 prog
        ⟨if !(UInt32.ofNat pts.length == (1 : UInt32)) then 66 else 57, [], locs_end, h_end, ()⟩ := by
    rw [ls_aload (prog := prog) (pc := 53) rfl, hl0_e]
    rw [ls_h_list_size (prog := prog) (pc := 54) rfl hlist_e]
    have hsz : (Array.mk (pts.map boxOffset)).size = pts.length := by simp
    rw [hsz]
    rw [ls_iconst (prog := prog) (pc := 55) rfl]
    exact ls_if_icmpne (prog := prog) (pc := 56) (target := 66) rfl
  rw [h53_56]
  cases pts with
  | nil => exact absurd rfl hne
  | cons p tl =>
    cases tl with
    | nil =>
      have hlen1 : (UInt32.ofNat ([p].length) == (1 : UInt32)) = true := rfl
      simp only [hlen1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hseg_empty : segmentsFromIdx segOracle [p] 0 [] = [] := by
        unfold segmentsFromIdx; simp
      rw [hseg_empty] at hset_e
      let h_fin := setCollectionElems h_end 3 "java/util/Set" #[boxIntOffset (floorFn p)]
      have hfin_set : getCollectionElems? h_fin 3 "java/util/Set" = some #[boxIntOffset (floorFn p)] := by
        dsimp only [getCollectionElems?, heapGetField?] at hset_e
        cases hg3 : h_end.get? 3 with
        | none => simp [hg3] at hset_e
        | some obj3 =>
          simp only [hg3] at hset_e
          cases hgf : obj3.getField? (fun a b => a == b) "java/util/Set" "arr" with
          | none => simp [hgf] at hset_e
          | some v =>
            cases v with
            | heapRef sa =>
              simp only [hgf] at hset_e
              cases hgsa : h_end.get? sa with
              | none => simp [hgsa] at hset_e
              | some arrObj =>
                cases arrObj with
                | objArray _ _ =>
                  have hne_sa3 : sa ≠ 3 := by
                    intro heq; subst heq; rw [hg3] at hgsa
                    injection hgsa with hobj; subst hobj
                    simp [Jvm.HeapObj.getField?] at hgf
                  have hgf' : heapGetField? h_end 3 "java/util/Set" "arr" = some (.heapRef sa) := by
                    simp [heapGetField?, hg3, hgf]
                  have hhfin : h_fin = h_end.set sa (.objArray "java/lang/Object" #[boxIntOffset (floorFn p)]) := by
                    simp [h_fin, setCollectionElems, hgf']
                  simp only [getCollectionElems?, heapGetField?, hhfin,
                    Jvm.jvmHeap_get?_set_ne _ _ hne_sa3.symm, hg3, hgf, Jvm.jvmHeap_get?_set_self hgsa]
                | _ => simp [hgsa] at hset_e
            | _ => simp [hgf] at hset_e
      have hrun_end : Jvm.runJvmRes hooks 29 prog ⟨57, [], locs_end, h_end, ()⟩ =
          some (.heapRef 3, ⟨69, [.heapRef 3], locs_end, h_fin, ()⟩) := by
        rw [ls_aload (prog := prog) (pc := 57) rfl, hl2_e]
        rw [ls_aload (prog := prog) (pc := 58) rfl, hl0_e]
        rw [ls_h_list_first (prog := prog) (pc := 59) (elem := boxOffset p) rfl hlist_e rfl]
        rw [ls_h_checkcast_offset (prog := prog) (pc := 60) rfl]
        rw [ls_h_offset_unbox (prog := prog) (pc := 61) rfl]
        rw [ls_h_floor (prog := prog) (pc := 62) rfl]
        rw [ls_h_intOffset_box (prog := prog) (pc := 63) rfl]
        rw [ls_h_set_add_boxedIntOffset (prog := prog) (pc := 64) rfl hset_e]
        simp only [List.any, Bool.false_eq_true, ↓reduceIte, insertU64, List.nil_append, List.map]
        rw [ls_pop (prog := prog) (pc := 65) rfl rfl]
        rw [ls_nop (prog := prog) (pc := 66) rfl]
        rw [ls_aload (prog := prog) (pc := 67) rfl, hl1_e]
        rw [ls_h_set_build (prog := prog) (pc := 68) rfl hfin_set]
        exact ls_areturn (prog := prog) (pc := 69) rfl
      exact ⟨3, _, hrun_end, hfin_set⟩
    | cons q rest =>
      have hlen_gt1 : (UInt32.ofNat ((p :: q :: rest).length) == (1 : UInt32)) = false := by
        apply beq_false_of_ne
        intro heq
        have hnat := congrArg UInt32.toNat heq
        rw [ui32_ofNat_toNat_of_lt _ hlen] at hnat
        simp at hnat
      simp only [hlen_gt1, Bool.not_false, ↓reduceIte]
      have hseg_eq : segmentsFromIdx segOracle (p :: q :: rest) 0 [] =
          consecutiveSegmentsModel segOracle [] (p :: q :: rest) := by
        simpa using segmentsFromIdx_eq_consecutiveSegmentsModel segOracle (p :: q :: rest) 0 []
      rw [hseg_eq] at hset_e
      have hrun_end : Jvm.runJvmRes hooks 29 prog ⟨66, [], locs_end, h_end, ()⟩ =
          some (.heapRef 3, ⟨69, [.heapRef 3], locs_end, h_end, ()⟩) := by
        rw [ls_nop (prog := prog) (pc := 66) rfl]
        rw [ls_aload (prog := prog) (pc := 67) rfl, hl1_e]
        rw [ls_h_set_build (prog := prog) (pc := 68) rfl hset_e]
        exact ls_areturn (prog := prog) (pc := 69) rfl
      exact ⟨3, _, hrun_end, hset_e⟩

/-- Corollary: singleton polyline `[p]` produces `{floorFn p}` for any `floorFn`, `segOracle`, and `p`. -/
theorem lineSegment_cellIntersections_singleton_equiv
    (floorFn : UInt64 → UInt64) (segOracle : UInt64 → UInt64 → Array UInt64) (p : UInt64) :
    let (listAddr, h) := allocCollection {} "java/util/List" #[boxOffset p]
    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
    ∃ setAddr endSt,
      Jvm.runJvmRes hooks 59 LineSegmentKt_cellIntersections_prog
        (initLineSegState [(0, .heapRef listAddr)] h) = some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" = some #[boxIntOffset (floorFn p)] := by
  have h := lineSegment_cellIntersections_equiv floorFn segOracle [p] (by simp) (by simp)
  exact h

/-- Universally quantified equivalence for `LineSegmentKt.cellIntersections(Offset, Offset)`:
returns deduplicated cells from `segOracle a b` for arbitrary `segOracle`, `a`, and `b`. -/
theorem lineSegment_cellIntersections_1_equiv
    (segOracle : UInt64 → UInt64 → Array UInt64) (a b : UInt64) :
    ∃ setAddr endSt,
      Jvm.runJvmRes (mkLineSegHooks (segOracle := segOracle)) 40 LineSegmentKt_cellIntersections_1_prog
        (initLineSegState [(0, .i64 a), (2, .i64 b)]) = some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((dedupU64 (segOracle a b).toList).map boxIntOffset)) := by
  let hooks := mkLineSegHooks (segOracle := segOracle)
  let prog := LineSegmentKt_cellIntersections_1_prog
  let locs9 := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    (initLineSegState [(0, .i64 a), (2, .i64 b)]).locals 4 (.heapRef 1))
    5 (.heapRef 1)) 6 (.i32 0)
  let h9 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" #[],
        .instance "java/util/Set" [("arr", .heapRef 0)]], statics := [] }
  let outArr : Array LineSegVal := Array.mk ((dedupU64 (segOracle a b).toList).map boxIntOffset)
  let h10 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" outArr,
        .instance "java/util/Set" [("arr", .heapRef 0)]], statics := [] }
  have h0_9 : Jvm.runJvmRes hooks 40 prog (initLineSegState [(0, .i64 a), (2, .i64 b)]) =
      Jvm.runJvmRes hooks 31 prog ⟨9, [.heapRef 1, .i64 b, .i64 a], locs9, h9, ()⟩ := rfl
  have hset9 : getCollectionElems? h9 1 "java/util/Set" =
      some (Array.mk (([] : List UInt64).map boxIntOffset)) := rfl
  have hrun : Jvm.runJvmRes hooks 40 prog (initLineSegState [(0, .i64 a), (2, .i64 b)]) =
      some (.heapRef 1, ⟨13, [.heapRef 1], locs9, h10, ()⟩) := by
    rw [h0_9]
    rw [ls_h_cellIntersections_Wko1d7g (prog := prog) (pc := 9) rfl hset9]
    change Jvm.runJvmRes hooks 30 prog ⟨10, [], locs9, h10, ()⟩ = _
    rw [ls_nop (prog := prog) (pc := 10) rfl]
    rw [ls_aload (prog := prog) (pc := 11) rfl]
    rw [show locs9 4 = .heapRef 1 from rfl]
    rw [ls_h_set_build (prog := prog) (pc := 12) rfl (elems := outArr) rfl]
    exact ls_areturn (prog := prog) (pc := 13) rfl
  exact ⟨1, _, hrun, rfl⟩

/-! ### LineSegmentKt.cellIntersections(Offset, Offset, MutableSet) — universally quantified -/

private theorem res_unpackOffsetX_f2d
    {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc srcLoc : Nat} {prog : List JvmInstr}
    {pt : UInt64} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hsrc : locs srcLoc = .i64 pt)
    (h0 : prog[pc]? = some (.lload srcLoc))
    (h1 : prog[pc + 1]? = some (.lstore 10))
    (h2 : prog[pc + 2]? = some (.iconst 0))
    (h3 : prog[pc + 3]? = some (.istore 12))
    (h4 : prog[pc + 4]? = some (.lload 10))
    (h5 : prog[pc + 5]? = some (.lstore 13))
    (h6 : prog[pc + 6]? = some (.iconst 0))
    (h7 : prog[pc + 7]? = some (.istore 15))
    (h8 : prog[pc + 8]? = some (.lload 13))
    (h9 : prog[pc + 9]? = some (.iconst 32))
    (h10 : prog[pc + 10]? = some .lshr)
    (h11 : prog[pc + 11]? = some .l2i)
    (h12 : prog[pc + 12]? = some (.istore 16))
    (h13 : prog[pc + 13]? = some (.iconst 0))
    (h14 : prog[pc + 14]? = some (.istore 17))
    (h15 : prog[pc + 15]? = some (.iload 16))
    (h16 : prog[pc + 16]? = some (.invokestatic "java/lang/Float" "intBitsToFloat" "(I)F"))
    (h17 : prog[pc + 17]? = some .nop)
    (h18 : prog[pc + 18]? = some .nop)
    (h19 : prog[pc + 19]? = some .f2d) :
    ∃ locs',
      Jvm.runJvmRes hooks (f + 20) prog ⟨pc, stk, locs, jh, ()⟩ =
        Jvm.runJvmRes hooks f prog ⟨pc + 20, .f64 (offsetFloatX pt).toFloat :: stk, locs', jh, ()⟩ ∧
      (∀ k, k < 10 → locs' k = locs k) := by
  let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    locs 10 (.i64 pt)) 12 (.i32 0)) 13 (.i64 pt)) 15 (.i32 0)) 16 (.i32 (pt >>> 32).toUInt32)) 17 (.i32 0)
  refine ⟨locs', ?_, ?_⟩
  · have hf : f + 20 = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hf]
    rw [ls_lload h0, hsrc, ls_lstore h1, ls_iconst h2, ls_istore h3,
      ls_lload h4, show Jvm.setLocal (Jvm.setLocal locs 10 (.i64 pt)) 12 (.i32 0) 10 = .i64 pt from rfl,
      ls_lstore h5, ls_iconst h6, ls_istore h7,
      ls_lload h8,
      show Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 10 (.i64 pt)) 12 (.i32 0)) 13 (.i64 pt))
        15 (.i32 0) 13 = .i64 pt from rfl,
      ls_iconst h9, ls_lshr h10, ls_l2i h11, u64_lshr32_toUInt32,
      ls_istore h12, ls_iconst h13, ls_istore h14, ls_iload h15]
    change Jvm.runJvmRes hooks (f + 4) prog ⟨pc + 16, locs' 16 :: stk, locs', jh, ()⟩ = _
    rw [show locs' 16 = .i32 (pt >>> 32).toUInt32 from rfl,
      ls_intBitsToFloat h16, ls_nop h17, ls_nop h18, ls_f2d h19]
    rfl
  · intro k hk
    simp [locs', Jvm.setLocal, show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega,
      show k ≠ 13 by omega, show k ≠ 12 by omega, show k ≠ 10 by omega]

private theorem res_unpackOffsetY_f2d
    {hooks : Jvm.JvmHooks LineSegExt Unit} {f pc srcLoc : Nat} {prog : List JvmInstr}
    {pt : UInt64} {stk : List LineSegVal} {locs : Nat → LineSegVal} {jh : Jvm.JvmHeap LineSegExt}
    (hsrc : locs srcLoc = .i64 pt)
    (h0 : prog[pc]? = some (.lload srcLoc))
    (h1 : prog[pc + 1]? = some (.lstore 10))
    (h2 : prog[pc + 2]? = some (.iconst 0))
    (h3 : prog[pc + 3]? = some (.istore 12))
    (h4 : prog[pc + 4]? = some (.lload 10))
    (h5 : prog[pc + 5]? = some (.lstore 13))
    (h6 : prog[pc + 6]? = some (.iconst 0))
    (h7 : prog[pc + 7]? = some (.istore 15))
    (h8 : prog[pc + 8]? = some (.lload 13))
    (h9 : prog[pc + 9]? = some (.lconst 4294967295))
    (h10 : prog[pc + 10]? = some .land)
    (h11 : prog[pc + 11]? = some .l2i)
    (h12 : prog[pc + 12]? = some (.istore 16))
    (h13 : prog[pc + 13]? = some (.iconst 0))
    (h14 : prog[pc + 14]? = some (.istore 17))
    (h15 : prog[pc + 15]? = some (.iload 16))
    (h16 : prog[pc + 16]? = some (.invokestatic "java/lang/Float" "intBitsToFloat" "(I)F"))
    (h17 : prog[pc + 17]? = some .nop)
    (h18 : prog[pc + 18]? = some .nop)
    (h19 : prog[pc + 19]? = some .f2d) :
    ∃ locs',
      Jvm.runJvmRes hooks (f + 20) prog ⟨pc, stk, locs, jh, ()⟩ =
        Jvm.runJvmRes hooks f prog ⟨pc + 20, .f64 (offsetFloatY pt).toFloat :: stk, locs', jh, ()⟩ ∧
      (∀ k, k < 10 → locs' k = locs k) := by
  let locs' := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
    locs 10 (.i64 pt)) 12 (.i32 0)) 13 (.i64 pt)) 15 (.i32 0)) 16 (.i32 pt.toUInt32)) 17 (.i32 0)
  refine ⟨locs', ?_, ?_⟩
  · have hf : f + 20 = f + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hf]
    rw [ls_lload h0, hsrc, ls_lstore h1, ls_iconst h2, ls_istore h3,
      ls_lload h4, show Jvm.setLocal (Jvm.setLocal locs 10 (.i64 pt)) 12 (.i32 0) 10 = .i64 pt from rfl,
      ls_lstore h5, ls_iconst h6, ls_istore h7,
      ls_lload h8,
      show Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs 10 (.i64 pt)) 12 (.i32 0)) 13 (.i64 pt))
        15 (.i32 0) 13 = .i64 pt from rfl,
      ls_lconst h9, ls_land h10, ls_l2i h11, u64_land_mask32_toUInt32,
      ls_istore h12, ls_iconst h13, ls_istore h14, ls_iload h15]
    change Jvm.runJvmRes hooks (f + 4) prog ⟨pc + 16, locs' 16 :: stk, locs', jh, ()⟩ = _
    rw [show locs' 16 = .i32 pt.toUInt32 from rfl,
      ls_intBitsToFloat h16, ls_nop h17, ls_nop h18, ls_f2d h19]
    rfl
  · intro k hk
    simp [locs', Jvm.setLocal, show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega,
      show k ≠ 13 by omega, show k ≠ 12 by omega, show k ≠ 10 by omega]

private def pairsFromIdx (coords : List (Int32 × Int32)) : Nat → List UInt64 → List UInt64
  | i, acc =>
    if h : i < coords.length then
      let (x, y) := coords[i]
      pairsFromIdx coords (i + 1) (insertU64 acc (packOffset x y))
    else acc
termination_by i => coords.length - i

private theorem pairsFromIdx_eq_insertAll (coords : List (Int32 × Int32)) (i : Nat) (acc : List UInt64) :
    pairsFromIdx coords i acc =
      insertAllU64 acc ((coords.drop i).map fun (x, y) => packOffset x y) := by
  induction n : coords.length - i generalizing i acc with
  | zero =>
    unfold pairsFromIdx
    have hge : ¬ (i < coords.length) := by omega
    simp only [hge, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    unfold pairsFromIdx
    have hlt : i < coords.length := by omega
    simp only [hlt, ↓reduceDIte]
    rw [List.drop_eq_getElem_cons hlt]
    simp only [List.map_cons, insertAllU64, List.foldl_cons]
    exact ih (i + 1) _ (by omega)

private theorem lineSegment_cellIntersections_2_loop
    (rayMarchFn : Float → Float → Float → Float → Int32 → Int32 → Int32 → Int32 → Array (Int32 × Int32))
    (floorFn : UInt64 → UInt64)
    (coords : List (Int32 × Int32)) (hlen : coords.length < 2 ^ 31)
    (setAddr setArrAddr pairsAddr : Nat)
    (hne_sa : setArrAddr ≠ setAddr) (hne_sp : setArrAddr ≠ pairsAddr)
    (i : Nat) (hi : i ≤ coords.length)
    (acc : List UInt64)
    (h : Jvm.JvmHeap LineSegExt) (locs : Nat → LineSegVal)
    (hpairs : h.get? pairsAddr = some (.objArray "java/lang/Object"
      (Array.mk (coords.map fun (x, y) => Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)))))
    (hsetObj : h.get? setAddr = some (.instance "java/util/Set" [("arr", .heapRef setArrAddr)]))
    (hsetArr : h.get? setArrAddr = some (.objArray "java/lang/Object" (Array.mk (acc.map boxIntOffset))))
    (hl4 : locs 4 = .heapRef setAddr)
    (hl9 : locs 9 = .heapRef pairsAddr)
    (hl10 : locs 10 = .i32 (UInt32.ofNat i))
    (hl11 : locs 11 = .i32 (UInt32.ofNat coords.length)) :
    let hooks := mkLineSegHooks (rayMarchFn := rayMarchFn) (floorFn := floorFn)
    ∃ endSt,
      Jvm.runJvmRes hooks ((coords.length - i) * 34 + 4)
        LineSegmentKt_cellIntersections_2_prog ⟨104, [], locs, h, ()⟩ =
        some (.unit, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((pairsFromIdx coords i acc).map boxIntOffset)) := by
  let hooks := mkLineSegHooks (rayMarchFn := rayMarchFn) (floorFn := floorFn)
  let prog := LineSegmentKt_cellIntersections_2_prog
  induction rem : coords.length - i generalizing i acc h locs with
  | zero =>
    have hnot : ¬ (i < coords.length) := by omega
    have hpf : pairsFromIdx coords i acc = acc := by unfold pairsFromIdx; simp only [hnot, ↓reduceDIte]
    have hset_col : getCollectionElems? h setAddr "java/util/Set" =
        some (Array.mk (acc.map boxIntOffset)) :=
      getCollectionElems?_of_parts hsetObj hsetArr
    have hrun_end : Jvm.runJvmRes hooks (0 * 34 + 4) prog ⟨104, [], locs, h, ()⟩ =
        some (.unit, ⟨138, [], locs, h, ()⟩) := by
      rw [show (0 * 34 + 4 : Nat) = 0 + 1 + 1 + 1 + 1 from rfl]
      rw [ls_iload (prog := prog) (pc := 104) rfl, hl10]
      rw [ls_iload (prog := prog) (pc := 105) rfl, hl11]
      rw [ls_if_icmpge (prog := prog) (pc := 106) (target := 138) rfl]
      rw [ui32_sle_iff_le_of_lt i coords.length (by omega) hlen]
      have hle : coords.length ≤ i := by omega
      simp only [hle, decide_true, ↓reduceIte]
      exact ls_vreturn (prog := prog) (pc := 138) rfl
    exact ⟨_, hrun_end, by rw [hpf]; exact hset_col⟩
  | succ k ih =>
    have hilt : i < coords.length := by omega
    let pxy := coords[i]
    let cell := packOffset pxy.1 pxy.2
    let acc' := insertU64 acc cell
    have hpf : pairsFromIdx coords i acc = pairsFromIdx coords (i + 1) acc' := by
      conv => lhs; unfold pairsFromIdx
      simp only [hilt, ↓reduceDIte]
      rfl
    have hset_col : getCollectionElems? h setAddr "java/util/Set" =
        some (Array.mk (acc.map boxIntOffset)) :=
      getCollectionElems?_of_parts hsetObj hsetArr
    let pairVal : LineSegVal := Jvm.JvmVal.pair (.boxedInt pxy.1.toUInt32) (.boxedInt pxy.2.toUInt32)
    let locs12 := Jvm.setLocal locs 12 pairVal
    let locs13 := Jvm.setLocal locs12 13 pairVal
    let locs' := Jvm.setLocal locs13 10 (.i32 (UInt32.ofNat (i + 1)))
    let h_next := if acc.any (· == cell) then h else
      setCollectionElems h setAddr "java/util/Set" (Array.mk (acc'.map boxIntOffset))
    have hnext_props :
        h_next.get? pairsAddr = some (.objArray "java/lang/Object"
          (Array.mk (coords.map fun (x, y) => Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32)))) ∧
        h_next.get? setAddr = some (.instance "java/util/Set" [("arr", .heapRef setArrAddr)]) ∧
        h_next.get? setArrAddr = some (.objArray "java/lang/Object" (Array.mk (acc'.map boxIntOffset))) := by
      by_cases hmem : acc.any (· == cell) = true
      · have hacc' : acc' = acc := by simp [acc', insertU64, hmem]
        simp only [h_next, hmem, ↓reduceIte, hacc']
        exact ⟨hpairs, hsetObj, hsetArr⟩
      · have hmemF : acc.any (· == cell) = false := Bool.eq_false_iff.mpr hmem
        simp only [h_next, hmemF, Bool.false_eq_true, ↓reduceIte]
        have hupd := setCollectionElems_get_self (elems' := Array.mk (acc'.map boxIntOffset))
          hsetObj hsetArr hne_sa
        have hgf_set : heapGetField? h setAddr "java/util/Set" "arr" = some (.heapRef setArrAddr) := by
          simp [heapGetField?, hsetObj, Jvm.HeapObj.getField?]
        refine ⟨?_, hupd.1, hupd.2⟩
        simp only [setCollectionElems, hgf_set]
        rw [Jvm.jvmHeap_get?_set_ne _ _ hne_sp.symm]
        exact hpairs
    have hstep_body :
        Jvm.runJvmRes hooks ((k + 1) * 34 + 4) prog ⟨104, [], locs, h, ()⟩ =
        Jvm.runJvmRes hooks (k * 34 + 4) prog ⟨104, [], locs', h_next, ()⟩ := by
      have hf : (k + 1) * 34 + 4 =
          (k * 34 + 4) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
      rw [hf]
      rw [ls_iload (prog := prog) (pc := 104) rfl, hl10]
      rw [ls_iload (prog := prog) (pc := 105) rfl, hl11]
      rw [ls_if_icmpge (prog := prog) (pc := 106) (target := 138) rfl]
      rw [ui32_sle_iff_le_of_lt i coords.length (by omega) hlen]
      have hnotle : ¬ (coords.length ≤ i) := by omega
      simp only [hnotle, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ls_aload (prog := prog) (pc := 107) rfl, hl9]
      rw [ls_iload (prog := prog) (pc := 108) rfl, hl10]
      rw [ls_aaload (prog := prog) (pc := 109) (elem := pairVal) rfl hpairs (by omega) (by simp [hilt])
        (by
          change (List.map (fun x : Int32 × Int32 =>
            match x with | (x, y) => (Jvm.JvmVal.boxedInt x.toUInt32).pair (Jvm.JvmVal.boxedInt y.toUInt32)) coords)[i]'(by simp [hilt]) = pairVal
          rw [List.getElem_map])]
      rw [ls_astore (prog := prog) (pc := 110) rfl]
      rw [ls_aload (prog := prog) (pc := 111) rfl, show Jvm.setLocal locs 12 pairVal 12 = pairVal from rfl]
      rw [ls_ldcStr (prog := prog) (pc := 112) rfl]
      rw [ls_checkNotNull (prog := prog) (pc := 113) rfl rfl]
      rw [ls_aload (prog := prog) (pc := 114) rfl, show Jvm.setLocal locs 12 pairVal 12 = pairVal from rfl]
      rw [ls_h_checkcast_pair (prog := prog) (pc := 115) rfl]
      rw [ls_astore (prog := prog) (pc := 116) rfl]
      change Jvm.runJvmRes hooks _ prog ⟨117, [], locs13, h, ()⟩ = _
      rw [ls_aload (prog := prog) (pc := 117) rfl, show locs13 4 = .heapRef setAddr by simp [locs13, locs12, Jvm.setLocal, hl4]]
      rw [ls_aload (prog := prog) (pc := 118) rfl, show locs13 13 = pairVal from rfl]
      rw [ls_pair_getFirst (prog := prog) (pc := 119) rfl]
      rw [ls_dup (prog := prog) (pc := 120) rfl rfl]
      rw [ls_ldcStr (prog := prog) (pc := 121) rfl]
      rw [ls_checkNotNull (prog := prog) (pc := 122) rfl rfl]
      rw [ls_h_checkcast_integer (prog := prog) (pc := 123) rfl]
      rw [ls_h_integer_intValue (prog := prog) (pc := 124) rfl]
      rw [ls_aload (prog := prog) (pc := 125) rfl, show locs13 13 = pairVal from rfl]
      rw [ls_pair_getSecond (prog := prog) (pc := 126) rfl]
      rw [ls_dup (prog := prog) (pc := 127) rfl rfl]
      rw [ls_ldcStr (prog := prog) (pc := 128) rfl]
      rw [ls_checkNotNull (prog := prog) (pc := 129) rfl rfl]
      rw [ls_h_checkcast_integer (prog := prog) (pc := 130) rfl]
      rw [ls_h_integer_intValue (prog := prog) (pc := 131) rfl]
      rw [ls_h_intOffset_ctor (prog := prog) (pc := 132) rfl]
      rw [ls_h_intOffset_box (prog := prog) (pc := 133) rfl]
      rw [ls_h_set_add_boxedIntOffset (prog := prog) (pc := 134) rfl hset_col]
      rw [ls_pop (prog := prog) (pc := 135) rfl rfl]
      rw [ls_iinc1 (prog := prog) (pc := 136) rfl
        (show locs13 10 = .i32 (UInt32.ofNat i) by simp [locs13, locs12, Jvm.setLocal, hl10]), ui32_ofNat_add_one]
      exact ls_goto (prog := prog) (pc := 137) (target := 104) rfl
    rcases ih (i + 1) (by omega) acc' h_next locs' hnext_props.1 hnext_props.2.1 hnext_props.2.2
        (by simp [locs', locs13, locs12, Jvm.setLocal, hl4])
        (by simp [locs', locs13, locs12, Jvm.setLocal, hl9])
        (by simp [locs', Jvm.setLocal])
        (by simp [locs', locs13, locs12, Jvm.setLocal, hl11])
        (by omega) with
      ⟨endSt, hrun_rest, hcol_end⟩
    refine ⟨endSt, ?_, ?_⟩
    · rw [hstep_body, hrun_rest]
    · rw [hpf]; exact hcol_end

/-- Universally quantified equivalence for `LineSegmentKt.cellIntersections-Wko1d7g(Offset, Offset, MutableSet)`:
holds for ALL `startPt`, `endPt`, `initCells`, `floorFn`, and `rayMarchFn`. -/
theorem lineSegment_cellIntersections_2_equiv
    (rayMarchFn : Float → Float → Float → Float → Int32 → Int32 → Int32 → Int32 → Array (Int32 × Int32))
    (floorFn : UInt64 → UInt64)
    (startPt endPt : UInt64)
    (initCells : List UInt64)
    (hlen : (let s := floorFn startPt; let e := floorFn endPt
      (rayMarchFn
        (offsetFloatX startPt).toFloat (offsetFloatY startPt).toFloat
        (offsetFloatX endPt).toFloat (offsetFloatY endPt).toFloat
        (offsetX s) (offsetY s) (offsetX e) (offsetY e)).size) < 2 ^ 31)
    (hbound : let s := floorFn startPt; let e := floorFn endPt
      2 + (Geometry.absInt (offsetX e - offsetX s) +
        Geometry.absInt (offsetY e - offsetY s) + 2).toNat < 2 ^ 31) :
    let (setAddr, h) := allocCollection {} "java/util/Set" (Array.mk (initCells.map boxIntOffset))
    let hooks := mkLineSegHooks (rayMarchFn := rayMarchFn) (floorFn := floorFn)
    let s := floorFn startPt
    let e := floorFn endPt
    let coords := rayMarchFn
      (offsetFloatX startPt).toFloat (offsetFloatY startPt).toFloat
      (offsetFloatX endPt).toFloat (offsetFloatY endPt).toFloat
      (offsetX s) (offsetY s) (offsetX e) (offsetY e)
    ∃ endSt,
      Jvm.runJvmRes hooks (coords.size * 34 + 108)
        LineSegmentKt_cellIntersections_2_prog
        (initLineSegState [(0, .i64 startPt), (2, .i64 endPt), (4, .heapRef setAddr)] h) =
        some (.unit, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((insertAllU64 initCells (coords.toList.map fun (x, y) => packOffset x y)).map
          boxIntOffset)) := by
  let hooks := mkLineSegHooks (rayMarchFn := rayMarchFn) (floorFn := floorFn)
  let prog := LineSegmentKt_cellIntersections_2_prog
  let s := floorFn startPt
  let e := floorFn endPt
  let coords := rayMarchFn
    (offsetFloatX startPt).toFloat (offsetFloatY startPt).toFloat
    (offsetFloatX endPt).toFloat (offsetFloatY endPt).toFloat
    (offsetX s) (offsetY s) (offsetX e) (offsetY e)
  let initArr : Array LineSegVal := Array.mk (initCells.map boxIntOffset)
  let h0 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" initArr,
        .instance "java/util/Set" [("arr", .heapRef 0)]], statics := [] }
  let pairsArr : Array LineSegVal := Array.mk (coords.toList.map fun (x, y) =>
    Jvm.JvmVal.pair (.boxedInt x.toUInt32) (.boxedInt y.toUInt32))
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" initArr,
        .instance "java/util/Set" [("arr", .heapRef 0)],
        .objArray "java/lang/Object" pairsArr], statics := [] }
  let locs0 := (initLineSegState [(0, .i64 startPt), (2, .i64 endPt), (4, .heapRef 1)] h0).locals
  dsimp only [allocCollection]
  change ∃ endSt,
      Jvm.runJvmRes hooks (coords.size * 34 + 108) prog
        (initLineSegState [(0, .i64 startPt), (2, .i64 endPt), (4, .heapRef 1)] h0) =
        some (.unit, endSt) ∧
      getCollectionElems? endSt.jvmHeap 1 "java/util/Set" =
        some (Array.mk ((insertAllU64 initCells (coords.toList.map fun (x, y) => packOffset x y)).map
          boxIntOffset))
  have h0_9 :
      Jvm.runJvmRes hooks (coords.size * 34 + 108) prog
        (initLineSegState [(0, .i64 startPt), (2, .i64 endPt), (4, .heapRef 1)] h0) =
      Jvm.runJvmRes hooks (coords.size * 34 + 99) prog
        ⟨9, [], Jvm.setLocal (Jvm.setLocal locs0 5 (.i64 s)) 7 (.i64 e), h0, ()⟩ := by
    have hf : coords.size * 34 + 108 = (coords.size * 34 + 99) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hf]
    change Jvm.runJvmRes hooks _ prog ⟨0, [], locs0, h0, ()⟩ = _
    rw [ls_aload (prog := prog) (pc := 0) rfl, show locs0 4 = .heapRef 1 from rfl]
    rw [ls_ldcStr (prog := prog) (pc := 1) rfl]
    rw [ls_checkNotNullParam (prog := prog) (pc := 2) rfl rfl]
    rw [ls_lload (prog := prog) (pc := 3) rfl, show locs0 0 = .i64 startPt from rfl]
    rw [ls_h_floor (prog := prog) (pc := 4) rfl]
    rw [ls_lstore (prog := prog) (pc := 5) rfl]
    rw [ls_lload (prog := prog) (pc := 6) rfl, show Jvm.setLocal locs0 5 (.i64 s) 2 = .i64 endPt from rfl]
    rw [ls_h_floor (prog := prog) (pc := 7) rfl]
    rw [ls_lstore (prog := prog) (pc := 8) rfl]
  let locs9 := Jvm.setLocal (Jvm.setLocal locs0 5 (.i64 s)) 7 (.i64 e)
  have h9_0 : locs9 0 = .i64 startPt := rfl
  have h9_2 : locs9 2 = .i64 endPt := rfl
  have h9_4 : locs9 4 = .heapRef 1 := rfl
  have h9_5 : locs9 5 = .i64 s := by simp [locs9, Jvm.setLocal]
  have h9_7 : locs9 7 = .i64 e := by simp [locs9, Jvm.setLocal]
  rcases res_unpackOffsetX_f2d (hooks := hooks) (f := coords.size * 34 + 79) (pc := 9) (srcLoc := 0)
      (prog := prog) (pt := startPt) (stk := []) (locs := locs9) (jh := h0)
      h9_0 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨locs29, h9_29, hpres29⟩
  rcases res_unpackOffsetY_f2d (hooks := hooks) (f := coords.size * 34 + 59) (pc := 29) (srcLoc := 0)
      (prog := prog) (pt := startPt)
      (stk := [.f64 (offsetFloatX startPt).toFloat]) (locs := locs29) (jh := h0)
      (by rw [hpres29 0 (by omega), h9_0])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨locs49, h29_49, hpres49⟩
  rcases res_unpackOffsetX_f2d (hooks := hooks) (f := coords.size * 34 + 39) (pc := 49) (srcLoc := 2)
      (prog := prog) (pt := endPt)
      (stk := [.f64 (offsetFloatY startPt).toFloat, .f64 (offsetFloatX startPt).toFloat])
      (locs := locs49) (jh := h0)
      (by rw [hpres49 2 (by omega), hpres29 2 (by omega), h9_2])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨locs69, h49_69, hpres69⟩
  rcases res_unpackOffsetY_f2d (hooks := hooks) (f := coords.size * 34 + 19) (pc := 69) (srcLoc := 2)
      (prog := prog) (pt := endPt)
      (stk := [.f64 (offsetFloatX endPt).toFloat, .f64 (offsetFloatY startPt).toFloat,
        .f64 (offsetFloatX startPt).toFloat])
      (locs := locs69) (jh := h0)
      (by rw [hpres69 2 (by omega), hpres49 2 (by omega), hpres29 2 (by omega), h9_2])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl with
    ⟨locs89, h69_89, hpres89⟩
  have h89_4 : locs89 4 = .heapRef 1 := by
    rw [hpres89 4 (by omega), hpres69 4 (by omega), hpres49 4 (by omega), hpres29 4 (by omega), h9_4]
  have h89_5 : locs89 5 = .i64 s := by
    rw [hpres89 5 (by omega), hpres69 5 (by omega), hpres49 5 (by omega), hpres29 5 (by omega), h9_5]
  have h89_7 : locs89 7 = .i64 e := by
    rw [hpres89 7 (by omega), hpres69 7 (by omega), hpres49 7 (by omega), hpres29 7 (by omega), h9_7]
  let locs104 :=
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal locs89 9 (.heapRef 2)) 10 (.i32 0)) 11 (.i32 (UInt32.ofNat coords.size))
  have h89_104 :
      Jvm.runJvmRes hooks (coords.size * 34 + 19) prog
        ⟨89, [.f64 (offsetFloatY endPt).toFloat, .f64 (offsetFloatX endPt).toFloat,
          .f64 (offsetFloatY startPt).toFloat, .f64 (offsetFloatX startPt).toFloat], locs89, h0, ()⟩ =
      Jvm.runJvmRes hooks (coords.size * 34 + 4) prog
        ⟨104, [], locs104, h1, ()⟩ := by
    have hf : coords.size * 34 + 19 = (coords.size * 34 + 4) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
        1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [hf]
    rw [ls_lload (prog := prog) (pc := 89) rfl, h89_5]
    rw [ls_h_intOffset_getX (prog := prog) (pc := 90) rfl]
    rw [ls_lload (prog := prog) (pc := 91) rfl, h89_5]
    rw [ls_h_intOffset_getY (prog := prog) (pc := 92) rfl]
    rw [ls_lload (prog := prog) (pc := 93) rfl, h89_7]
    rw [ls_h_intOffset_getX (prog := prog) (pc := 94) rfl]
    rw [ls_lload (prog := prog) (pc := 95) rfl, h89_7]
    rw [ls_h_intOffset_getY (prog := prog) (pc := 96) rfl]
    rw [ls_h_rayMarch (prog := prog) (pc := 97) rfl hbound]
    change Jvm.runJvmRes hooks (coords.size * 34 + 4 + 1 + 1 + 1 + 1 + 1 + 1) prog
      ⟨98, [.heapRef 2], locs89, h1, ()⟩ = _
    rw [ls_astore (prog := prog) (pc := 98) rfl]
    rw [ls_iconst (prog := prog) (pc := 99) rfl]
    rw [ls_istore (prog := prog) (pc := 100) rfl]
    rw [ls_aload (prog := prog) (pc := 101) rfl,
      show Jvm.setLocal (Jvm.setLocal locs89 9 (.heapRef 2)) 10 (.i32 0) 9 = .heapRef 2 from rfl]
    rw [ls_arraylength (prog := prog) (pc := 102) rfl (harr := rfl)]
    have hsz : pairsArr.size = coords.size := by simp [pairsArr]
    rw [hsz]
    rw [ls_istore (prog := prog) (pc := 103) rfl]
  have hcoords_len : coords.toList.length = coords.size := by simp
  rcases lineSegment_cellIntersections_2_loop rayMarchFn floorFn coords.toList (by rw [hcoords_len]; exact hlen)
      1 0 2 (by omega) (by omega) 0 (Nat.zero_le _) initCells h1 locs104
      rfl rfl rfl
      (by simp [locs104, Jvm.setLocal, h89_4])
      (by simp [locs104, Jvm.setLocal])
      (by simp [locs104, Jvm.setLocal])
      (by simp [locs104, Jvm.setLocal, hcoords_len]) with
    ⟨endSt, hloop, hcol⟩
  refine ⟨endSt, ?_, ?_⟩
  · rw [h0_9, show coords.size * 34 + 99 = (coords.size * 34 + 79) + 20 by omega, h9_29,
      show coords.size * 34 + 79 = (coords.size * 34 + 59) + 20 by omega, h29_49,
      show coords.size * 34 + 59 = (coords.size * 34 + 39) + 20 by omega, h49_69,
      show coords.size * 34 + 39 = (coords.size * 34 + 19) + 20 by omega, h69_89,
      h89_104]
    simpa [hcoords_len] using hloop
  · rw [pairsFromIdx_eq_insertAll] at hcol
    simpa using hcol

/-! ### LineSegmentPathKt.cellIntersections — universally quantified -/

/-- Universally quantified equivalence for `LineSegmentPathKt.cellIntersections`:
delegates `this.points` to `LineSegmentKt.cellIntersections(List<Offset>)` for ANY non-empty
`p :: ps : List UInt64` and ANY `listIntersectionsOracle` (returning deduplicated `IntOffset` cells). -/
theorem lineSegmentPathKt_cellIntersections_equiv
    (listIntersectionsOracle : List UInt64 → List UInt64)
    (p : UInt64) (ps : List UInt64)
    (floorFn : UInt64 → UInt64 := floorModel)
    (segOracle : UInt64 → UInt64 → Array UInt64 := fun a b =>
      let sa := floorFn a
      let sb := floorFn b
      (Geometry.rayMarchSegmentCoords
        (offsetFloatX a).toFloat (offsetFloatY a).toFloat
        (offsetFloatX b).toFloat (offsetFloatY b).toFloat
        (offsetX sa) (offsetY sa) (offsetX sb) (offsetY sb)).map fun (x, y) => packOffset x y) :
    let (listAddr, h0) := allocCollection {} "java/util/List" (Array.mk ((p :: ps).map boxOffset))
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", .heapRef listAddr)])
    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
      (listIntersectionsOracle := listIntersectionsOracle)
    ∃ setAddr endSt,
      Jvm.runJvmRes hooks 30 LineSegmentPathKt_cellIntersections_prog
        (initLineSegState [(0, .heapRef selfAddr)] h1) = some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" =
        some (Array.mk ((dedupU64 (listIntersectionsOracle (p :: ps))).map boxIntOffset)) := by
  let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
    (listIntersectionsOracle := listIntersectionsOracle)
  let prog := LineSegmentPathKt_cellIntersections_prog
  let h1 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" (Array.mk ((p :: ps).map boxOffset)),
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", .heapRef 1)]], statics := [] }
  let outArr : Array LineSegVal := Array.mk ((dedupU64 (listIntersectionsOracle (p :: ps))).map boxIntOffset)
  let h2 : Jvm.JvmHeap LineSegExt :=
    { objects := #[.objArray "java/lang/Object" (Array.mk ((p :: ps).map boxOffset)),
        .instance "java/util/List" [("arr", .heapRef 0)],
        .instance pathCls [("points", .heapRef 1)],
        .objArray "java/lang/Object" outArr,
        .instance "java/util/Set" [("arr", .heapRef 3)]], statics := [] }
  let locs0 := (initLineSegState [(0, .heapRef 2)] h1).locals
  have h0_5 : Jvm.runJvmRes hooks 30 prog (initLineSegState [(0, .heapRef 2)] h1) =
      Jvm.runJvmRes hooks 25 prog ⟨5, [.heapRef 1], locs0, h1, ()⟩ := rfl
  have hrun : Jvm.runJvmRes hooks 30 prog (initLineSegState [(0, .heapRef 2)] h1) =
      some (.heapRef 4, ⟨6, [.heapRef 4], locs0, h2, ()⟩) := by
    rw [h0_5, ls_h_cellIntersections_list (prog := prog) (pc := 5) rfl rfl]
    exact ls_areturn (prog := prog) (pc := 6) rfl
  dsimp only [allocCollection]
  exact ⟨4, _, hrun, rfl⟩

/-- Default-oracle corollary: `LineSegmentPathKt.cellIntersections` with `polylineIntersectionsModel`
returns `[floorFn p]` on singleton `[p]` (not the raw `Offset` float bits!). -/
theorem lineSegmentPathKt_cellIntersections_singleton_equiv
    (floorFn : UInt64 → UInt64) (segOracle : UInt64 → UInt64 → Array UInt64) (p : UInt64) :
    let (listAddr, h0) := allocCollection {} "java/util/List" #[boxOffset p]
    let (selfAddr, h1) := h0.alloc (.instance pathCls [("points", .heapRef listAddr)])
    let hooks := mkLineSegHooks (floorFn := floorFn) (segOracle := segOracle)
    ∃ setAddr endSt,
      Jvm.runJvmRes hooks 30 LineSegmentPathKt_cellIntersections_prog
        (initLineSegState [(0, .heapRef selfAddr)] h1) = some (.heapRef setAddr, endSt) ∧
      getCollectionElems? endSt.jvmHeap setAddr "java/util/Set" = some #[boxIntOffset (floorFn p)] := by
  simpa [polylineIntersectionsModel, dedupU64, insertAllU64, insertU64] using
    lineSegmentPathKt_cellIntersections_equiv (polylineIntersectionsModel floorFn segOracle) p []
      floorFn segOracle

end Geometry.KotlinJvmVerification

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

import Jvm
import models.LayoutAndAnchorsModel

namespace UiCommon.LayoutAnchorsJvmSemantics

export Jvm (JvmInstr setLocal)

open UiCommon.LayoutAnchorsModel

/-- Extension values for `LayoutDirectionAwareScopeExtensionsKt`, `PlaceableExtensionsKt`,
`LayoutCoordinatesExtensionsKt`, `DraggableAnchors2DConfig`, and `MapDraggableAnchors2D`. -/
inductive LayExt where
  | scope (isRtl : Bool)
  | layoutDir (isRtl : Bool)
  | rect (id : Nat)
  | intRect (id : Nat)
  | placeable (w h : UInt32)
  | layoutCoords (pos size : UInt64)
  | rectFromPosSize (pos size : UInt64)
  | anchorKey (k : Nat)
  | boxedOffset (o : UInt64)
  | offsetCompanion
  | anchorMap (xs : List (Nat × UInt64))
  | mapEntry (k : Nat) (o : UInt64)
  | entrySet (xs : List (Nat × UInt64))
  | entryIter (xs : List (Nat × UInt64))
  deriving DecidableEq, Repr, Inhabited

structure LayHeap where
  rectCorner : String → Nat → Bool → UInt64 := fun _ _ _ => 0
  intRectCorner : String → Nat → Bool → UInt64 := fun _ _ _ => 0
  intSizeToSize : UInt64 → UInt64 := fun s => s
  offsetUnspecified : UInt64 := 0x7FC000007FC00000
  offsetMinus : UInt64 → UInt64 → UInt64 := fun a b => a - b
  offsetDistSq : UInt64 → Float32 := fun _ => Float32.ofBits 0
  floatCmp : Float32 → Float32 → UInt32 := fun _ _ => 0
  mapHash : List (Nat × UInt64) → UInt32 := fun _ => 0
  mapToString : List (Nat × UInt64) → String := fun _ => "{}"

abbrev LVal := Jvm.JvmVal LayExt
abbrev LState := Jvm.JvmState LayExt LayHeap

def initLayJvmState (slots : List (Nat × LVal))
    (hp : LayHeap := {}) (jh : Jvm.JvmHeap LayExt := {}) : LState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def getField? (jh : Jvm.JvmHeap LayExt) (addr : Nat) (field : String) : Option LVal :=
  match jh.get? addr with
  | some (.instance _ fields) => fields.lookup field
  | _ => none

def linkedHashMapPut : List (Nat × UInt64) → Nat → UInt64 → List (Nat × UInt64)
  | [], k, o => [(k, o)]
  | (k', o') :: rest, k, o =>
    if k' == k then (k, o) :: rest else (k', o') :: linkedHashMapPut rest k o

/-- Order-independent finite-map equality matching `java.util.Map.equals`: two association lists
represent equal maps iff they agree on `lookup` for every key present in either list. -/
def anchorMapEq (xs ys : List (Nat × UInt64)) : Bool :=
  xs.all (fun p => ys.lookup p.1 == xs.lookup p.1) &&
  ys.all (fun p => xs.lookup p.1 == ys.lookup p.1)

theorem anchorMapEq_refl (xs : List (Nat × UInt64)) : anchorMapEq xs xs = true := by
  simp [anchorMapEq]

private theorem mem_of_lookup_eq_some {k : Nat} {v : UInt64} :
    ∀ {xs : List (Nat × UInt64)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h
      have hke : k = k' := eq_of_beq hk
      have hve : v' = v := Option.some.inj h
      subst hke; subst hve; exact List.Mem.head _
    | false =>
      rw [hk] at h
      exact List.Mem.tail _ (mem_of_lookup_eq_some h)

theorem anchorMapEq_iff_lookup (xs ys : List (Nat × UInt64)) :
    anchorMapEq xs ys = true ↔ ∀ k : Nat, xs.lookup k = ys.lookup k := by
  unfold anchorMapEq
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hxy, hyx⟩ k
    cases hx : xs.lookup k with
    | some v =>
      have hmem : (k, v) ∈ xs := mem_of_lookup_eq_some hx
      have heq := eq_of_beq (hxy (k, v) hmem)
      rw [hx] at heq
      exact heq.symm
    | none =>
      cases hy : ys.lookup k with
      | none => rfl
      | some v =>
        have hmem : (k, v) ∈ ys := mem_of_lookup_eq_some hy
        have heq := eq_of_beq (hyx (k, v) hmem)
        rw [hx, hy] at heq
        cases heq
  · intro h
    constructor
    · intro p _
      simp [h p.1]
    · intro p _
      simp [h p.1]

/-- Extensional equality on `LayExt` for `Intrinsics.areEqual`, whitelisting only structurally modeled
    value types (order-independent map equality for `.anchorMap`) and failing closed (`false`) on
    opaque/reference-identity interfaces (`.rect`, `.intRect`, `.placeable`, `.layoutCoords`, `.entrySet`,
    `.entryIter`, `.scope`). -/
def layBeqExt : LayExt → LayExt → Bool
  | .anchorMap xs, .anchorMap ys => anchorMapEq xs ys
  | .layoutDir a, .layoutDir b => a == b
  | .anchorKey a, .anchorKey b => a == b
  | .boxedOffset a, .boxedOffset b => a == b
  | .offsetCompanion, .offsetCompanion => true
  | .mapEntry k1 o1, .mapEntry k2 o2 => k1 == k2 && o1 == o2
  | _, _ => false

theorem layBeqExt_anchorMap_refl (xs : List (Nat × UInt64)) : layBeqExt (.anchorMap xs) (.anchorMap xs) = true :=
  anchorMapEq_refl xs

def layBaseHooks : Jvm.JvmHooks LayExt LayHeap where
  beqExt := layBeqExt
  isSubtypeOf sub sup :=
    sub == sup ||
    (sub == "java/util/LinkedHashMap" && sup == "java/util/Map") ||
    sup == "java/lang/Object"
  checkCast cls v :=
    match cls, v with
    | "java/util/Map", .ext (.anchorMap _) => some v
    | "java/lang/Iterable", .ext (.entrySet _) => some v
    | "java/util/Map$Entry", .ext (.mapEntry _ _) => some v
    | "androidx/compose/ui/geometry/Offset", .ext (.boxedOffset _) => some v
    | "androidx/compose/ui/geometry/Offset", .null => some .null
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  formatConcatArgExt _ hp v :=
    match v with
    | .ext (.anchorMap xs) => some (hp.mapToString xs)
    | _ => none
  resolveStatic st cls field _desc :=
    match cls, field with
    | "androidx/compose/ui/geometry/Offset", "Companion" => some (.ext .offsetCompanion)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/util/LinkedHashMap", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/LinkedHashMap" _) =>
        let h' := st.jvmHeap.set addr
          (.instance "java/util/LinkedHashMap" [("entries", .ext (.anchorMap []))])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/geometry/RectExtensionsKt", method,
        "(Landroidx/compose/ui/geometry/Rect;Landroidx/compose/ui/unit/LayoutDirection;)J",
        .ext (.layoutDir rtl) :: .ext (.rect rid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.rectCorner method rid rtl) :: rest })
    | "com/alexvanyo/composelife/geometry/RectExtensionsKt", method,
        "(Landroidx/compose/ui/unit/IntRect;Landroidx/compose/ui/unit/LayoutDirection;)J",
        .ext (.layoutDir rtl) :: .ext (.intRect rid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.intRectCorner method rid rtl) :: rest })
    | "androidx/compose/ui/unit/IntSize", "constructor-impl", "(J)J", v :: rest =>
      match v.asI64? with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .i64 s :: rest })
      | none => .inr none
    | "androidx/compose/ui/layout/LayoutCoordinatesKt", "positionInParent",
        "(Landroidx/compose/ui/layout/LayoutCoordinates;)J", .ext (.layoutCoords pos _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 pos :: rest })
    | "androidx/compose/ui/unit/IntSizeKt", "toSize-ozmzZPI", "(J)J", v :: rest =>
      match v.asI64? with
      | some s => .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.intSizeToSize s) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/RectKt", "Rect-tz77jQw", "(JJ)Landroidx/compose/ui/geometry/Rect;",
        sz :: pos :: rest =>
      match pos.asI64?, sz.asI64? with
      | some p, some s =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.rectFromPosSize p s) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "box-impl", "(J)Landroidx/compose/ui/geometry/Offset;", v :: rest =>
      match v.asI64? with
      | some o => .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset o) :: rest })
      | none => .inr none
    | "androidx/compose/ui/geometry/Offset", "minus-MK-Hz9U", "(JJ)J", b :: a :: rest =>
      match a.asI64?, b.asI64? with
      | some va, some vb =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (st.heap.offsetMinus va vb) :: rest })
      | _, _ => .inr none
    | "androidx/compose/ui/geometry/Offset", "getDistanceSquared-impl", "(J)F", v :: rest =>
      match v.asI64? with
      | some o => .inl (some { st with pc := st.pc + 1, stack := .f32 (st.heap.offsetDistSq o) :: rest })
      | none => .inr none
    | "java/lang/Float", "compare", "(FF)I", b :: a :: rest =>
      match a.asF32?, b.asF32? with
      | some fa, some fb =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.floatCmp fa fb) :: rest })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/ui/layout/Placeable", "getWidth", "()I", .ext (.placeable w _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
    | "androidx/compose/ui/layout/Placeable", "getHeight", "()I", .ext (.placeable _ h) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
    | "androidx/compose/ui/geometry/Offset", "unbox-impl", "()J", .ext (.boxedOffset o) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 o :: rest })
    | "androidx/compose/ui/geometry/Offset$Companion", "getUnspecified-F1C5BW0", "()J",
        .ext .offsetCompanion :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.offsetUnspecified :: rest })
    | "java/lang/Object", "hashCode", "()I", .ext (.anchorMap xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.mapHash xs) :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/util/LayoutDirectionAwareScope", "getLayoutDirection",
        "()Landroidx/compose/ui/unit/LayoutDirection;", .ext (.scope rtl) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutDir rtl) :: rest })
    | "androidx/compose/ui/layout/LayoutCoordinates", "getSize-YbymL2g", "()J",
        .ext (.layoutCoords _ sz) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
    | "java/util/Map", "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.boxedOffset o) :: .ext (.anchorKey k) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/util/LinkedHashMap" fields) =>
        match fields.lookup "entries" with
        | some (.ext (.anchorMap xs)) =>
          let prev : LVal :=
            match xs.lookup k with
            | some old => .ext (.boxedOffset old)
            | none => .null
          let xs' := linkedHashMapPut xs k o
          let h' := st.jvmHeap.set addr
            (.instance "java/util/LinkedHashMap" [("entries", .ext (.anchorMap xs'))])
          .inl (some { st with pc := st.pc + 1, stack := prev :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Map", "get", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.anchorKey k) :: .ext (.anchorMap xs) :: rest =>
      let res : LVal := match xs.lookup k with | some o => .ext (.boxedOffset o) | none => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "java/util/Map", "containsKey", "(Ljava/lang/Object;)Z",
        .ext (.anchorKey k) :: .ext (.anchorMap xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (xs.lookup k).isSome :: rest })
    | "java/util/Map", "size", "()I", .ext (.anchorMap xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat xs.length) :: rest })
    | "java/util/Map", "entrySet", "()Ljava/util/Set;", .ext (.anchorMap xs) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySet xs) :: rest })
    | "java/lang/Iterable", "iterator", "()Ljava/util/Iterator;", .ext (.entrySet xs) :: rest =>
      let (addr, h') := st.jvmHeap.alloc (.instance "Iter" [("rem", .ext (.entryIter xs))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef addr :: rest =>
      match getField? st.jvmHeap addr "rem" with
      | some (.ext (.entryIter xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .bool (!xs.isEmpty) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "Iter" fields) =>
        match fields.lookup "rem" with
        | some (.ext (.entryIter ((k, o) :: xs))) =>
          let h' := st.jvmHeap.set addr (.instance "Iter" [("rem", .ext (.entryIter xs))])
          .inl (some { st with pc := st.pc + 1, stack := .ext (.mapEntry k o) :: rest, jvmHeap := h' })
        | _ => .inr none
      | _ => .inr none
    | "java/util/Map$Entry", "getKey", "()Ljava/lang/Object;", .ext (.mapEntry k _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.anchorKey k) :: rest })
    | "java/util/Map$Entry", "getValue", "()Ljava/lang/Object;", .ext (.mapEntry _ o) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedOffset o) :: rest })
    | _, _, _, _ => .inr none

end UiCommon.LayoutAnchorsJvmSemantics

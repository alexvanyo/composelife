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
import Jvm.Proofs
import Jvm.Tactics
import KotlinJvmBytecode

namespace UiCommon.KotlinJvmVerification

open UiCommon.KotlinJvmBytecode

set_option maxRecDepth 24000

/-!
# Direct JVM Bytecode Verification of `AnimatedContent` Layout & MeasurePolicy Inner Classes (4 Classes, 21 Methods)

Verifies all 21 lifted desktop JVM bytecode methods (plus `AnimatedContentKt_AnimatedContent_3_1_measure_handlers`)
across:
1. `AnimatedContentKt$AnimatedContent$ConstraintsType` (8 methods): full data class contract (`<init>`,
   `isLookahead`, `component1`, `copy`, `copy$default`, `toString`, `hashCode`, `equals`).
2. `AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1` (3 methods): `AnimatedVisibilityScope`
   wrapper forwarding `getTransition()` to `$enterExitTransition` and `animateEnterExit(...)` to the interface default.
3. `AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1` (2 methods): `Map.Entry`
   comparator delegating key comparison to `targetRenderingComparator` (including live dispatch into lifted
   `defaultTargetRenderingComparator$$inlined$compareBy$1`).
4. `AnimatedContentKt$AnimatedContent$3$1` (8 methods + try/finally exception handlers):
   - Single-state measurement (`TargetState.Single(s)`): balances `Snapshot.withoutReadObservation`, caches
     constraints in `ConstraintsCache`, and lays out at `placeable(s).size`.
   - In-progress predictive-back measurement (`TargetState.InProgress(cur, prov, p)`): preserves both `cur`
     and `prov`, updates constraints cache for `cur`/`prov` while keeping cached constraints for exiting
     targets, and interpolates container size via `IntSizeLerpKt.lerp`.
   - Placement lambda (`measure$lambda$2`): sorts entries via the lifted `compareBy` comparator so
     `provisional` renders first, `current` second, and exiting targets last, aligned via `contentAlignment`.
   - Intrinsic measurements (`maxIntrinsicHeight`, `maxIntrinsicWidth`, `minIntrinsicHeight`, `minIntrinsicWidth`):
     map measurables through `DefaultIntrinsicMeasurable`, build `IntrinsicsMeasureScope`, invoke `measure(..., true)`
     bypassing `Snapshot.withoutReadObservation`, and return the measured height/width.
   - Exception safety: when an exception is thrown inside `Snapshot.withoutReadObservation`, the lifted
     `finally` handler (`AnimatedContentKt_AnimatedContent_3_1_measure_handlers`) still invokes
     `restoreNonObservable` before rethrowing.
-/

/-! ### Self-Contained Semantics, Domain Heap, and Hooks -/

private abbrev aclClsConstraintsType : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsType"
private abbrev aclClsConstraintsCache : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache"
private abbrev aclClsLayoutId : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId"
private abbrev aclClsUpdatedScope : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1"
private abbrev aclClsCompareBy : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1"
private abbrev aclClsDefaultCmp : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1"
private abbrev aclClsMeasurePolicy : String :=
  "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1"
private abbrev aclClsSingle : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$Single"
private abbrev aclClsInProgress : String :=
  "com/alexvanyo/composelife/ui/util/TargetState$InProgress"
private abbrev aclClsDefIntrinsic : String :=
  "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable"
private abbrev aclClsFixedPlaceable : String :=
  "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable"
private abbrev aclClsIntScope : String :=
  "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope"

private inductive AclExt where
  | unitObj
  | transition (id : Nat)
  | modifier (tag : String)
  | enterTr (id : Nat)
  | exitTr (id : Nat)
  | measureScope (id : Nat)
  | intrinsicScope (id : Nat)
  | layoutDir (id : Nat)
  | alignment (id : Nat)
  | placementScope (id : Nat)
  | measurable (target : String) (w h : UInt32)
  | intrinsicMeasurable (target : String) (minW maxW minH maxH : UInt32)
  | placeable (target : String) (w h : UInt32) (measuredConstraints : UInt64)
  | boxedConstraints (c : UInt64)
  | boxedFloat (f : Float32)
  | measureResult (w h : UInt32) (placementFn : String)
  | placementClosure (bsm : String)
  | animatedContentState (id : Nat)
  | idContentKeyFn
  | mapRef (id : Nat)
  | listRef (id : Nat)
  | entrySetRef (mapId : Nat)
  | mapEntry (k v : String) (valObj : Nat)
  | iterRef (id : Nat)
  | snapshotCompanion
  | snapshotObj (id : Nat)
  | readObserver (id : Nat)
  | minMax (isMax : Bool)
  | widthHeight (isWidth : Bool)
  | dummyObj (tag : String)
  deriving Inhabited

private abbrev AclVal := Jvm.JvmVal AclExt

private structure AclMapEntry where
  key : AclVal
  val : AclVal
  deriving Inhabited

private structure AclHeap where
  isLookingAheadVal : Bool := false
  layoutDirId : Nat := 0
  targetStateVal : AclVal := .null
  maps : List (Nat × List AclMapEntry) := []
  nextMapId : Nat := 10
  lists : List (Nat × List AclVal) := []
  nextListId : Nat := 10
  iters : List (Nat × List AclVal) := []
  nextIterId : Nat := 10
  entryVals : List (Nat × AclVal) := []
  nextEntryValId : Nat := 0
  snapshotCurrentId : Option Nat := some 1
  snapshotEnterCount : Nat := 0
  snapshotRestoreCount : Nat := 0
  placedTargets : List (String × UInt64) := []
  placedAlignmentOffsets : List UInt64 := []
  createdConstraints : List (UInt32 × UInt32 × UInt32 × UInt32) := []
  intrinsicQueries : List (String × String × UInt32) := []
  lastMeasureConstraints : List (String × UInt64) := []
  deriving Inhabited

private abbrev AclState := Jvm.JvmState AclExt AclHeap

private def aclInitState (slots : List (Nat × AclVal))
    (hp : AclHeap := {}) (jh : Jvm.JvmHeap AclExt := {}) : AclState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def aclBeqExt : AclExt → AclExt → Bool
  | .unitObj, .unitObj => true
  | .transition a, .transition b => a == b
  | .modifier a, .modifier b => a == b
  | .enterTr a, .enterTr b => a == b
  | .exitTr a, .exitTr b => a == b
  | .measureScope a, .measureScope b => a == b
  | .intrinsicScope a, .intrinsicScope b => a == b
  | .layoutDir a, .layoutDir b => a == b
  | .alignment a, .alignment b => a == b
  | .placementScope a, .placementScope b => a == b
  | .measurable t1 w1 h1, .measurable t2 w2 h2 => t1 == t2 && w1 == w2 && h1 == h2
  | .intrinsicMeasurable t1 w1 W1 h1 H1, .intrinsicMeasurable t2 w2 W2 h2 H2 =>
    t1 == t2 && w1 == w2 && W1 == W2 && h1 == h2 && H1 == H2
  | .placeable t1 w1 h1 c1, .placeable t2 w2 h2 c2 => t1 == t2 && w1 == w2 && h1 == h2 && c1 == c2
  | .boxedConstraints a, .boxedConstraints b => a == b
  | .boxedFloat a, .boxedFloat b => a.toBits == b.toBits
  | .measureResult w1 h1 f1, .measureResult w2 h2 f2 => w1 == w2 && h1 == h2 && f1 == f2
  | .placementClosure a, .placementClosure b => a == b
  | .animatedContentState a, .animatedContentState b => a == b
  | .idContentKeyFn, .idContentKeyFn => true
  | .mapRef a, .mapRef b => a == b
  | .listRef a, .listRef b => a == b
  | .entrySetRef a, .entrySetRef b => a == b
  | .mapEntry k1 v1 o1, .mapEntry k2 v2 o2 => k1 == k2 && v1 == v2 && o1 == o2
  | .iterRef a, .iterRef b => a == b
  | .snapshotCompanion, .snapshotCompanion => true
  | .snapshotObj a, .snapshotObj b => a == b
  | .readObserver a, .readObserver b => a == b
  | .minMax a, .minMax b => a == b
  | .widthHeight a, .widthHeight b => a == b
  | .dummyObj a, .dummyObj b => a == b
  | _, _ => false

/-- Structural key equality for map lookups (handles Strings and `ConstraintsType` heap objects). -/
private def aclKeyEq (jh : Jvm.JvmHeap AclExt) (a b : AclVal) : Bool :=
  match a, b with
  | .str s1, .str s2 => s1 == s2
  | .heapRef r1, .heapRef r2 =>
    if r1 == r2 then true
    else
      match jh.get? r1, jh.get? r2 with
      | some (.instance c1 f1), some (.instance c2 f2) =>
        if c1 == aclClsConstraintsType && c2 == aclClsConstraintsType then
          match (f1.find? (fun p => p.1 == "isLookahead")).map Prod.snd,
                (f2.find? (fun p => p.1 == "isLookahead")).map Prod.snd with
          | some (.i32 v1), some (.i32 v2) => v1 == v2
          | _, _ => false
        else false
      | _, _ => false
  | .ext x, .ext y => aclBeqExt x y
  | .i32 x, .i32 y => x == y
  | .null, .null => true
  | _, _ => false

private def aclMapLookup (jh : Jvm.JvmHeap AclExt) (hp : AclHeap) (mapId : Nat) (k : AclVal) :
    Option AclVal :=
  match hp.maps.find? (fun p => p.1 == mapId) with
  | some (_, entries) => (entries.find? (fun e => aclKeyEq jh e.key k)).map (·.val)
  | none => none

private def aclMapEntries (hp : AclHeap) (mapId : Nat) : List AclMapEntry :=
  match hp.maps.find? (fun p => p.1 == mapId) with
  | some (_, entries) => entries
  | none => []

private def aclMapPut (jh : Jvm.JvmHeap AclExt) (hp : AclHeap) (mapId : Nat) (k v : AclVal) :
    AclHeap :=
  let updateEntries (es : List AclMapEntry) : List AclMapEntry :=
    if es.any (fun e => aclKeyEq jh e.key k) then
      es.map (fun e => if aclKeyEq jh e.key k then { key := k, val := v } else e)
    else
      es ++ [{ key := k, val := v }]
  let maps' :=
    if hp.maps.any (fun p => p.1 == mapId) then
      hp.maps.map (fun p => if p.1 == mapId then (mapId, updateEntries p.2) else p)
    else
      (mapId, [{ key := k, val := v }]) :: hp.maps
  { hp with maps := maps' }

private def aclAllocMap (hp : AclHeap) : Nat × AclHeap :=
  let id := hp.nextMapId
  (id, { hp with maps := (id, []) :: hp.maps, nextMapId := id + 1 })

private def aclAllocList (hp : AclHeap) : Nat × AclHeap :=
  let id := hp.nextListId
  (id, { hp with lists := (id, []) :: hp.lists, nextListId := id + 1 })

private def aclListGet (hp : AclHeap) (listId : Nat) : List AclVal :=
  match hp.lists.find? (fun p => p.1 == listId) with
  | some (_, xs) => xs
  | none => []

private def aclListAdd (hp : AclHeap) (listId : Nat) (v : AclVal) : AclHeap :=
  let lists' := hp.lists.map (fun p => if p.1 == listId then (listId, p.2 ++ [v]) else p)
  { hp with lists := lists' }

private def aclAllocIter (hp : AclHeap) (elems : List AclVal) : Nat × AclHeap :=
  let id := hp.nextIterId
  (id, { hp with iters := (id, elems) :: hp.iters, nextIterId := id + 1 })

private def aclIterPeek (hp : AclHeap) (iterId : Nat) : List AclVal :=
  match hp.iters.find? (fun p => p.1 == iterId) with
  | some (_, xs) => xs
  | none => []

private def aclIterAdvance (hp : AclHeap) (iterId : Nat) : Option (AclVal × AclHeap) :=
  match aclIterPeek hp iterId with
  | [] => none
  | x :: xs =>
    let iters' := hp.iters.map (fun p => if p.1 == iterId then (iterId, xs) else p)
    some (x, { hp with iters := iters' })

private def aclMkEntryVals (hp : AclHeap) (entries : List AclMapEntry) :
    List AclVal × AclHeap :=
  entries.foldl (fun (acc, h) e =>
    let kStr := match e.key with | .str s => s | _ => ""
    let oid := h.nextEntryValId
    let h' := { h with entryVals := (oid, e.val) :: h.entryVals, nextEntryValId := oid + 1 }
    (acc ++ [.ext (.mapEntry kStr "" oid)], h')
  ) ([], hp)

private def aclLookupEntryVal (hp : AclHeap) (oid : Nat) : Option AclVal :=
  (hp.entryVals.find? (fun p => p.1 == oid)).map Prod.snd

private def aclPackIntSize (w h : UInt32) : UInt64 :=
  (w.toUInt64 <<< 32) ||| h.toUInt64

/-- Exact kernel-reducible `Int` linear interpolation matching
`androidx.compose.ui.util.lerp(start: Int, stop: Int, fraction: Float)`:
`start + ((stop - start) * fraction.toDouble()).roundToInt()`.
Decodes IEEE-754 binary32 `fraction` directly in exact integer arithmetic (failing closed on `NaN`
or `±Inf`) and applies Java `Math.round` (half towards `+∞`), clamping the delta to `Int32` range. -/
private def aclLerpInt (start stop : UInt32) (fraction : Float32) : Option UInt32 :=
  let bits : Nat := fraction.toBits.toNat
  let signNeg : Bool := (bits >>> 31) != 0
  let exp : Nat := (bits >>> 23) &&& 0xFF
  let frac : Nat := bits &&& 0x7FFFFF
  if exp == 255 then none
  else if exp == 0 && frac == 0 then some start
  else
    let mant : Int := Int.ofNat (if exp == 0 then frac else (1 <<< 23) + frac)
    let shift : Int := if exp == 0 then -149 else Int.ofNat exp - 150
    let diff : Int := (stop - start).toInt32.toInt
    let signedProd : Int := if signNeg then -(diff * mant) else diff * mant
    let rounded : Int :=
      if shift ≥ 0 then
        signedProd * Int.ofNat (1 <<< shift.toNat)
      else
        let k : Nat := (-shift).toNat
        let denom : Int := Int.ofNat (1 <<< k)
        let half : Int := Int.ofNat (1 <<< (k - 1))
        Int.fdiv (signedProd + half) denom
    let clamped : Int :=
      if rounded > 2147483647 then 2147483647
      else if rounded < -2147483648 then -2147483648
      else rounded
    let deltaU32 : UInt32 :=
      if clamped ≥ 0 then UInt32.ofNat clamped.toNat
      else UInt32.ofNat (0x100000000 - (-clamped).toNat)
    some (start + deltaU32)

/-- Matches `IntSizeLerpKt.lerp-e0twbBA(start: IntSize, stop: IntSize, fraction: Float)`. -/
private def aclLerpIntSize (start stop : UInt64) (fraction : Float32) : Option UInt64 :=
  let sw := (start >>> 32).toUInt32
  let sh := start.toUInt32
  let ew := (stop >>> 32).toUInt32
  let eh := stop.toUInt32
  match aclLerpInt sw ew fraction, aclLerpInt sh eh fraction with
  | some rw, some rh => some (aclPackIntSize rw rh)
  | _, _ => none

private def aclIsSubtypeOf (sub sup : String) : Bool :=
  match sub, sup with
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1",
      "java/util/Comparator"
  | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1",
      "java/util/Comparator"
  | "com/alexvanyo/composelife/ui/util/TargetState$Single",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "com/alexvanyo/composelife/ui/util/TargetState$InProgress",
      "com/alexvanyo/composelife/ui/util/TargetState"
  | "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable",
      "androidx/compose/ui/layout/Measurable"
  | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable",
      "androidx/compose/ui/layout/Placeable"
  | "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope",
      "androidx/compose/ui/layout/MeasureScope"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "java/util/NoSuchElementException", "java/lang/RuntimeException"
  | "java/util/NoSuchElementException", "java/lang/Exception"
  | "java/util/NoSuchElementException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf sub sup

private def aclCheckCast (cls : String) (v : AclVal) : Option AclVal :=
  match cls, v with
  | "java/lang/Iterable", .ext (.listRef _) => some v
  | "java/lang/Iterable", .ext (.entrySetRef _) => some v
  | "java/util/Collection", .ext (.listRef _) => some v
  | "java/util/List", .ext (.listRef _) => some v
  | "java/util/Map", .ext (.mapRef _) => some v
  | "java/util/Map$Entry", .ext (.mapEntry _ _ _) => some v
  | "androidx/compose/ui/layout/Measurable", .ext (.measurable _ _ _) => some v
  | "androidx/compose/ui/layout/IntrinsicMeasurable", .ext (.intrinsicMeasurable _ _ _ _ _) => some v
  | "androidx/compose/ui/layout/Placeable", .ext (.placeable _ _ _ _) => some v
  | "androidx/compose/ui/unit/Constraints", .ext (.boxedConstraints _) => some v
  | "androidx/compose/ui/unit/Density", .ext (.intrinsicScope _) => some v
  | "java/lang/Comparable", .ext (.boxedFloat _) => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def aclCallVoid (hooks : Jvm.JvmHooks AclExt AclHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AclVal))
    (st : AclState) (rest : List AclVal) :
    Option (Option AclState ⊕ Option AclVal) :=
  let subSt := aclInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (.unit, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def aclCallVal (hooks : Jvm.JvmHooks AclExt AclHeap) (fuel : Nat)
    (prog : List Jvm.JvmInstr) (slots : List (Nat × AclVal))
    (st : AclState) (rest : List AclVal) :
    Option (Option AclState ⊕ Option AclVal) :=
  let subSt := aclInitState slots st.heap st.jvmHeap
  match Jvm.runJvmResFast hooks fuel prog 0 prog subSt with
  | some (ret, endSt) =>
    some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
  | _ => some (.inr none)

private def aclInsertSorted (cmp : AclVal → AclVal → Option Int32) (x : AclVal) :
    List AclVal → Option (List AclVal)
  | [] => some [x]
  | y :: ys =>
    match cmp x y with
    | some c =>
      if c ≤ 0 then some (x :: y :: ys)
      else (aclInsertSorted cmp x ys).map (y :: ·)
    | none => none

private def aclSortWith (cmp : AclVal → AclVal → Option Int32) :
    List AclVal → Option (List AclVal)
  | [] => some []
  | x :: xs =>
    match aclSortWith cmp xs with
    | some sorted => aclInsertSorted cmp x sorted
    | none => none

private def aclCompareFloats (a b : Float32) : Int32 :=
  if a.toBits == b.toBits then 0
  else if a < b then -1
  else 1

private def aclMkHooks
    (runInvokeSpecial : AclState → String → String → String →
      Option (Option AclState ⊕ Option AclVal) := fun _ _ _ _ => none)
    (runInvokeStatic : AclState → String → String → String →
      Option (Option AclState ⊕ Option AclVal) := fun _ _ _ _ => none)
    (runInvokeVirtual : AclState → String → String → String →
      Option (Option AclState ⊕ Option AclVal) := fun _ _ _ _ => none)
    (runInvokeInterface : AclState → String → String → String →
      Option (Option AclState ⊕ Option AclVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks AclExt AclHeap where
  beqExt := aclBeqExt
  beqRefExt := fun a b => some (aclBeqExt a b)
  isZero? := fun v => v.asI32?.map (· == 0)
  iteZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => t | some false => e | none => none
  iteNonZero? := fun v t e =>
    match v.asI32?.map (· == 0) with | some true => e | some false => t | none => none
  isSubtypeOf := aclIsSubtypeOf
  checkCast := aclCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax", "Min" => some (.ext (.minMax false))
    | "com/alexvanyo/composelife/ui/util/IntrinsicMinMax", "Max" => some (.ext (.minMax true))
    | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight", "Width" => some (.ext (.widthHeight true))
    | "com/alexvanyo/composelife/ui/util/IntrinsicWidthHeight", "Height" => some (.ext (.widthHeight false))
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    match cls with
    | "java/util/LinkedHashMap" =>
      let (mid, hp') := aclAllocMap st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mapRef mid) :: st.stack, heap := hp' })
    | "java/util/ArrayList" =>
      let (lid, hp') := aclAllocList st.heap
      .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: st.stack, heap := hp' })
    | _ =>
      let initFields : List (String × AclVal) :=
        match cls with
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsType" =>
          [("isLookahead", .i32 0)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1" =>
          [("$enterExitTransition", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1" =>
          [("$comparator", .null)]
        | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1" =>
          [("$animatedContentState", .null), ("$targetsWithConstraints", .null),
           ("$targetRenderingComparator", .null), ("$contentAlignment", .null)]
        | "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable" =>
          [("measurable", .null), ("minMax", .null), ("widthHeight", .null)]
        | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
          [("measuredSize", .i64 0)]
        | "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope" =>
          [("$$delegate_0", .null), ("layoutDirection", .null)]
        | _ => []
      let (addr, h') := st.jvmHeap.allocFast (.instance cls initFields)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, desc with
    | "LambdaMetafactory",
        "(Ljava/util/Map;Ljava/util/Comparator;Landroidx/compose/ui/Alignment;JLandroidx/compose/ui/layout/MeasureScope;)Lkotlin/jvm/functions/Function1;" =>
      match st.stack with
      | _ms :: _sz :: _align :: _cmp :: _pmap :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.placementClosure bsmArg) :: rest })
      | _ => .inr none
    | _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Object" =>
        match method, desc, st.stack with
        | "<init>", "()V", _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/util/LinkedHashMap" =>
        match method, desc, st.stack with
        | "<init>", "(I)V", _cap :: .ext (.mapRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "java/util/ArrayList" =>
        match method, desc, st.stack with
        | "<init>", "(I)V", _cap :: .ext (.listRef _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | "androidx/compose/animation/AnimatedVisibilityScope" =>
        match method, desc, st.stack with
        | "animateEnterExit",
            "(Landroidx/compose/ui/Modifier;Landroidx/compose/animation/EnterTransition;Landroidx/compose/animation/ExitTransition;Ljava/lang/String;)Landroidx/compose/ui/Modifier;",
            .str lbl :: _exit :: _enter :: .ext (.modifier m) :: _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.modifier (m ++ "+enterExit:" ++ lbl)) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/Placeable" =>
        match method, desc, st.stack with
        | "<init>", "()V", .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeStatic st cls method desc :=
    match runInvokeStatic st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "kotlin/jvm/internal/Intrinsics" =>
        match method, desc, st.stack with
        | "checkNotNullParameter", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | "checkNotNull", "(Ljava/lang/Object;Ljava/lang/String;)V", _ :: v :: rest =>
          if v.isNull then .inr none
          else .inl (some { st with pc := st.pc + 1, stack := rest })
        | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
          let eq : UInt32 := if aclKeyEq st.jvmHeap a b then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 eq :: rest })
        | _, _, _ => .inr none
      | "java/lang/Boolean" =>
        match method, desc, st.stack with
        | "hashCode", "(Z)I", v :: rest =>
          match v.asI32? with
          | some x =>
            let h : UInt32 := if x == 0 then 1237 else 1231
            .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "java/lang/Float" =>
        match method, desc, st.stack with
        | "valueOf", "(F)Ljava/lang/Float;", .f32 f :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedFloat f) :: rest })
        | _, _, _ => .inr none
      | "kotlin/comparisons/ComparisonsKt" =>
        match method, desc, st.stack with
        | "compareValues", "(Ljava/lang/Comparable;Ljava/lang/Comparable;)I",
            .ext (.boxedFloat b) :: .ext (.boxedFloat a) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (aclCompareFloats a b).toUInt32 :: rest })
        | _, _, _ => .inr none
      | "kotlin/collections/CollectionsKt" =>
        match method, desc, st.stack with
        | "collectionSizeOrDefault", "(Ljava/lang/Iterable;I)I", _def :: .ext (.listRef lid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (aclListGet st.heap lid).length) :: rest })
        | _, _, _ => .inr none
      | "kotlin/collections/MapsKt" =>
        match method, desc, st.stack with
        | "mapCapacity", "(I)I", .i32 n :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 n :: rest })
        | "getValue", "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;",
            k :: .ext (.mapRef mid) :: rest =>
          match aclMapLookup st.jvmHeap st.heap mid k with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "kotlin/ranges/RangesKt" =>
        match method, desc, st.stack with
        | "coerceAtLeast", "(II)I", .i32 lo :: .i32 v :: rest =>
          let r := if v.toInt32 < lo.toInt32 then lo else v
          .inl (some { st with pc := st.pc + 1, stack := .i32 r :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/LayoutIdKt" =>
        match method, desc, st.stack with
        | "getLayoutId", "(Landroidx/compose/ui/layout/Measurable;)Ljava/lang/Object;",
            .ext (.measurable tgt _ _) :: rest =>
          let (addr, jh') := st.jvmHeap.allocFast (.instance aclClsLayoutId [("value", .str tgt)])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
        | "getLayoutId", "(Landroidx/compose/ui/layout/Measurable;)Ljava/lang/Object;",
            .heapRef addr :: rest =>
          match st.jvmHeap.readField? (.heapRef addr) "measurable" with
          | some (.ext (.intrinsicMeasurable tgt _ _ _ _)) =>
            let (idAddr, jh') := st.jvmHeap.allocFast (.instance aclClsLayoutId [("value", .str tgt)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef idAddr :: rest, jvmHeap := jh' })
          | _ => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/Constraints" =>
        match method, desc, st.stack with
        | "box-impl", "(J)Landroidx/compose/ui/unit/Constraints;", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedConstraints c) :: rest })
        | "getMaxWidth-impl", "(J)I", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (c >>> 32).toUInt32 :: rest })
        | "getMaxHeight-impl", "(J)I", .i64 c :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 c.toUInt32 :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/IntSize" =>
        match method, desc, st.stack with
        | "constructor-impl", "(J)J", .i64 v :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/ConstraintsKt" =>
        match method, desc, st.stack with
        | "Constraints$default", "(IIIIILjava/lang/Object;)J",
            .null :: .i32 mask :: .i32 maxH :: .i32 minH :: .i32 maxW :: .i32 minW :: rest =>
          let effMinW : UInt32 := if (mask &&& 1) != 0 then 0 else minW
          let effMaxW : UInt32 := if (mask &&& 2) != 0 then 0x7FFFFFFF else maxW
          let effMinH : UInt32 := if (mask &&& 4) != 0 then 0 else minH
          let effMaxH : UInt32 := if (mask &&& 8) != 0 then 0x7FFFFFFF else maxH
          let hp' := { st.heap with
            createdConstraints := st.heap.createdConstraints ++ [(effMinW, effMaxW, effMinH, effMaxH)] }
          .inl (some { st with pc := st.pc + 1, stack := .i64 (aclPackIntSize effMaxW effMaxH) :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/geometry/IntSizeLerpKt" =>
        match method, desc, st.stack with
        | "lerp-e0twbBA", "(JJF)J", .f32 p :: .i64 stop :: .i64 start :: rest =>
          match aclLerpIntSize start stop p with
          | some res => .inl (some { st with pc := st.pc + 1, stack := .i64 res :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/MeasureScope" =>
        match method, desc, st.stack with
        | "layout$default",
            "(Landroidx/compose/ui/layout/MeasureScope;IILjava/util/Map;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/ui/layout/MeasureResult;",
            _marker :: _mask :: .ext (.placementClosure bsm) :: _al :: .i32 h :: .i32 w :: _ms :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.measureResult w h bsm) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/Placeable$PlacementScope" =>
        match method, desc, st.stack with
        | "place-70tqf50$default",
            "(Landroidx/compose/ui/layout/Placeable$PlacementScope;Landroidx/compose/ui/layout/Placeable;JFILjava/lang/Object;)V",
            _marker :: _mask :: _z :: .i64 off :: .ext (.placeable tgt _ _ _) :: _ps :: rest =>
          let hp' := { st.heap with
            placedTargets := st.heap.placedTargets ++ [(tgt, off)],
            placedAlignmentOffsets := st.heap.placedAlignmentOffsets ++ [off] }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "androidx/compose/runtime/snapshots/Snapshot$Companion" =>
        match method, desc, st.stack with
        | "getCurrentThreadSnapshot", "()Landroidx/compose/runtime/snapshots/Snapshot;",
            .ext .snapshotCompanion :: rest =>
          let ret : AclVal := match st.heap.snapshotCurrentId with
            | some sid => .ext (.snapshotObj sid)
            | none => .null
          .inl (some { st with pc := st.pc + 1, stack := ret :: rest })
        | "makeCurrentNonObservable",
            "(Landroidx/compose/runtime/snapshots/Snapshot;)Landroidx/compose/runtime/snapshots/Snapshot;",
            _snap :: .ext .snapshotCompanion :: rest =>
          let hp' := { st.heap with snapshotEnterCount := st.heap.snapshotEnterCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.snapshotObj 99) :: rest, heap := hp' })
        | "restoreNonObservable",
            "(Landroidx/compose/runtime/snapshots/Snapshot;Landroidx/compose/runtime/snapshots/Snapshot;Lkotlin/jvm/functions/Function1;)V",
            _ro :: _nonObs :: _prev :: .ext .snapshotCompanion :: rest =>
          let hp' := { st.heap with snapshotRestoreCount := st.heap.snapshotRestoreCount + 1 }
          .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/runtime/snapshots/Snapshot" =>
        match method, desc, st.stack with
        | "getReadObserver", "()Lkotlin/jvm/functions/Function1;", .ext (.snapshotObj sid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.readObserver sid) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/unit/Constraints" =>
        match method, desc, st.stack with
        | "unbox-impl", "()J", .ext (.boxedConstraints c) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i64 c :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
        match method, desc, st.stack with
        | "setMeasuredSize-ozmzZPI", "(J)V", .i64 sz :: .heapRef addr :: rest =>
          let jh' := st.jvmHeap.writeField addr "measuredSize" (.i64 sz)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/Placeable" =>
        match method, desc, st.stack with
        | "getWidth", "()I", .ext (.placeable _ w _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
        | "getHeight", "()I", .ext (.placeable _ _ h _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | "getWidth", "()I", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" _) =>
            match st.jvmHeap.readField? (.heapRef addr) "measuredSize" with
            | some (.i64 sz) => .inl (some { st with pc := st.pc + 1, stack := .i32 (sz >>> 32).toUInt32 :: rest })
            | _ => .inr none
          | _ => .inr none
        | "getHeight", "()I", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" _) =>
            match st.jvmHeap.readField? (.heapRef addr) "measuredSize" with
            | some (.i64 sz) => .inl (some { st with pc := st.pc + 1, stack := .i32 sz.toUInt32 :: rest })
            | _ => .inr none
          | _ => .inr none
        | _, _, _ => .inr none
      | _ => .inr none
  stepInvokeInterface st cls method desc :=
    match runInvokeInterface st cls method desc with
    | some r => r
    | none =>
      match cls with
      | "java/lang/Iterable" =>
        match method, desc, st.stack with
        | "iterator", "()Ljava/util/Iterator;", .ext (.listRef lid) :: rest =>
          let (iid, hp') := aclAllocIter st.heap (aclListGet st.heap lid)
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp' })
        | "iterator", "()Ljava/util/Iterator;", .ext (.entrySetRef mid) :: rest =>
          let (eVals, hp1) := aclMkEntryVals st.heap (aclMapEntries st.heap mid)
          let (iid, hp2) := aclAllocIter hp1 eVals
          .inl (some { st with pc := st.pc + 1, stack := .ext (.iterRef iid) :: rest, heap := hp2 })
        | _, _, _ => .inr none
      | "java/util/Iterator" =>
        match method, desc, st.stack with
        | "hasNext", "()Z", .ext (.iterRef iid) :: rest =>
          let b : UInt32 := if (aclIterPeek st.heap iid).isEmpty then 0 else 1
          .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
        | "next", "()Ljava/lang/Object;", .ext (.iterRef iid) :: rest =>
          match aclIterAdvance st.heap iid with
          | some (v, hp') => .inl (some { st with pc := st.pc + 1, stack := v :: rest, heap := hp' })
          | none => .inr none
        | _, _, _ => .inr none
      | "java/util/List" =>
        match method, desc, st.stack with
        | "size", "()I", .ext (.listRef lid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (aclListGet st.heap lid).length) :: rest })
        | "get", "(I)Ljava/lang/Object;", .i32 idx :: .ext (.listRef lid) :: rest =>
          match (aclListGet st.heap lid)[idx.toNat]? with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "java/util/Collection" =>
        match method, desc, st.stack with
        | "size", "()I", .ext (.listRef lid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (aclListGet st.heap lid).length) :: rest })
        | "add", "(Ljava/lang/Object;)Z", v :: .ext (.listRef lid) :: rest =>
          let hp' := aclListAdd st.heap lid v
          .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "java/util/Map" =>
        match method, desc, st.stack with
        | "size", "()I", .ext (.mapRef mid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (aclMapEntries st.heap mid).length) :: rest })
        | "put", "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;",
            v :: k :: .ext (.mapRef mid) :: rest =>
          let prev := (aclMapLookup st.jvmHeap st.heap mid k).getD .null
          let hp' := aclMapPut st.jvmHeap st.heap mid k v
          .inl (some { st with pc := st.pc + 1, stack := prev :: rest, heap := hp' })
        | "containsKey", "(Ljava/lang/Object;)Z", k :: .ext (.mapRef mid) :: rest =>
          let b : UInt32 := if (aclMapLookup st.jvmHeap st.heap mid k).isSome then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
        | "entrySet", "()Ljava/util/Set;", .ext (.mapRef mid) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.entrySetRef mid) :: rest })
        | _, _, _ => .inr none
      | "java/util/Map$Entry" =>
        match method, desc, st.stack with
        | "getKey", "()Ljava/lang/Object;", .ext (.mapEntry k _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .str k :: rest })
        | "getValue", "()Ljava/lang/Object;", .ext (.mapEntry _ _ oid) :: rest =>
          match aclLookupEntryVal st.heap oid with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/MeasureScope" =>
        match method, desc, st.stack with
        | "isLookingAhead", "()Z", _recv :: rest =>
          let b : UInt32 := if st.heap.isLookingAheadVal then 1 else 0
          .inl (some { st with pc := st.pc + 1, stack := .i32 b :: rest })
        | "getLayoutDirection", "()Landroidx/compose/ui/unit/LayoutDirection;", _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutDir st.heap.layoutDirId) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/IntrinsicMeasureScope" =>
        match method, desc, st.stack with
        | "getLayoutDirection", "()Landroidx/compose/ui/unit/LayoutDirection;", _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.layoutDir st.heap.layoutDirId) :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/MeasureResult" =>
        match method, desc, st.stack with
        | "getWidth", "()I", .ext (.measureResult w _ _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 w :: rest })
        | "getHeight", "()I", .ext (.measureResult _ h _) :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .i32 h :: rest })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/Measurable" =>
        match method, desc, st.stack with
        | "measure-BRTryo0", "(J)Landroidx/compose/ui/layout/Placeable;",
            .i64 c :: .ext (.measurable tgt w h) :: rest =>
          let hp' := { st.heap with lastMeasureConstraints := st.heap.lastMeasureConstraints ++ [(tgt, c)] }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.placeable tgt w h c) :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/layout/IntrinsicMeasurable" =>
        match method, desc, st.stack with
        | "minIntrinsicWidth", "(I)I", .i32 h :: .ext (.intrinsicMeasurable tgt minW _ _ _) :: rest =>
          let hp' := { st.heap with intrinsicQueries := st.heap.intrinsicQueries ++ [("minW", tgt, h)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 minW :: rest, heap := hp' })
        | "maxIntrinsicWidth", "(I)I", .i32 h :: .ext (.intrinsicMeasurable tgt _ maxW _ _) :: rest =>
          let hp' := { st.heap with intrinsicQueries := st.heap.intrinsicQueries ++ [("maxW", tgt, h)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 maxW :: rest, heap := hp' })
        | "minIntrinsicHeight", "(I)I", .i32 w :: .ext (.intrinsicMeasurable tgt _ _ minH _) :: rest =>
          let hp' := { st.heap with intrinsicQueries := st.heap.intrinsicQueries ++ [("minH", tgt, w)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 minH :: rest, heap := hp' })
        | "maxIntrinsicHeight", "(I)I", .i32 w :: .ext (.intrinsicMeasurable tgt _ _ _ maxH) :: rest =>
          let hp' := { st.heap with intrinsicQueries := st.heap.intrinsicQueries ++ [("maxH", tgt, w)] }
          .inl (some { st with pc := st.pc + 1, stack := .i32 maxH :: rest, heap := hp' })
        | _, _, _ => .inr none
      | "androidx/compose/ui/Alignment" =>
        match method, desc, st.stack with
        | "align-KFBX0sM", "(JJLandroidx/compose/ui/unit/LayoutDirection;)J",
            _ld :: .i64 space :: .i64 sz :: _recv :: rest =>
          -- Record (space - sz) deterministically as alignment offset
          let sw := (space >>> 32).toUInt32
          let sh := space.toUInt32
          let pw := (sz >>> 32).toUInt32
          let ph := sz.toUInt32
          let off := aclPackIntSize (sw - pw) (sh - ph)
          .inl (some { st with pc := st.pc + 1, stack := .i64 off :: rest })
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentState" =>
        match method, desc, st.stack with
        | "getContentKey", "()Lkotlin/jvm/functions/Function1;", _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .idContentKeyFn :: rest })
        | "getTargetState", "()Lcom/alexvanyo/composelife/ui/util/TargetState;", _recv :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := st.heap.targetStateVal :: rest })
        | _, _, _ => .inr none
      | "kotlin/jvm/functions/Function1" =>
        match method, desc, st.stack with
        | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;", x :: .ext .idContentKeyFn :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := x :: rest })
        | _, _, _ => .inr none
      | _ => .inr none

private def aclHooks0 : Jvm.JvmHooks AclExt AclHeap := aclMkHooks

/-- Level 1 hooks: dispatch `ConstraintsType.<init>`, `DefaultIntrinsicMeasurable.<init>`,
`FixedSizeIntrinsicsPlaceable.<init>`, `IntrinsicsMeasureScope.<init>`, `PlaceableExtensionsKt.getSize`,
`TargetStateLayoutId.getValue`, `ConstraintsCache.getCache`, `TargetState$Single`/`TargetState$InProgress`
getters, `TargetStateKt.isInProgress`, and `$compareBy$1.<init>`. -/
private def aclHooks1 : Jvm.JvmHooks AclExt AclHeap :=
  aclMkHooks
    (runInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsType" =>
        match method, desc, st.stack with
        | "<init>", "(Z)V", v :: recv :: rest =>
          aclCallVoid aclHooks0 15 AnimatedContentKt_AnimatedContent_ConstraintsType_init_prog
            [(0, recv), (1, v)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1" =>
        match method, desc, st.stack with
        | "<init>", "(Ljava/util/Comparator;)V", cmp :: recv :: rest =>
          aclCallVoid aclHooks0 15
            AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_init_prog
            [(0, recv), (1, cmp)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable" =>
        match method, desc, st.stack with
        | "<init>",
            "(Landroidx/compose/ui/layout/IntrinsicMeasurable;Lcom/alexvanyo/composelife/ui/util/IntrinsicMinMax;Lcom/alexvanyo/composelife/ui/util/IntrinsicWidthHeight;)V",
            wh :: mm :: im :: recv :: rest =>
          aclCallVoid aclHooks0 30 DefaultIntrinsicMeasurable_init_prog
            [(0, recv), (1, im), (2, mm), (3, wh)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/FixedSizeIntrinsicsPlaceable" =>
        match method, desc, st.stack with
        | "<init>", "(II)V", h :: w :: recv :: rest =>
          aclCallVoid aclHooks0 40 FixedSizeIntrinsicsPlaceable_init_prog
            [(0, recv), (1, w), (2, h)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/IntrinsicsMeasureScope" =>
        match method, desc, st.stack with
        | "<init>", "(Landroidx/compose/ui/unit/Density;Landroidx/compose/ui/unit/LayoutDirection;)V",
            ld :: dens :: recv :: rest =>
          aclCallVoid aclHooks0 30 IntrinsicsMeasureScope_init_prog
            [(0, recv), (1, dens), (2, ld)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetStateKt" =>
        match method, desc, st.stack with
        | "isInProgress", "(Lcom/alexvanyo/composelife/ui/util/TargetState;)Z", ts :: rest =>
          aclCallVal aclHooks0 25 TargetStateKt_isInProgress_prog [(0, ts)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/PlaceableExtensionsKt" =>
        match method, desc, st.stack with
        | "getSize", "(Landroidx/compose/ui/layout/Placeable;)J", p :: rest =>
          aclCallVal aclHooks0 40 PlaceableExtensionsKt_getSize_prog [(0, p)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt" =>
        match method, desc, st.stack with
        | "getTargetKeyState", "(Lcom/alexvanyo/composelife/ui/util/AnimatedContentState;)Lcom/alexvanyo/composelife/ui/util/TargetState;",
            _acs :: rest =>
          some (.inl (some { st with pc := st.pc + 1, stack := st.heap.targetStateVal :: rest }))
        | _, _, _ => none
      | _ => none)
    (runInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$TargetStateLayoutId" =>
        match method, desc, st.stack with
        | "getValue", "()Ljava/lang/Object;", recv :: rest =>
          aclCallVal aclHooks0 15 AnimatedContentKt_AnimatedContent_TargetStateLayoutId_getValue_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsCache" =>
        match method, desc, st.stack with
        | "getCache", "()Landroidx/compose/runtime/snapshots/SnapshotStateMap;", recv :: rest =>
          aclCallVal aclHooks0 15 AnimatedContentKt_AnimatedContent_ConstraintsCache_getCache_prog
            [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/TargetState$Single" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          aclCallVal aclHooks0 15 TargetState_Single_getCurrent_prog [(0, recv)] st rest
        | _, _, _ => none
      | "com/alexvanyo/composelife/ui/util/TargetState$InProgress" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", recv :: rest =>
          aclCallVal aclHooks0 15 TargetState_InProgress_getCurrent_prog [(0, recv)] st rest
        | "getProvisional", "()Ljava/lang/Object;", recv :: rest =>
          aclCallVal aclHooks0 15 TargetState_InProgress_getProvisional_prog [(0, recv)] st rest
        | "getProgress", "()F", recv :: rest =>
          aclCallVal aclHooks0 15 TargetState_InProgress_getProgress_prog [(0, recv)] st rest
        | _, _, _ => none
      | _ => none)
    (runInvokeInterface := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/TargetState" =>
        match method, desc, st.stack with
        | "getCurrent", "()Ljava/lang/Object;", .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/util/TargetState$Single" _) =>
            aclCallVal aclHooks0 15 TargetState_Single_getCurrent_prog [(0, .heapRef addr)] st rest
          | some (.instance "com/alexvanyo/composelife/ui/util/TargetState$InProgress" _) =>
            aclCallVal aclHooks0 15 TargetState_InProgress_getCurrent_prog [(0, .heapRef addr)] st rest
          | _ => none
        | _, _, _ => none
      | _ => none)

/-- Level 2 hooks: add `Comparator.compare` dispatching to lifted
`defaultTargetRenderingComparator$$inlined$compareBy$1.compare` (running on `aclHooks1`),
and `ConstraintsType.copy` (running on `aclHooks1`). -/
private def aclHooks2 : Jvm.JvmHooks AclExt AclHeap :=
  { aclHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsType" =>
        match method, desc, st.stack with
        | "copy", "(Z)Lcom/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$ConstraintsType;",
            v :: recv :: rest =>
          match aclCallVal aclHooks1 25 AnimatedContentKt_AnimatedContent_ConstraintsType_copy_prog
              [(0, recv), (1, v)] st rest with
          | some r => r
          | none => .inr none
        | _, _, _ => aclHooks1.stepInvokeVirtual st cls method desc
      | _ => aclHooks1.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "androidx/compose/ui/layout/Measurable" =>
        match method, desc, st.stack with
        | "measure-BRTryo0", "(J)Landroidx/compose/ui/layout/Placeable;",
            .i64 c :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/util/DefaultIntrinsicMeasurable" _) =>
            match aclCallVal aclHooks1 80 DefaultIntrinsicMeasurable_measure_prog
                [(0, .heapRef addr), (1, .i64 c)] st rest with
            | some r => r
            | none => .inr none
          | _ => aclHooks1.stepInvokeInterface st cls method desc
        | _, _, _ => aclHooks1.stepInvokeInterface st cls method desc
      | "java/util/Comparator" =>
        match method, desc, st.stack with
        | "compare", "(Ljava/lang/Object;Ljava/lang/Object;)I", b :: a :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/ui/util/AnimatedContentKt$defaultTargetRenderingComparator$$inlined$compareBy$1" _) =>
            match aclCallVal aclHooks1 80
                AnimatedContentKt_defaultTargetRenderingComparator__inlined_compareBy_1_compare_prog
                [(0, .heapRef addr), (1, a), (2, b)] st rest with
            | some r => r
            | none => .inr none
          | _ => aclHooks1.stepInvokeInterface st cls method desc
        | _, _, _ => aclHooks1.stepInvokeInterface st cls method desc
      | _ => aclHooks1.stepInvokeInterface st cls method desc }

/-- Level 3 hooks: add `CollectionsKt.sortedWith` invoking lifted
`measure$lambda$2$$inlined$compareBy$1.compare` (on `aclHooks2`), and
`AnimatedContent$3$1.measure` (invoked by `measure_1` and the 4 intrinsic methods). -/
private def aclHooks3 : Jvm.JvmHooks AclExt AclHeap :=
  { aclHooks2 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1" =>
        match method, desc, st.stack with
        | "measure", "(Landroidx/compose/ui/layout/MeasureScope;Ljava/util/List;JZ)Landroidx/compose/ui/layout/MeasureResult;",
            isIntr :: c :: ms :: mscope :: recv :: rest =>
          let subSt := aclInitState [(0, recv), (1, mscope), (2, ms), (3, c), (5, isIntr)] st.heap st.jvmHeap
          match Jvm.runJvmResWithHandlersFast aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
              (fun _ _ => none) 1200 AnimatedContentKt_AnimatedContent_3_1_measure_prog 0
              AnimatedContentKt_AnimatedContent_3_1_measure_prog subSt with
          | some (.returned ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 jvmHeap := endSt.jvmHeap, heap := endSt.heap })
          | _ => .inr none
        | _, _, _ => aclHooks2.stepInvokeSpecial st cls method desc
      | _ => aclHooks2.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "kotlin/collections/CollectionsKt" =>
        match method, desc, st.stack with
        | "sortedWith", "(Ljava/lang/Iterable;Ljava/util/Comparator;)Ljava/util/List;",
            cmpRef :: .ext (.entrySetRef mid) :: rest =>
          let (eVals, hp1) := aclMkEntryVals st.heap (aclMapEntries st.heap mid)
          let cmpFn (x y : AclVal) : Option Int32 :=
            match Jvm.runJvmResFast aclHooks2 100
                AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog 0
                AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog
                (aclInitState [(0, cmpRef), (1, x), (2, y)] hp1 st.jvmHeap) with
            | some (.i32 r, _) => some r.toInt32
            | _ => none
          match aclSortWith cmpFn eVals with
          | some sorted =>
            let (lid, hp2) := aclAllocList hp1
            let hp3 := { hp2 with lists := hp2.lists.map (fun p => if p.1 == lid then (lid, sorted) else p) }
            .inl (some { st with pc := st.pc + 1, stack := .ext (.listRef lid) :: rest, heap := hp3 })
          | none => .inr none
        | _, _, _ => aclHooks2.stepInvokeStatic st cls method desc
      | _ => aclHooks2.stepInvokeStatic st cls method desc }

/-! ### 1. `AnimatedContentKt$AnimatedContent$ConstraintsType` (8 methods) -/

theorem constraintsType_full_contract_equiv (b b2 : Bool) :
    let vb : UInt32 := if b then 1 else 0
    let vb2 : UInt32 := if b2 then 1 else 0
    let jh0 : Jvm.JvmHeap AclExt :=
      { objects := #[.instance aclClsConstraintsType [("isLookahead", .i32 0)]] }
    ∃ st1,
      Jvm.runJvmRes aclHooks1 15 AnimatedContentKt_AnimatedContent_ConstraintsType_init_prog
        (aclInitState [(0, .heapRef 0), (1, .i32 vb)] {} jh0) =
        some (.unit, st1) ∧
      Jvm.runJvm aclHooks1 10 AnimatedContentKt_AnimatedContent_ConstraintsType_isLookahead_prog
        (aclInitState [(0, .heapRef 0)] {} st1.jvmHeap) = some (.i32 vb) ∧
      Jvm.runJvm aclHooks1 10 AnimatedContentKt_AnimatedContent_ConstraintsType_component1_prog
        (aclInitState [(0, .heapRef 0)] {} st1.jvmHeap) = some (.i32 vb) ∧
      Jvm.runJvm aclHooks1 10 AnimatedContentKt_AnimatedContent_ConstraintsType_toString_prog
        (aclInitState [(0, .heapRef 0)] {} st1.jvmHeap) =
        some (.str (if b then "ConstraintsType(isLookahead=true)" else "ConstraintsType(isLookahead=false)")) ∧
      Jvm.runJvm aclHooks1 10 AnimatedContentKt_AnimatedContent_ConstraintsType_hashCode_prog
        (aclInitState [(0, .heapRef 0)] {} st1.jvmHeap) =
        some (.i32 (if b then 1231 else 1237)) ∧
      (Jvm.runJvmRes aclHooks1 25 AnimatedContentKt_AnimatedContent_ConstraintsType_copy_prog
        (aclInitState [(0, .heapRef 0), (1, .i32 vb2)] {} st1.jvmHeap)).map
        (fun p => (p.1, p.2.jvmHeap.readField? (.heapRef 1) "isLookahead")) =
        some (.heapRef 1, some (.i32 vb2)) ∧
      (Jvm.runJvmRes aclHooks2 35 AnimatedContentKt_AnimatedContent_ConstraintsType_copy_default_prog
        (aclInitState [(0, .heapRef 0), (1, .i32 vb2), (2, .i32 1), (3, .null)] {} st1.jvmHeap)).map
        (fun p => (p.1, p.2.jvmHeap.readField? (.heapRef 1) "isLookahead")) =
        some (.heapRef 1, some (.i32 vb)) ∧
      (Jvm.runJvmRes aclHooks2 35 AnimatedContentKt_AnimatedContent_ConstraintsType_copy_default_prog
        (aclInitState [(0, .heapRef 0), (1, .i32 vb2), (2, .i32 0), (3, .null)] {} st1.jvmHeap)).map
        (fun p => (p.1, p.2.jvmHeap.readField? (.heapRef 1) "isLookahead")) =
        some (.heapRef 1, some (.i32 vb2)) := by
  cases b <;> cases b2 <;> jvm_prove

theorem constraintsType_equals_equiv (b1 b2 : Bool) :
    let v1 : UInt32 := if b1 then 1 else 0
    let v2 : UInt32 := if b2 then 1 else 0
    let jh : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsConstraintsType [("isLookahead", .i32 v1)],
          .instance aclClsConstraintsType [("isLookahead", .i32 v2)]
        ] }
    Jvm.runJvm aclHooks1 30 AnimatedContentKt_AnimatedContent_ConstraintsType_equals_prog
      (aclInitState [(0, .heapRef 0), (1, .heapRef 0)] {} jh) = some (.i32 1) ∧
    Jvm.runJvm aclHooks1 30 AnimatedContentKt_AnimatedContent_ConstraintsType_equals_prog
      (aclInitState [(0, .heapRef 0), (1, .heapRef 1)] {} jh) =
      some (.i32 (if b1 == b2 then 1 else 0)) ∧
    Jvm.runJvm aclHooks1 30 AnimatedContentKt_AnimatedContent_ConstraintsType_equals_prog
      (aclInitState [(0, .heapRef 0), (1, .null)] {} jh) = some (.i32 0) := by
  cases b1 <;> cases b2 <;> jvm_prove

/-! ### 2. `AnimatedContentKt$AnimatedContent$3$3$1$updatedContentScope$1$1` (3 methods) -/

theorem updatedContentScope_init_transition_and_animateEnterExit_equiv
    (tid eid xid : Nat) (modTag lbl : String) :
    let jh0 : Jvm.JvmHeap AclExt :=
      { objects := #[.instance aclClsUpdatedScope [("$enterExitTransition", .null)]] }
    ∃ st1,
      Jvm.runJvmRes aclHooks0 15 AnimatedContentKt_AnimatedContent_3_3_1_updatedContentScope_1_1_init_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.transition tid))] {} jh0) =
        some (.unit, st1) ∧
      Jvm.runJvm aclHooks0 10 AnimatedContentKt_AnimatedContent_3_3_1_updatedContentScope_1_1_getTransition_prog
        (aclInitState [(0, .heapRef 0)] {} st1.jvmHeap) =
        some (.ext (.transition tid)) ∧
      Jvm.runJvm aclHooks0 15 AnimatedContentKt_AnimatedContent_3_3_1_updatedContentScope_1_1_animateEnterExit_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.modifier modTag)),
                       (2, .ext (.enterTr eid)), (3, .ext (.exitTr xid)), (4, .str lbl)] {} st1.jvmHeap) =
        some (.ext (.modifier (modTag ++ "+enterExit:" ++ lbl))) := by
  jvm_prove

/-! ### 3. `AnimatedContentKt$AnimatedContent$3$1$measure$lambda$2$$inlined$compareBy$1` & `measure_lambda_2` -/

/-- `measure$lambda$2$$inlined$compareBy$1` delegates `Map.Entry` comparison by key to
`defaultTargetRenderingComparator` so that during an in-progress predictive-back transition
`InProgress(cur, prov, p)`, `prov < cur < other` strictly! -/
theorem measure_compareBy_respects_defaultTargetRenderingComparator_inProgress :
    let jh0 : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsInProgress
            [("current", .str "A"), ("provisional", .str "B"),
             ("progress", .f32 (Float32.ofBits 0x3f000000))],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 0)],
          .instance aclClsCompareBy [("$comparator", .null)]
        ] }
    ∃ st1,
      Jvm.runJvmRes aclHooks2 15
        AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_init_prog
        (aclInitState [(0, .heapRef 2), (1, .heapRef 1)] {} jh0) =
        some (.unit, st1) ∧
      -- provisional ("B") < current ("A")
      Jvm.runJvm aclHooks2 100
        AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog
        (aclInitState [(0, .heapRef 2), (1, .ext (.mapEntry "B" "" 0)),
                       (2, .ext (.mapEntry "A" "" 1))] {} st1.jvmHeap) =
        some (.i32 (-1 : Int32).toUInt32) ∧
      -- current ("A") < exiting ("C")
      Jvm.runJvm aclHooks2 100
        AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog
        (aclInitState [(0, .heapRef 2), (1, .ext (.mapEntry "A" "" 1)),
                       (2, .ext (.mapEntry "C" "" 2))] {} st1.jvmHeap) =
        some (.i32 (-1 : Int32).toUInt32) ∧
      -- provisional ("B") < exiting ("C")
      Jvm.runJvm aclHooks2 100
        AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog
        (aclInitState [(0, .heapRef 2), (1, .ext (.mapEntry "B" "" 0)),
                       (2, .ext (.mapEntry "C" "" 2))] {} st1.jvmHeap) =
        some (.i32 (-1 : Int32).toUInt32) ∧
      -- current ("A") > provisional ("B")
      Jvm.runJvm aclHooks2 100
        AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2__inlined_compareBy_1_compare_prog
        (aclInitState [(0, .heapRef 2), (1, .ext (.mapEntry "A" "" 1)),
                       (2, .ext (.mapEntry "B" "" 0))] {} st1.jvmHeap) =
        some (.i32 1) := by
  jvm_prove

/-- Placement lambda `measure$lambda$2` sorts `placeablesMap.entries` using the lifted
`compareBy` + `defaultTargetRenderingComparator` and places targets in ascending render order:
`provisional ("B")` first, `current ("A")` second, and exiting `("C")` last! -/
theorem measure_lambda_2_places_in_default_rendering_order :
    let hp : AclHeap :=
      { maps := [(1, [
          { key := .str "C", val := .ext (.placeable "C" 60 60 0) },
          { key := .str "A", val := .ext (.placeable "A" 100 80 0) },
          { key := .str "B", val := .ext (.placeable "B" 80 40 0) }
        ])] }
    let jh : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsInProgress
            [("current", .str "A"), ("provisional", .str "B"),
             ("progress", .f32 (Float32.ofBits 0x3f000000))],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 0)]
        ] }
    ∃ endSt,
      Jvm.runJvmRes aclHooks3 250 AnimatedContentKt_AnimatedContent_3_1_measure_lambda_2_prog
        (aclInitState
          [(0, .ext (.mapRef 1)), (1, .heapRef 1), (2, .ext (.alignment 0)),
           (3, .i64 (aclPackIntSize 100 80)), (5, .ext (.measureScope 0)),
           (6, .ext (.placementScope 0))] hp jh) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.placedTargets =
        [("B", aclPackIntSize 20 40),
         ("A", aclPackIntSize 0 0),
         ("C", aclPackIntSize 40 20)] := by
  jvm_prove

/-! ### 4. `AnimatedContentKt$AnimatedContent$3$1` (`MeasurePolicy`: `init`, `measure`, `measure_1`, 4 intrinsics) -/

/-- Single-state measurement (`TargetState.Single("A")`) through `AnimatedContent$3$1.measure_1` -> `measure`:
- constructs the `MeasurePolicy` via `<init>`
- reads `TargetStateLayoutId("A")`
- enters and restores `Snapshot.withoutReadObservation` symmetrically (`1 = 1`)
- caches constraints in `ConstraintsCache` for `ConstraintsType(isLookahead)`
- returns `MeasureResult` with exact width & height of `"A"`! -/
theorem measurePolicy_single_target_caches_constraints_and_measures_exact_size (lookahead : Bool) :
    let constraints : UInt64 := aclPackIntSize 300 200
    let jh0 : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsMeasurePolicy
            [("$animatedContentState", .null), ("$targetsWithConstraints", .null),
             ("$targetRenderingComparator", .null), ("$contentAlignment", .null)],
          .instance aclClsSingle [("current", .str "A")],
          .instance aclClsConstraintsCache [("cache", .ext (.mapRef 2))],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 1)]
        ] }
    let hp0 : AclHeap :=
      { isLookingAheadVal := lookahead,
        targetStateVal := .heapRef 1,
        maps := [
          (1, [{ key := .str "A", val := .heapRef 2 }]),
          (2, [])
        ],
        lists := [(1, [.ext (.measurable "A" 120 90)])] }
    ∃ stInit,
      Jvm.runJvmRes aclHooks1 25 AnimatedContentKt_AnimatedContent_3_1_init_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.animatedContentState 0)), (2, .ext (.mapRef 1)),
           (3, .heapRef 3), (4, .ext (.alignment 0))] hp0 jh0) =
        some (.unit, stInit) ∧
      (Jvm.runJvmRes aclHooks3 40 AnimatedContentKt_AnimatedContent_3_1_measure_1_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 constraints)] stInit.heap stInit.jvmHeap)).map
        (fun p => (p.1, p.2.heap.snapshotEnterCount, p.2.heap.snapshotRestoreCount,
                   p.2.heap.lastMeasureConstraints)) =
        some (.ext (.measureResult 120 90
                "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1.measure$lambda$2:(Ljava/util/Map;Ljava/util/Comparator;Landroidx/compose/ui/Alignment;JLandroidx/compose/ui/layout/MeasureScope;Landroidx/compose/ui/layout/Placeable$PlacementScope;)Lkotlin/Unit;"),
              1, 1, [("A", constraints)]) := by
  cases lookahead <;> jvm_prove

/-- Predictive-back in-progress measurement (`TargetState.InProgress("A", "B", p)`) with an
exiting third target `"C"` that already has cached constraints:
- Updates constraints for `"A"` (`current`) and `"B"` (`provisional`) to the incoming `newConstraints`
- Preserves the cached `oldConstraints` for exiting target `"C"` WITHOUT overwriting it!
- Genuinely interpolates container size via `IntSizeLerpKt.lerp` from `(100, 60)` to `(120, 90)`:
  - `p = 0.0f` → `(100, 60)`
  - `p = 0.25f` → `(105, 68)` (`60 + round(30 * 0.25) = 60 + 8 = 68`)
  - `p = 0.5f` → `(110, 75)`
  - `p = 1.0f` → `(120, 90)`
- Balances `Snapshot.withoutReadObservation` (`3 = 3`)! -/
theorem measurePolicy_inProgress_updates_active_targets_preserves_exiting_cache_and_lerps :
    let newC : UInt64 := aclPackIntSize 400 300
    let oldC : UInt64 := aclPackIntSize 200 150
    let mkJh (pBits : UInt32) : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsMeasurePolicy
            [("$animatedContentState", .ext (.animatedContentState 0)),
             ("$targetsWithConstraints", .ext (.mapRef 1)),
             ("$targetRenderingComparator", .heapRef 5),
             ("$contentAlignment", .ext (.alignment 0))],
          .instance aclClsInProgress
            [("current", .str "A"), ("provisional", .str "B"),
             ("progress", .f32 (Float32.ofBits pBits))],
          .instance aclClsConstraintsCache [("cache", .ext (.mapRef 2))],
          .instance aclClsConstraintsCache [("cache", .ext (.mapRef 3))],
          .instance aclClsConstraintsCache [("cache", .ext (.mapRef 4))],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 1)],
          .instance aclClsConstraintsType [("isLookahead", .i32 0)]
        ] }
    let hp : AclHeap :=
      { isLookingAheadVal := false,
        targetStateVal := .heapRef 1,
        maps := [
          (1, [{ key := .str "A", val := .heapRef 2 },
               { key := .str "B", val := .heapRef 3 },
               { key := .str "C", val := .heapRef 4 }]),
          (2, [{ key := .heapRef 6, val := .ext (.boxedConstraints oldC) }]),
          (3, []),
          (4, [{ key := .heapRef 6, val := .ext (.boxedConstraints oldC) }])
        ],
        lists := [(1, [
          .ext (.measurable "A" 100 60),
          .ext (.measurable "B" 120 90),
          .ext (.measurable "C" 80 50)
        ])] }
    let lambdaDesc :=
      "REF_invokeStatic com/alexvanyo/composelife/ui/util/AnimatedContentKt$AnimatedContent$3$1.measure$lambda$2:(Ljava/util/Map;Ljava/util/Comparator;Landroidx/compose/ui/Alignment;JLandroidx/compose/ui/layout/MeasureScope;Landroidx/compose/ui/layout/Placeable$PlacementScope;)Lkotlin/Unit;"
    (∃ endSt,
      Jvm.runJvmResWithHandlers aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
        (fun _ _ => none) 1200
        AnimatedContentKt_AnimatedContent_3_1_measure_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 newC), (5, .i32 0)] hp (mkJh 0x00000000)) =
        some (.returned (.ext (.measureResult 100 60 lambdaDesc)), endSt) ∧
      endSt.heap.snapshotEnterCount = 3 ∧
      endSt.heap.snapshotRestoreCount = 3 ∧
      endSt.heap.lastMeasureConstraints = [("A", newC), ("B", newC), ("C", oldC)]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
        (fun _ _ => none) 1200
        AnimatedContentKt_AnimatedContent_3_1_measure_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 newC), (5, .i32 0)] hp (mkJh 0x3e800000)) =
        some (.returned (.ext (.measureResult 105 68 lambdaDesc)), endSt) ∧
      endSt.heap.snapshotEnterCount = 3 ∧
      endSt.heap.snapshotRestoreCount = 3 ∧
      endSt.heap.lastMeasureConstraints = [("A", newC), ("B", newC), ("C", oldC)]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
        (fun _ _ => none) 1200
        AnimatedContentKt_AnimatedContent_3_1_measure_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 newC), (5, .i32 0)] hp (mkJh 0x3f000000)) =
        some (.returned (.ext (.measureResult 110 75 lambdaDesc)), endSt) ∧
      endSt.heap.snapshotEnterCount = 3 ∧
      endSt.heap.snapshotRestoreCount = 3 ∧
      endSt.heap.lastMeasureConstraints = [("A", newC), ("B", newC), ("C", oldC)]) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
        (fun _ _ => none) 1200
        AnimatedContentKt_AnimatedContent_3_1_measure_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 newC), (5, .i32 0)] hp (mkJh 0x3f800000)) =
        some (.returned (.ext (.measureResult 120 90 lambdaDesc)), endSt) ∧
      endSt.heap.snapshotEnterCount = 3 ∧
      endSt.heap.snapshotRestoreCount = 3 ∧
      endSt.heap.lastMeasureConstraints = [("A", newC), ("B", newC), ("C", oldC)]) := by
  jvm_prove

/-- Exception safety of `Snapshot.withoutReadObservation` in `AnimatedContent$3$1.measure`:
when `MapsKt.getValue` throws `NoSuchElementException` inside the try block (PC 147..197),
the lifted `finally` handler (`AnimatedContentKt_AnimatedContent_3_1_measure_handlers`)
jumps to PC 204, calls `restoreNonObservable` (`snapshotEnterCount = 1 = snapshotRestoreCount`),
and rethrows the exact exception! -/
theorem measurePolicy_withoutReadObservation_restores_snapshot_on_exception :
    let missingKeyThrow : Jvm.JvmThrowHook AclExt AclHeap := fun st instr =>
      match instr with
      | .invokestatic "kotlin/collections/MapsKt" "getValue"
          "(Ljava/util/Map;Ljava/lang/Object;)Ljava/lang/Object;" =>
        match st.stack with
        | k :: .ext (.mapRef mid) :: _ =>
          match aclMapLookup st.jvmHeap st.heap mid k with
          | none =>
            let (exAddr, jh') := st.jvmHeap.allocFast (.instance "java/util/NoSuchElementException" [])
            some (.heapRef exAddr, jh', st.heap)
          | some _ => none
        | _ => none
      | _ => none
    let jh : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsMeasurePolicy
            [("$animatedContentState", .ext (.animatedContentState 0)),
             ("$targetsWithConstraints", .ext (.mapRef 1)),
             ("$targetRenderingComparator", .heapRef 2),
             ("$contentAlignment", .ext (.alignment 0))],
          .instance aclClsSingle [("current", .str "A")],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 1)]
        ] }
    let hp : AclHeap :=
      { targetStateVal := .heapRef 1,
        maps := [(1, [])],
        lists := [(1, [.ext (.measurable "A" 100 60)])] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers aclHooks2 AnimatedContentKt_AnimatedContent_3_1_measure_handlers
        missingKeyThrow 600 AnimatedContentKt_AnimatedContent_3_1_measure_prog
        (aclInitState
          [(0, .heapRef 0), (1, .ext (.measureScope 0)), (2, .ext (.listRef 1)),
           (3, .i64 (aclPackIntSize 300 200)), (5, .i32 0)] hp jh) =
        some (.thrown (.heapRef 5), endSt) ∧
      endSt.heap.snapshotEnterCount = 1 ∧
      endSt.heap.snapshotRestoreCount = 1 := by
  jvm_prove

/-- All 4 intrinsic query methods (`maxIntrinsicHeight`, `maxIntrinsicWidth`, `minIntrinsicHeight`,
`minIntrinsicWidth`) on `AnimatedContent$3$1` wrap measurables in `DefaultIntrinsicMeasurable`
(executing lifted `DefaultIntrinsicMeasurable.<init>`), build `Constraints` via `$default` bitmask
(`mask = 13` for height queries → `(0, width, 0, 0x7FFFFFFF)`, `mask = 7` for width queries →
`(0, 0x7FFFFFFF, 0, height)`), construct `IntrinsicsMeasureScope` (executing lifted `<init>`),
invoke `measure(..., isIntrinsic = true)` which genuinely executes lifted `DefaultIntrinsicMeasurable.measure`
→ `FixedSizeIntrinsicsPlaceable.<init>` → `PlaceableExtensionsKt.getSize`, bypass
`Snapshot.withoutReadObservation` (`0 = 0`), and return each distinct queried dimension! -/
theorem measurePolicy_all_four_intrinsics_bypass_snapshot_and_return_dimensions :
    let jh : Jvm.JvmHeap AclExt :=
      { objects := #[
          .instance aclClsMeasurePolicy
            [("$animatedContentState", .ext (.animatedContentState 0)),
             ("$targetsWithConstraints", .ext (.mapRef 1)),
             ("$targetRenderingComparator", .heapRef 2),
             ("$contentAlignment", .ext (.alignment 0))],
          .instance aclClsSingle [("current", .str "A")],
          .instance aclClsDefaultCmp [("$targetState$inlined", .heapRef 1)]
        ] }
    let hp : AclHeap :=
      { targetStateVal := .heapRef 1,
        lists := [(1, [.ext (.intrinsicMeasurable "A" 110 140 65 85)])] }
    (∃ stMaxH,
      Jvm.runJvmRes aclHooks3 200 AnimatedContentKt_AnimatedContent_3_1_maxIntrinsicHeight_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 0)), (2, .ext (.listRef 1)), (3, .i32 500)] hp jh) =
        some (.i32 85, stMaxH) ∧
      stMaxH.heap.createdConstraints = [(0, 500, 0, 0x7FFFFFFF)] ∧
      stMaxH.heap.intrinsicQueries = [("maxH", "A", 500)] ∧
      stMaxH.heap.snapshotEnterCount = 0 ∧ stMaxH.heap.snapshotRestoreCount = 0) ∧
    (∃ stMaxW,
      Jvm.runJvmRes aclHooks3 200 AnimatedContentKt_AnimatedContent_3_1_maxIntrinsicWidth_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 0)), (2, .ext (.listRef 1)), (3, .i32 500)] hp jh) =
        some (.i32 140, stMaxW) ∧
      stMaxW.heap.createdConstraints = [(0, 0x7FFFFFFF, 0, 500)] ∧
      stMaxW.heap.intrinsicQueries = [("maxW", "A", 500)] ∧
      stMaxW.heap.snapshotEnterCount = 0 ∧ stMaxW.heap.snapshotRestoreCount = 0) ∧
    (∃ stMinH,
      Jvm.runJvmRes aclHooks3 200 AnimatedContentKt_AnimatedContent_3_1_minIntrinsicHeight_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 0)), (2, .ext (.listRef 1)), (3, .i32 500)] hp jh) =
        some (.i32 65, stMinH) ∧
      stMinH.heap.createdConstraints = [(0, 500, 0, 0x7FFFFFFF)] ∧
      stMinH.heap.intrinsicQueries = [("minH", "A", 500)] ∧
      stMinH.heap.snapshotEnterCount = 0 ∧ stMinH.heap.snapshotRestoreCount = 0) ∧
    (∃ stMinW,
      Jvm.runJvmRes aclHooks3 200 AnimatedContentKt_AnimatedContent_3_1_minIntrinsicWidth_prog
        (aclInitState [(0, .heapRef 0), (1, .ext (.intrinsicScope 0)), (2, .ext (.listRef 1)), (3, .i32 500)] hp jh) =
        some (.i32 110, stMinW) ∧
      stMinW.heap.createdConstraints = [(0, 0x7FFFFFFF, 0, 500)] ∧
      stMinW.heap.intrinsicQueries = [("minW", "A", 500)] ∧
      stMinW.heap.snapshotEnterCount = 0 ∧ stMinW.heap.snapshotRestoreCount = 0) := by
  jvm_prove

end UiCommon.KotlinJvmVerification

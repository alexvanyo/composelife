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
import Jvm.Concurrency
import KotlinJvmBytecode

namespace ExternalDeps.KotlinJvmVerification

open ExternalDeps.KotlinJvmBytecode
open Jvm
open Jvm.Concurrency

set_option maxRecDepth 4096

/-!
# SC-DRF Multithreaded Verification of Compose Runtime Snapshots

Verifies all 50 lifted JVM bytecode programs (and 2 companion exception-handler tables) across
Compose Runtime snapshot state and persistent snapshot-ID bitsets:
- `androidx/compose/runtime/SnapshotMutableIntStateImpl` (15 methods + `setIntValue` handlers)
- `androidx/compose/runtime/SnapshotMutableStateImpl` (15 methods + `setValue` handlers)
- `androidx/compose/runtime/snapshots/SnapshotIdSet` (20 methods)

Monitor-protected mutations (`SnapshotMutableIntStateImpl.setIntValue` and
`SnapshotMutableStateImpl.setValue`) are verified under `Jvm.Concurrency.runMtBursts` using
the lifted `ExternalDeps.KotlinJvmBytecode.volatileFields` and `finalFields` metadata, proving:
1. Two-thread mutual exclusion (`.blocked` when contended) and data-race-free sequentialized
   updates with monitor release (`monitors = []`).
2. No-op equality short-circuit skipping monitor acquisition and write notifications.
3. Exception-table `monitorexit` unwind releasing the global snapshot lock when
   `overwritableRecord` throws, enabling a waiting thread to acquire the lock and succeed.
-/

/-! ## Shared Extension Domain, Heap, and Hooks -/

/-- Extension values for Compose Runtime snapshot and `SnapshotIdSet` JVM verification. -/
inductive ScSnapExt where
  | globalSnapshot (id : UInt64)
  | nestedSnapshot (id : UInt64)
  | snapshotCompanion
  | structuralPolicy
  | neverEqualPolicy
  | customMergePolicy (mergedStr : String)
  | setterLambda (bsmArg : String) (receiverAddr : Nat)
  | seqOf (iterAddr : Nat)
  | iterOf (iterAddr : Nat)
  | longList (xs : List UInt64)
  | strList (xs : List String)
  | recordIdFn1
  | unionIdFn2
  | exObj (cls msg : String)
  deriving DecidableEq, Repr, Inhabited

/-- Auxiliary runtime state for Compose Runtime snapshot verification. -/
structure ScSnapHeap where
  lockAddr : Nat := 0
  emptySetAddr : Nat := 0
  currentSnapshotId : UInt64 := 1
  isGlobalSnapshot : Bool := true
  copyOnWrite : Bool := true
  latestRecordAddr? : Option Nat := none
  writeNotifications : Nat := 0
  throwNextOverwritable : Bool := false
  intWriteLog : List UInt32 := []
  strWriteLog : List String := []
  visitedIds : List UInt64 := []
  deriving DecidableEq, Repr, Inhabited

def scSnapAssocSet {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (v : β) : List (α × β) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: scSnapAssocSet rest k v

def scSnapGetField? (jh : JvmHeap ScSnapExt) (addr : Nat) (field : String) :
    Option (JvmVal ScSnapExt) :=
  match jh.get? addr with
  | some (.instance _ fields) => (fields.find? (fun p => p.1 == field)).map Prod.snd
  | _ => none

def scSnapUpdateFieldList (field : String) (v : JvmVal ScSnapExt) :
    Nat → List (HeapObj ScSnapExt) → List (HeapObj ScSnapExt)
  | _, [] => []
  | 0, .instance cls fields :: rest => .instance cls (scSnapAssocSet fields field v) :: rest
  | 0, obj :: rest => obj :: rest
  | n + 1, obj :: rest => obj :: scSnapUpdateFieldList field v n rest

def scSnapSetField (jh : JvmHeap ScSnapExt) (addr : Nat) (field : String) (v : JvmVal ScSnapExt) :
    JvmHeap ScSnapExt :=
  match jh with
  | ⟨⟨objs⟩, statics⟩ => ⟨⟨scSnapUpdateFieldList field v addr objs⟩, statics⟩

def scSnapToSignedI64 (u : UInt64) : Int :=
  u.toBitVec.toInt

def scSnapSignExtend32To64 (v : UInt32) : UInt64 :=
  UInt64.ofBitVec (v.toBitVec.signExtend 64)

def scSnapCompareI64 (a b : UInt64) : UInt32 :=
  if a == b then 0
  else if a.toBitVec.slt b.toBitVec then 4294967295
  else 1

def scSnapExtractBitsAux (base : UInt64) : Nat → UInt64 → List UInt64
  | 0, _ => []
  | fuel + 1, mask =>
    if mask == 0 then []
    else
      let tz := longNumberOfTrailingZeros mask
      let id := base + UInt64.ofNat tz.toNat
      id :: scSnapExtractBitsAux base fuel (mask &&& (mask - 1))

def scSnapExtractBits (base mask : UInt64) : List UInt64 :=
  scSnapExtractBitsAux base 64 mask

def scSnapBinarySearchAux (target : UInt64) : Nat → List UInt64 → UInt32
  | idx, [] => UInt32.ofInt (-(Int.ofNat idx) - 1)
  | idx, x :: rest =>
    if x == target then UInt32.ofNat idx
    else if target.toBitVec.slt x.toBitVec then UInt32.ofInt (-(Int.ofNat idx) - 1)
    else scSnapBinarySearchAux target (idx + 1) rest

def scSnapBinarySearch (arr : Array UInt64) (target : UInt64) : UInt32 :=
  scSnapBinarySearchAux target 0 arr.toList

def scSnapInsertAt (xs : List UInt64) (idx : Nat) (v : UInt64) : List UInt64 :=
  match idx, xs with
  | 0, ys => v :: ys
  | _ + 1, [] => [v]
  | n + 1, y :: ys => y :: scSnapInsertAt ys n v

def scSnapRemoveAt (xs : List UInt64) (idx : Nat) : List UInt64 :=
  match idx, xs with
  | _, [] => []
  | 0, _ :: ys => ys
  | n + 1, y :: ys => y :: scSnapRemoveAt ys n

def scSnapIdSetFields? (jh : JvmHeap ScSnapExt) (addr : Nat) :
    Option (UInt64 × UInt64 × UInt64 × JvmVal ScSnapExt) :=
  match scSnapGetField? jh addr "upperSet", scSnapGetField? jh addr "lowerSet",
      scSnapGetField? jh addr "lowerBound", scSnapGetField? jh addr "belowBound" with
  | some (.i64 us), some (.i64 ls), some (.i64 lb), some bb => some (us, ls, lb, bb)
  | _, _, _, _ => none

def scSnapAllocIdSet (jh : JvmHeap ScSnapExt) (us ls lb : UInt64) (bb : JvmVal ScSnapExt) :
    Nat × JvmHeap ScSnapExt :=
  jh.alloc (.instance "androidx/compose/runtime/snapshots/SnapshotIdSet" [
    ("upperSet", .i64 us),
    ("lowerSet", .i64 ls),
    ("lowerBound", .i64 lb),
    ("belowBound", bb),
  ])

def scSnapBelowElements (jh : JvmHeap ScSnapExt) (bb : JvmVal ScSnapExt) : List UInt64 :=
  match bb with
  | .heapRef arrAddr =>
    match jh.get? arrAddr with
    | some (.longArray xs) => xs.toList
    | _ => []
  | _ => []

def scSnapIdSetElements (jh : JvmHeap ScSnapExt) (addr : Nat) : List UInt64 :=
  match scSnapIdSetFields? jh addr with
  | some (us, ls, lb, bb) =>
    scSnapBelowElements jh bb ++
      scSnapExtractBits lb ls ++
      scSnapExtractBits (lb + 64) us
  | none => []

def scSnapAppendEvicted (jh : JvmHeap ScSnapExt) (below : JvmVal ScSnapExt)
    (lowerBound lowerSet upperBound upperSet : UInt64) : JvmVal ScSnapExt × JvmHeap ScSnapExt :=
  let extra := scSnapExtractBits lowerBound lowerSet ++ scSnapExtractBits upperBound upperSet
  if extra.isEmpty then
    (below, jh)
  else
    let combined := (scSnapBelowElements jh below ++ extra).toArray
    let (arrAddr, jh') := jh.alloc (.longArray combined)
    (.heapRef arrAddr, jh')

def scSnapIdSetGet (jh : JvmHeap ScSnapExt) (addr : Nat) (id : UInt64) : Bool :=
  match scSnapIdSetFields? jh addr with
  | none => false
  | some (us, ls, lb, bb) =>
    let off := id - lb
    if off.toBitVec.slt 0#64 then
      match bb with
      | .heapRef arrAddr =>
        match jh.get? arrAddr with
        | some (.longArray xs) => !(scSnapBinarySearch xs id).toBitVec.slt 0#32
        | _ => false
      | _ => false
    else if off.toBitVec.slt 64#64 then
      (ls &&& (1 <<< (off &&& 63))) != 0
    else if off.toBitVec.slt 128#64 then
      (us &&& (1 <<< ((off - 64) &&& 63))) != 0
    else false

def scSnapIdSetSet (jh : JvmHeap ScSnapExt) (addr : Nat) (id : UInt64) :
    Nat × JvmHeap ScSnapExt :=
  match scSnapIdSetFields? jh addr with
  | none => (addr, jh)
  | some (us, ls, lb, bb) =>
    let off := id - lb
    if off.toBitVec.slt 0#64 then
      match bb with
      | .null =>
        let (arrAddr, jh1) := jh.alloc (.longArray #[id])
        scSnapAllocIdSet jh1 us ls lb (.heapRef arrAddr)
      | .heapRef arrAddr =>
        match jh.get? arrAddr with
        | some (.longArray xs) =>
          let idx := scSnapBinarySearch xs id
          if !idx.toBitVec.slt 0#32 then (addr, jh)
          else
            let ins := (0 - (idx + 1)).toNat
            let (arrAddr', jh1) := jh.alloc (.longArray (scSnapInsertAt xs.toList ins id).toArray)
            scSnapAllocIdSet jh1 us ls lb (.heapRef arrAddr')
        | _ => (addr, jh)
      | _ => (addr, jh)
    else if off.toBitVec.slt 64#64 then
      let bit : UInt64 := 1 <<< (off &&& 63)
      if (ls &&& bit) != 0 then (addr, jh)
      else scSnapAllocIdSet jh us (ls ||| bit) lb bb
    else if off.toBitVec.slt 128#64 then
      let bit : UInt64 := 1 <<< ((off - 64) &&& 63)
      if (us &&& bit) != 0 then (addr, jh)
      else scSnapAllocIdSet jh (us ||| bit) ls lb bb
    else if us == 0 && ls == 0 && bb.isNull then
      let newLb := (id / 64) * 64
      let bit : UInt64 := 1 <<< ((id - newLb) &&& 63)
      scSnapAllocIdSet jh 0 bit newLb .null
    else
      let targetLb := ((id / 64) - 1) * 64
      let upperLb := lb + 64
      let (newLb, newLs, evictUs) :=
        if us != 0 && !upperLb.toBitVec.slt targetLb.toBitVec then
          (upperLb, us, (0 : UInt64))
        else
          ((id / 64) * 64, (0 : UInt64), us)
      let (newBb, jh1) := scSnapAppendEvicted jh bb lb ls upperLb evictUs
      let newOff := (id - newLb).toNat
      if newOff < 64 then
        scSnapAllocIdSet jh1 0 (newLs ||| (1 <<< (UInt64.ofNat newOff &&& 63))) newLb newBb
      else
        scSnapAllocIdSet jh1 (1 <<< (UInt64.ofNat (newOff - 64) &&& 63)) newLs newLb newBb

def scSnapIdSetClear (jh : JvmHeap ScSnapExt) (emptyAddr addr : Nat) (id : UInt64) :
    Nat × JvmHeap ScSnapExt :=
  match scSnapIdSetFields? jh addr with
  | none => (addr, jh)
  | some (us, ls, lb, bb) =>
    let off := id - lb
    if off.toBitVec.slt 0#64 then
      match bb with
      | .heapRef arrAddr =>
        match jh.get? arrAddr with
        | some (.longArray xs) =>
          let idx := scSnapBinarySearch xs id
          if idx.toBitVec.slt 0#32 then (addr, jh)
          else
            let rem := scSnapRemoveAt xs.toList idx.toNat
            if rem.isEmpty then
              if us == 0 && ls == 0 then (emptyAddr, jh)
              else scSnapAllocIdSet jh us ls lb .null
            else
              let (arrAddr', jh1) := jh.alloc (.longArray rem.toArray)
              scSnapAllocIdSet jh1 us ls lb (.heapRef arrAddr')
        | _ => (addr, jh)
      | _ => (addr, jh)
    else if off.toBitVec.slt 64#64 then
      let bit : UInt64 := 1 <<< (off &&& 63)
      if (ls &&& bit) == 0 then (addr, jh)
      else
        let newLs := ls &&& (bit ^^^ 18446744073709551615)
        if us == 0 && newLs == 0 && bb.isNull then (emptyAddr, jh)
        else scSnapAllocIdSet jh us newLs lb bb
    else if off.toBitVec.slt 128#64 then
      let bit : UInt64 := 1 <<< ((off - 64) &&& 63)
      if (us &&& bit) == 0 then (addr, jh)
      else
        let newUs := us &&& (bit ^^^ 18446744073709551615)
        if newUs == 0 && ls == 0 && bb.isNull then (emptyAddr, jh)
        else scSnapAllocIdSet jh newUs ls lb bb
    else (addr, jh)

def scSnapBeqExt : ScSnapExt → ScSnapExt → Bool
  | a, b => a == b

def scSnapBeqRefExt : ScSnapExt → ScSnapExt → Option Bool
  | a, b => some (a == b)

def scSnapIsSubtypeOf (sub sup : String) : Bool :=
  sub == sup ||
  defaultIsSubtypeOf sub sup ||
  (sub == "androidx/compose/runtime/SnapshotMutableIntStateImpl" &&
    (sup == "androidx/compose/runtime/snapshots/StateObject" ||
     sup == "androidx/compose/runtime/snapshots/StateObjectImpl")) ||
  (sub == "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord" &&
    sup == "androidx/compose/runtime/snapshots/StateRecord") ||
  (sub == "androidx/compose/runtime/SnapshotMutableStateImpl" &&
    (sup == "androidx/compose/runtime/snapshots/StateObject" ||
     sup == "androidx/compose/runtime/snapshots/StateObjectImpl")) ||
  (sub == "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord" &&
    sup == "androidx/compose/runtime/snapshots/StateRecord") ||
  (sub == "androidx/compose/runtime/snapshots/GlobalSnapshot" &&
    sup == "androidx/compose/runtime/snapshots/Snapshot") ||
  (sub == "androidx/compose/runtime/snapshots/SnapshotIdSet" &&
    sup == "java/lang/Iterable") ||
  (sub == "androidx/compose/runtime/snapshots/SnapshotIdSet$iterator$1" &&
    sup == "kotlin/jvm/functions/Function2") ||
  (sub == "java/util/ArrayList" &&
    (sup == "java/util/Collection" || sup == "java/util/List")) ||
  (sub == "java/lang/IllegalStateException" &&
    (sup == "java/lang/RuntimeException" || sup == "java/lang/Exception" ||
     sup == "java/lang/Throwable"))

def scSnapExtInstanceOf (cls : String) (e : ScSnapExt) : Bool :=
  if cls == "java/lang/Object" then true
  else
    match e with
    | .globalSnapshot _ =>
      cls == "androidx/compose/runtime/snapshots/GlobalSnapshot" ||
      cls == "androidx/compose/runtime/snapshots/Snapshot"
    | .nestedSnapshot _ =>
      cls == "androidx/compose/runtime/snapshots/Snapshot"
    | .snapshotCompanion =>
      cls == "androidx/compose/runtime/snapshots/Snapshot$Companion"
    | .structuralPolicy | .neverEqualPolicy | .customMergePolicy _ =>
      cls == "androidx/compose/runtime/SnapshotMutationPolicy"
    | .setterLambda _ _ =>
      cls == "kotlin/jvm/functions/Function1"
    | .seqOf _ =>
      cls == "kotlin/sequences/Sequence"
    | .iterOf _ =>
      cls == "java/util/Iterator"
    | .recordIdFn1 =>
      cls == "kotlin/jvm/functions/Function1"
    | .unionIdFn2 =>
      cls == "kotlin/jvm/functions/Function2"
    | .exObj exCls _ =>
      scSnapIsSubtypeOf exCls cls
    | .longList _ | .strList _ => false

def scSnapHooks : JvmHooks ScSnapExt ScSnapHeap where
  beqExt := scSnapBeqExt
  beqRefExt := scSnapBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := scSnapIsSubtypeOf
  checkInstanceOf := defaultCheckInstanceOf scSnapExtInstanceOf
  checkCast := defaultCheckCast fun cls e =>
    if scSnapExtInstanceOf cls e then some (.ext e) else none
  stepNewClass st cls :=
    match cls with
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord" =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [
        ("snapshotId", .i64 0),
        ("value", .i32 0),
        ("next", .null),
      ])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord" =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [
        ("snapshotId", .i64 0),
        ("value", .null),
        ("next", .null),
      ])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet" =>
      let (addr, jh') := scSnapAllocIdSet st.jvmHeap 0 0 0 .null
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet$Companion" =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet$iterator$1" =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [("this$0", .null)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | "java/util/ArrayList" =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [("items", .ext (.strList []))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
    | _ =>
      let (addr, jh') := st.jvmHeap.alloc (.instance cls [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  resolveStatic st cls name _ :=
    match cls, name with
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | "kotlin/Unit", "INSTANCE" => some .unit
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "EMPTY" => some (.heapRef st.heap.emptySetAddr)
    | _, _ => none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/snapshots/StateObjectImpl", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/snapshots/StateRecord", "<init>", "(J)V",
        .i64 sid :: .heapRef addr :: rest =>
      let jh' := scSnapSetField st.jvmHeap addr "snapshotId" (.i64 sid)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/lang/Object", "<init>", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/Object", "toString", "()Ljava/lang/String;", .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str s!"SnapshotIdSet@{addr}" :: rest })
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord", "<init>", "(JI)V",
        .i32 v :: .i64 sid :: .heapRef addr :: rest =>
      let jh1 := scSnapSetField st.jvmHeap addr "snapshotId" (.i64 sid)
      let jh2 := scSnapSetField jh1 addr "value" (.i32 v)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord", "<init>",
        "(JLjava/lang/Object;)V", v :: .i64 sid :: .heapRef addr :: rest =>
      let jh1 := scSnapSetField st.jvmHeap addr "snapshotId" (.i64 sid)
      let jh2 := scSnapSetField jh1 addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "<init>", "(JJJ[J)V",
        below :: .i64 lb :: .i64 ls :: .i64 us :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.set addr (.instance "androidx/compose/runtime/snapshots/SnapshotIdSet" [
        ("upperSet", .i64 us),
        ("lowerSet", .i64 ls),
        ("lowerBound", .i64 lb),
        ("belowBound", below),
      ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet$Companion", "<init>", _, _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet$iterator$1", "<init>", _,
        _cont :: setRef :: .heapRef iterAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap iterAddr "this$0" setRef
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "java/util/ArrayList", "<init>", "(I)V", _cap :: .heapRef listAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap listAddr "items" (.ext (.strList []))
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "appendEvictedSets", "([JJJJJ)[J",
        .i64 us :: .i64 ub :: .i64 ls :: .i64 lb :: below :: _this :: rest =>
      let (resVal, jh') := scSnapAppendEvicted st.jvmHeap below lb ls ub us
      .inl (some { st with pc := st.pc + 1, stack := resVal :: rest, jvmHeap := jh' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/snapshots/SnapshotKt", "currentSnapshot", _, rest =>
      let snap := if st.heap.isGlobalSnapshot then
        ScSnapExt.globalSnapshot st.heap.currentSnapshotId
      else
        ScSnapExt.nestedSnapshot st.heap.currentSnapshotId
      .inl (some { st with pc := st.pc + 1, stack := .ext snap :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotId_jvmKt", "toSnapshotId", "(I)J",
        .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (scSnapSignExtend32To64 v) :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "readable", _, _obj :: recRef :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := recRef :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "current", _, _obj :: recRef :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := recRef :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "getLock", _, rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef st.heap.lockAddr :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "overwritableRecord",
        "(Landroidx/compose/runtime/snapshots/StateRecord;Landroidx/compose/runtime/snapshots/StateObject;Landroidx/compose/runtime/snapshots/Snapshot;Landroidx/compose/runtime/snapshots/StateRecord;)Landroidx/compose/runtime/snapshots/StateRecord;",
        .heapRef candAddr :: _snap :: _obj :: _firstRef :: rest =>
      if st.heap.throwNextOverwritable then .inr none
      else if st.heap.copyOnWrite then
        match st.jvmHeap.get? candAddr with
        | some (.instance recCls fields) =>
          let curVal := (fields.find? (fun p => p.1 == "value")).map Prod.snd |>.getD .null
          let prevHead := st.heap.latestRecordAddr?.getD candAddr
          let nextSid := st.heap.currentSnapshotId + 1
          let (newAddr, jh') := st.jvmHeap.alloc
            (.instance recCls [
              ("snapshotId", .i64 nextSid),
              ("value", curVal),
              ("next", .heapRef prevHead),
            ])
          .inl (some {
            st with
            pc := st.pc + 1
            stack := .heapRef newAddr :: rest
            jvmHeap := jh'
            heap := {
              st.heap with
              currentSnapshotId := nextSid
              latestRecordAddr? := some newAddr
            }
          })
        | _ => .inr none
      else
        .inl (some { st with pc := st.pc + 1, stack := .heapRef candAddr :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotKt", "notifyWrite", _, _obj :: _snap :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with writeNotifications := st.heap.writeNotifications + 1 }
      })
    | "androidx/compose/runtime/SnapshotStateKt", "structuralEqualityPolicy", _, rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .structuralPolicy :: rest })
    | "kotlin/jvm/internal/Intrinsics", "compare", "(JJ)I", .i64 b :: .i64 a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (scSnapCompareI64 a b) :: rest })
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        b :: a :: rest =>
      match JvmVal.refEq? scSnapBeqRefExt a b (fun _ => true) with
      | some eq => .inl (some { st with pc := st.pc + 1, stack := .bool eq :: rest })
      | none => .inl (some { st with pc := st.pc + 1, stack := .bool (JvmVal.beqVal scSnapBeqExt a b) :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotId_jvmKt", "binarySearch", "([JJ)I",
        .i64 target :: .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.longArray xs) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (scSnapBinarySearch xs target) :: rest })
      | _ => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotId_jvmKt", "withIdInsertedAt", "([JIJ)[J",
        .i64 id :: .i32 idx :: .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.longArray xs) =>
        let (newAddr, jh') := st.jvmHeap.alloc (.longArray (scSnapInsertAt xs.toList idx.toNat id).toArray)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotId_jvmKt", "withIdRemovedAt", "([JI)[J",
        .i32 idx :: .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.longArray xs) =>
        let rem := scSnapRemoveAt xs.toList idx.toNat
        if rem.isEmpty then
          .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
        else
          let (newAddr, jh') := st.jvmHeap.alloc (.longArray rem.toArray)
          .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotId_jvmKt", "snapshotIdArrayWithCapacity", "(I)[J",
        .i32 cap :: rest =>
      let (newAddr, jh') := st.jvmHeap.alloc (.longArray (Array.replicate cap.toNat 0))
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | "kotlin/collections/ArraysKt", "copyInto$default", _,
        _marker :: _mask :: _end :: _start :: _dstOff :: .heapRef dstAddr :: .heapRef srcAddr :: rest =>
      match st.jvmHeap.get? srcAddr, st.jvmHeap.get? dstAddr with
      | some (.longArray src), some (.longArray dst) =>
        let merged := (src.toList ++ dst.toList.drop src.size).toArray
        let jh' := st.jvmHeap.set dstAddr (.longArray merged)
        .inl (some { st with pc := st.pc + 1, stack := .heapRef dstAddr :: rest, jvmHeap := jh' })
      | _, _ => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "access$getBelowBound$p", _,
        .heapRef setAddr :: rest =>
      match scSnapGetField? st.jvmHeap setAddr "belowBound" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "access$getLowerSet$p", _,
        .heapRef setAddr :: rest =>
      match scSnapGetField? st.jvmHeap setAddr "lowerSet" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "access$getLowerBound$p", _,
        .heapRef setAddr :: rest =>
      match scSnapGetField? st.jvmHeap setAddr "lowerBound" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "access$getUpperSet$p", _,
        .heapRef setAddr :: rest =>
      match scSnapGetField? st.jvmHeap setAddr "upperSet" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "java/lang/Long", "valueOf", "(J)Ljava/lang/Long;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong v :: rest })
    | "java/lang/String", "valueOf", "(J)Ljava/lang/String;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str (toString (scSnapToSignedI64 v)) :: rest })
    | "kotlin/sequences/SequencesKt", "sequence", _, .heapRef iterAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.seqOf iterAddr) :: rest })
    | "kotlin/collections/CollectionsKt", "collectionSizeOrDefault", _,
        .i32 defVal :: _iter :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 defVal :: rest })
    | "androidx/compose/runtime/snapshots/ListUtilsKt", "fastJoinToString$default", _,
        _marker :: _mask :: _tr :: _trunc :: _lim :: _post :: _pre :: _sep ::
        .heapRef listAddr :: rest =>
      match scSnapGetField? st.jvmHeap listAddr "items" with
      | some (.ext (.strList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .str (String.intercalate ", " xs) :: rest })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/snapshots/Snapshot", "getSnapshotId", "()J",
        .ext (.globalSnapshot sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 sid :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot", "getSnapshotId", "()J",
        .ext (.nestedSnapshot sid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 sid :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "getCurrent", _,
        .ext .snapshotCompanion :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext (.globalSnapshot st.heap.currentSnapshotId) :: rest
      })
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord", "getValue", "()I",
        .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "value" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord", "setValue", "(I)V",
        .i32 v :: .heapRef recAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap recAddr "value" (.i32 v)
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with intWriteLog := st.heap.intWriteLog ++ [v] }
      })
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord",
        "setNext$androidx_compose_runtime_runtime", _, nextRef :: .heapRef recAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap recAddr "next" nextRef
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord", "create",
        "(J)Landroidx/compose/runtime/snapshots/StateRecord;", .i64 sid :: .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "value" with
      | some (.i32 v) =>
        let (newAddr, jh') := st.jvmHeap.alloc
          (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord" [
            ("snapshotId", .i64 sid),
            ("value", .i32 v),
            ("next", .null),
          ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl", "getIntValue", "()I",
        .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "next" with
      | some (.heapRef recAddr) =>
        match scSnapGetField? st.jvmHeap recAddr "value" with
        | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
        | _ => .inr none
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl", "setIntValue", "(I)V",
        .i32 v :: .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "next" with
      | some (.heapRef recAddr) =>
        let jh' := scSnapSetField st.jvmHeap recAddr "value" (.i32 v)
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := jh'
          heap := { st.heap with intWriteLog := st.heap.intWriteLog ++ [v] }
        })
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl", "component1",
        "()Ljava/lang/Integer;", .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "next" with
      | some (.heapRef recAddr) =>
        match scSnapGetField? st.jvmHeap recAddr "value" with
        | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .boxedInt v :: rest })
        | _ => .inr none
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableIntStateImpl", "hashCode", "()I",
        .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (1000 + addr)) :: rest })
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord", "getValue",
        "()Ljava/lang/Object;", .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord", "setValue",
        "(Ljava/lang/Object;)V", v :: .heapRef recAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap recAddr "value" v
      let log' := match v with
        | .str s => st.heap.strWriteLog ++ [s]
        | _ => st.heap.strWriteLog
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with strWriteLog := log' }
      })
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord",
        "setNext$androidx_compose_runtime_runtime", _, nextRef :: .heapRef recAddr :: rest =>
      let jh' := scSnapSetField st.jvmHeap recAddr "next" nextRef
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord",
        "getSnapshotId$androidx_compose_runtime_runtime", "()J", .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "snapshotId" with
      | some (.i64 sid) => .inl (some { st with pc := st.pc + 1, stack := .i64 sid :: rest })
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord", "create",
        "()Landroidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord;",
        .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "value" with
      | some v =>
        let (newAddr, jh') := st.jvmHeap.alloc
          (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord" [
            ("snapshotId", .i64 st.heap.currentSnapshotId),
            ("value", v),
            ("next", .null),
          ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord", "create",
        "(J)Landroidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord;",
        .i64 sid :: .heapRef recAddr :: rest =>
      match scSnapGetField? st.jvmHeap recAddr "value" with
      | some v =>
        let (newAddr, jh') := st.jvmHeap.alloc
          (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord" [
            ("snapshotId", .i64 sid),
            ("value", v),
            ("next", .null),
          ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl", "getPolicy", _,
        .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "policy" with
      | some p => .inl (some { st with pc := st.pc + 1, stack := p :: rest })
      | none => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl", "getValue", "()Ljava/lang/Object;",
        .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "next" with
      | some (.heapRef recAddr) =>
        match scSnapGetField? st.jvmHeap recAddr "value" with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl", "setValue", "(Ljava/lang/Object;)V",
        v :: .heapRef stateAddr :: rest =>
      match scSnapGetField? st.jvmHeap stateAddr "next" with
      | some (.heapRef recAddr) =>
        let jh' := scSnapSetField st.jvmHeap recAddr "value" v
        let log' := match v with
          | .str s => st.heap.strWriteLog ++ [s]
          | _ => st.heap.strWriteLog
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := jh'
          heap := { st.heap with strWriteLog := log' }
        })
      | _ => .inr none
    | "androidx/compose/runtime/SnapshotMutableStateImpl", "hashCode", "()I",
        .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (UInt32.ofNat (2000 + addr)) :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "get", "(J)Z",
        .i64 id :: .heapRef setAddr :: rest =>
      let b := scSnapIdSetGet st.jvmHeap setAddr id
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if b then 1 else 0) :: rest })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "set", _,
        .i64 id :: .heapRef setAddr :: rest =>
      let (newAddr, jh') := scSnapIdSetSet st.jvmHeap setAddr id
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | "androidx/compose/runtime/snapshots/SnapshotIdSet", "clear", _,
        .i64 id :: .heapRef setAddr :: rest =>
      let (newAddr, jh') := scSnapIdSetClear st.jvmHeap st.heap.emptySetAddr setAddr id
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | "java/lang/Number", "longValue", "()J", .boxedLong v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "androidx/compose/runtime/SnapshotMutationPolicy", "equivalent", _,
        b :: a :: .ext pol :: rest =>
      let eq := match pol with
        | .structuralPolicy | .customMergePolicy _ => JvmVal.beqVal scSnapBeqExt a b
        | .neverEqualPolicy => false
        | _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | "androidx/compose/runtime/SnapshotMutationPolicy", "merge", _,
        _applied :: _cur :: _prev :: .ext pol :: rest =>
      let res := match pol with
        | .customMergePolicy s => JvmVal.str s
        | _ => .null
      .inl (some { st with pc := st.pc + 1, stack := res :: rest })
    | "kotlin/sequences/Sequence", "iterator", _, .ext (.seqOf iterAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.iterOf iterAddr) :: rest })
    | "java/lang/Iterable", "iterator", _, .heapRef setAddr :: rest =>
      let elems := scSnapIdSetElements st.jvmHeap setAddr
      let (iterAddr, jh') := st.jvmHeap.alloc (.instance "ScSnapLongIter" [
        ("rem", .ext (.longList elems)),
      ])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef iterAddr :: rest, jvmHeap := jh' })
    | "java/util/Iterator", "hasNext", "()Z", .heapRef iterAddr :: rest =>
      match scSnapGetField? st.jvmHeap iterAddr "rem" with
      | some (.ext (.longList xs)) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if xs.isEmpty then 0 else 1) :: rest })
      | _ => .inr none
    | "java/util/Iterator", "next", "()Ljava/lang/Object;", .heapRef iterAddr :: rest =>
      match scSnapGetField? st.jvmHeap iterAddr "rem" with
      | some (.ext (.longList (x :: xs))) =>
        let jh' := scSnapSetField st.jvmHeap iterAddr "rem" (.ext (.longList xs))
        .inl (some { st with pc := st.pc + 1, stack := .boxedLong x :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "java/util/Collection", "add", "(Ljava/lang/Object;)Z",
        .str s :: .heapRef listAddr :: rest =>
      match scSnapGetField? st.jvmHeap listAddr "items" with
      | some (.ext (.strList xs)) =>
        let jh' := scSnapSetField st.jvmHeap listAddr "items" (.ext (.strList (xs ++ [s])))
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
      | _ => .inr none
    | "kotlin/jvm/functions/Function1", "invoke", _,
        .boxedLong v :: .ext .recordIdFn1 :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .unit :: rest
        heap := { st.heap with visitedIds := st.heap.visitedIds ++ [v] }
      })
    | "kotlin/jvm/functions/Function2", "invoke", _,
        .boxedLong v :: .heapRef accAddr :: .ext .unionIdFn2 :: rest =>
      let (nextAddr, jh') := scSnapIdSetSet st.jvmHeap accAddr v
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .heapRef nextAddr :: rest
        jvmHeap := jh'
        heap := { st.heap with visitedIds := st.heap.visitedIds ++ [v] }
      })
    | _, _, _, _ => .inr none
  stepInvokeDynamic st bsmKind bsmArg _ :=
    if bsmKind == "LambdaMetafactory" then
      match st.stack with
      | .heapRef rAddr :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.setterLambda bsmArg rAddr) :: rest })
      | _ => .inr none
    else .inr none

/-- One-shot throw hook for `SnapshotKt.overwritableRecord`: throws once and clears the flag so
a waiting thread can subsequently acquire the released monitor and succeed. -/
def scSnapThrowHook : JvmThrowHook ScSnapExt ScSnapHeap := fun st instr =>
  match instr with
  | .invokestatic "androidx/compose/runtime/snapshots/SnapshotKt" "overwritableRecord" _ =>
    if st.heap.throwNextOverwritable then
      some (
        .ext (.exObj "java/lang/IllegalStateException" "overwritable-failed"),
        st.jvmHeap,
        { st.heap with throwNextOverwritable := false },
      )
    else none
  | _ => none

/-- Honest SC-DRF multithreaded synchronization and plain-field race-tracking hook for Compose
Runtime snapshot records (`IntStateStateRecord.getValue`/`setValue`, `StateStateRecord.getValue`/
`setValue`, and monitor-checked MVCC `SnapshotKt.overwritableRecord`).

Crucially, `getValue` and `setValue` on `IntStateStateRecord` and `StateStateRecord` perform full
JMM `checkPlainReadRace` / `checkPlainWriteRace` checks and record accesses in
`MtJvmState.fieldHistory` for `(recAddr, "value")` — never masking concurrent read-write or
write-write races behind `stepInvokeVirtual`. -/
def scSnapSyncHook : MtSyncHook ScSnapExt ScSnapHeap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
      "getValue" "()I",
      .heapRef recAddr :: rest =>
    match scSnapGetField? s.jvmHeap recAddr "value" with
    | some (.i32 v) =>
      let key : FieldKey := (recAddr, "value")
      let hist := (assocGet? s.fieldHistory key).getD {}
      if checkPlainReadRace t.id t.clock hist then
        some (.dataRace t.id recAddr "value")
      else
        let hist' := { hist with lastReads := (t.id, vcGet t.clock t.id) :: hist.lastReads }
        let s1 := { s with fieldHistory := assocSet s.fieldHistory key hist' }
        some (.stepped (s1.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 v :: rest, clock := t.clock }))
    | _ => some (.trapped t.id)
  | .invokevirtual "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
      "setValue" "(I)V",
      .i32 v :: .heapRef recAddr :: rest =>
    let key : FieldKey := (recAddr, "value")
    let hist := (assocGet? s.fieldHistory key).getD {}
    if checkPlainWriteRace t.id t.clock hist then
      some (.dataRace t.id recAddr "value")
    else
      let jh' := scSnapSetField s.jvmHeap recAddr "value" (.i32 v)
      let clkWrite := vcGet t.clock t.id
      let hist' : FieldAccessHistory := { lastWrite? := some (t.id, clkWrite), lastReads := [] }
      let clk' := vcTick t.clock t.id
      let s1 := {
        s with
        jvmHeap := jh'
        heap := { s.heap with intWriteLog := s.heap.intWriteLog ++ [v] }
        fieldHistory := assocSet s.fieldHistory key hist'
      }
      some (.stepped (s1.updateThread t.id fun cur =>
        { cur with pc := cur.pc + 1, stack := rest, clock := clk' }))
  | .invokevirtual "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
      "getValue" "()Ljava/lang/Object;",
      .heapRef recAddr :: rest =>
    match scSnapGetField? s.jvmHeap recAddr "value" with
    | some v =>
      let key : FieldKey := (recAddr, "value")
      let hist := (assocGet? s.fieldHistory key).getD {}
      if checkPlainReadRace t.id t.clock hist then
        some (.dataRace t.id recAddr "value")
      else
        let hist' := { hist with lastReads := (t.id, vcGet t.clock t.id) :: hist.lastReads }
        let s1 := { s with fieldHistory := assocSet s.fieldHistory key hist' }
        some (.stepped (s1.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := v :: rest, clock := t.clock }))
    | none => some (.trapped t.id)
  | .invokevirtual "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
      "setValue" "(Ljava/lang/Object;)V",
      v :: .heapRef recAddr :: rest =>
    let key : FieldKey := (recAddr, "value")
    let hist := (assocGet? s.fieldHistory key).getD {}
    if checkPlainWriteRace t.id t.clock hist then
      some (.dataRace t.id recAddr "value")
    else
      let jh' := scSnapSetField s.jvmHeap recAddr "value" v
      let log' := match v with
        | .str str => s.heap.strWriteLog ++ [str]
        | _ => s.heap.strWriteLog
      let clkWrite := vcGet t.clock t.id
      let hist' : FieldAccessHistory := { lastWrite? := some (t.id, clkWrite), lastReads := [] }
      let clk' := vcTick t.clock t.id
      let s1 := {
        s with
        jvmHeap := jh'
        heap := { s.heap with strWriteLog := log' }
        fieldHistory := assocSet s.fieldHistory key hist'
      }
      some (.stepped (s1.updateThread t.id fun cur =>
        { cur with pc := cur.pc + 1, stack := rest, clock := clk' }))
  | .invokestatic "androidx/compose/runtime/snapshots/SnapshotKt" "overwritableRecord"
      "(Landroidx/compose/runtime/snapshots/StateRecord;Landroidx/compose/runtime/snapshots/StateObject;Landroidx/compose/runtime/snapshots/Snapshot;Landroidx/compose/runtime/snapshots/StateRecord;)Landroidx/compose/runtime/snapshots/StateRecord;",
      .heapRef candAddr :: _snap :: _obj :: _firstRef :: rest =>
    if s.heap.throwNextOverwritable then
      none
    else
      match assocGet? s.monitors s.heap.lockAddr with
      | some entry =>
        if entry.owner == t.id then
          if s.heap.copyOnWrite then
            match s.jvmHeap.get? candAddr with
            | some (.instance recCls fields) =>
              let curVal := (fields.find? (fun p => p.1 == "value")).map Prod.snd |>.getD .null
              let prevHead := s.heap.latestRecordAddr?.getD candAddr
              let nextSid := s.heap.currentSnapshotId + 1
              let (newAddr, jh') := s.jvmHeap.alloc
                (.instance recCls [
                  ("snapshotId", .i64 nextSid),
                  ("value", curVal),
                  ("next", .heapRef prevHead),
                ])
              let s1 := {
                s with
                jvmHeap := jh'
                heap := {
                  s.heap with
                  currentSnapshotId := nextSid
                  latestRecordAddr? := some newAddr
                }
              }
              some (.stepped (s1.updateThread t.id fun cur =>
                { cur with pc := cur.pc + 1, stack := .heapRef newAddr :: rest }))
            | _ => some (.trapped t.id)
          else
            some (.stepped (s.updateThread t.id fun cur =>
              { cur with pc := cur.pc + 1, stack := .heapRef candAddr :: rest }))
        else
          some (.illegalMonitorState t.id s.heap.lockAddr)
      | none => some (.illegalMonitorState t.id s.heap.lockAddr)
  | _, _ => none

def scSnapInitState (slots : List (Nat × JvmVal ScSnapExt))
    (heap : ScSnapHeap := {}) (jvmHeap : JvmHeap ScSnapExt := {}) :
    JvmState ScSnapExt ScSnapHeap :=
  initJvmState slots (.i32 0) heap jvmHeap

/-! ## Part 1: `SnapshotMutableIntStateImpl` (15 methods + SC-DRF monitor proofs) -/

/-- Shared JVM heap for `SnapshotMutableIntStateImpl` with monitor lock at `0`,
`IntStateStateRecord` at `1`, and `SnapshotMutableIntStateImpl` instance at `2`. -/
def scSnapIntStateHeap (initVal : UInt32) : JvmHeap ScSnapExt :=
  let h0 : JvmHeap ScSnapExt := {}
  let (_, jh0) := h0.alloc (.instance "androidx/compose/runtime/SynchronizedObject" [])
  let (recAddr, jh1) := jh0.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord" [
      ("snapshotId", .i64 1),
      ("value", .i32 initVal),
      ("next", .null),
    ])
  let (_, jh2) := jh1.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl" [
      ("next", .heapRef recAddr),
    ])
  jh2

/-- 1a. `SnapshotMutableIntStateImpl.setIntValue`: no-op equality short-circuit skips monitor
acquisition and `notifyWrite` under SC-DRF semantics. -/
theorem scDrfSnapshotMutableIntStateImpl_setIntValue_noop :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 23)]
        { threads := [{
            id := 0
            pc := 0
            prog := SnapshotMutableIntStateImpl_setIntValue_prog
            handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 10)]
            clock := [(0, 1)]
            status := .running
          }]
          heap := { lockAddr := 0 }
          jvmHeap := scSnapIntStateHeap 10
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.i32 10) ∧
      sEnd.heap.writeNotifications = 0 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- 1b. `SnapshotMutableIntStateImpl.setIntValue`: two-thread contention on `SnapshotKt.getLock()`
blocks Thread 1 when Thread 0 holds the monitor (mutual exclusion). -/
theorem scDrfSnapshotMutableIntStateImpl_setIntValue_contendedBlocks :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 44), (1, 44)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableIntStateImpl_setIntValue_prog
            handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 42)]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableIntStateImpl_setIntValue_prog
            handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 99)]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0 }
        jvmHeap := scSnapIntStateHeap 10
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .blocked 1 0 := by
  rfl

/-- 1c. `SnapshotMutableIntStateImpl.setIntValue`: two-thread interleaved monitor-protected MVCC
copy-on-write mutation completes data-race-free under full `fieldHistory` race tracking:
`overwritableRecord` allocates fresh records `3` (`42`, snapshot 2) and `4` (`99`, snapshot 3)
linked `4 → 3 → 1`, leaving old snapshot record `1` (`10`) intact so Thread 1's unlocked pre-lock
`getValue()` on record `1` never races with Thread 0's write, and releases the monitor. -/
theorem scDrfSnapshotMutableIntStateImpl_setIntValue_twoThreadDrf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 44), (1, 43), (0, 40), (1, 41)]
        { threads := [
            { id := 0
              pc := 0
              prog := SnapshotMutableIntStateImpl_setIntValue_prog
              handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 42)]
              clock := [(0, 1)]
              status := .running },
            { id := 1
              pc := 0
              prog := SnapshotMutableIntStateImpl_setIntValue_prog
              handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 99)]
              clock := [(1, 1)]
              status := .running },
          ]
          heap := { lockAddr := 0 }
          jvmHeap := scSnapIntStateHeap 10
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.i32 10) ∧
      scSnapGetField? sEnd.jvmHeap 3 "value" = some (.i32 42) ∧
      scSnapGetField? sEnd.jvmHeap 4 "value" = some (.i32 99) ∧
      scSnapGetField? sEnd.jvmHeap 4 "next" = some (.heapRef 3) ∧
      sEnd.heap.latestRecordAddr? = some 4 ∧
      sEnd.heap.intWriteLog = [42, 99] ∧
      sEnd.heap.writeNotifications = 2 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- 1c-neg. Honest JMM read-write race witness for `SnapshotMutableIntStateImpl.setIntValue`:
if `overwritableRecord` mutates record `1` in-place (`copyOnWrite := false`) while Thread 1 has
already performed its unlocked pre-lock `getValue()` read on record `1` with no happens-before
edge to Thread 0, `scSnapSyncHook` genuinely detects `MtStepOutcome.dataRace 0 1 "value"`.
This formally explains why Compose Runtime's MVCC copy-on-write record allocation is essential for
SC-DRF soundness alongside `SnapshotKt.getLock()`. -/
theorem scDrfSnapshotMutableIntStateImpl_setIntValue_inPlace_races :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 44), (1, 43), (0, 40), (1, 41)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableIntStateImpl_setIntValue_prog
            handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 42)]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableIntStateImpl_setIntValue_prog
            handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 99)]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0, copyOnWrite := false }
        jvmHeap := scSnapIntStateHeap 10
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .dataRace 0 1 "value" := by
  rfl

/-- 1d. `SnapshotMutableIntStateImpl.setIntValue`: when `overwritableRecord` throws inside the
critical section, the lifted exception handler executes `monitorexit` and rethrows, allowing
Thread 1 to acquire the released monitor, allocate fresh MVCC record `3`, and complete the update
without data races. -/
theorem scDrfSnapshotMutableIntStateImpl_setIntValue_exceptionReleasesMonitor :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 60), (1, 84)]
        { threads := [
            { id := 0
              pc := 0
              prog := SnapshotMutableIntStateImpl_setIntValue_prog
              handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 42)]
              clock := [(0, 1)]
              status := .running },
            { id := 1
              pc := 0
              prog := SnapshotMutableIntStateImpl_setIntValue_prog
              handlers := SnapshotMutableIntStateImpl_setIntValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .i32 99)]
              clock := [(1, 1)]
              status := .running },
          ]
          heap := { lockAddr := 0, throwNextOverwritable := true }
          jvmHeap := scSnapIntStateHeap 10
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.i32 10) ∧
      scSnapGetField? sEnd.jvmHeap 3 "value" = some (.i32 99) ∧
      sEnd.heap.latestRecordAddr? = some 3 ∧
      sEnd.heap.writeNotifications = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exObj "java/lang/IllegalStateException" "overwritable-failed"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `SnapshotMutableIntStateImpl.<init>`: global snapshot initializes a single record; nested
snapshot links a fallback record with snapshotId `1`. -/
theorem scDrfSnapshotMutableIntStateImpl_init (v : UInt32) :
    let h0 : JvmHeap ScSnapExt :=
      ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl" [("next", .null)]) |>.2
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 50 SnapshotMutableIntStateImpl_init_prog 0
        SnapshotMutableIntStateImpl_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i32 v)]
          { currentSnapshotId := 7, isGlobalSnapshot := true } h0) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "next" = some (.heapRef 1) ∧
      scSnapGetField? endSt.jvmHeap 1 "value" = some (.i32 v) ∧
      scSnapGetField? endSt.jvmHeap 1 "snapshotId" = some (.i64 7) ∧
      scSnapGetField? endSt.jvmHeap 1 "next" = some .null) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 60 SnapshotMutableIntStateImpl_init_prog 0
        SnapshotMutableIntStateImpl_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i32 v)]
          { currentSnapshotId := 7, isGlobalSnapshot := false } h0) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "next" = some (.heapRef 1) ∧
      scSnapGetField? endSt.jvmHeap 1 "next" = some (.heapRef 2) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 1) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.i32 v)) := by
  constructor <;> (refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl)

/-- `SnapshotMutableIntStateImpl.getFirstStateRecord`, `getIntValue`, `getPolicy`, `component1`,
`component2`, `prependStateRecord`, `toString`, `getDebuggerDisplayValue`, annotations,
`component2$lambda$0`, bridge `component1`, and `<clinit>`. -/
theorem scDrfSnapshotMutableIntStateImpl_accessorsAndHelpers (v newV : UInt32) :
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_getFirstStateRecord_prog 0
        SnapshotMutableIntStateImpl_getFirstStateRecord_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableIntStateImpl_getIntValue_prog 0
        SnapshotMutableIntStateImpl_getIntValue_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.i32 v, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableIntStateImpl_getPolicy_prog 0
        SnapshotMutableIntStateImpl_getPolicy_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.ext .structuralPolicy, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_component1_prog 0
        SnapshotMutableIntStateImpl_component1_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.boxedInt v, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_component1_1_prog 0
        SnapshotMutableIntStateImpl_component1_1_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.boxedInt v, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_component2_prog 0
        SnapshotMutableIntStateImpl_component2_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.ext (.setterLambda
          "REF_invokeStatic androidx/compose/runtime/SnapshotMutableIntStateImpl.component2$lambda$0:(Landroidx/compose/runtime/SnapshotMutableIntStateImpl;I)Lkotlin/Unit;"
          2), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableIntStateImpl_prependStateRecord_prog 0
        SnapshotMutableIntStateImpl_prependStateRecord_prog
        (scSnapInitState [(0, .heapRef 2), (1, .heapRef 1)] {} (scSnapIntStateHeap v)) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "next" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 30 SnapshotMutableIntStateImpl_getDebuggerDisplayValue_prog 0
        SnapshotMutableIntStateImpl_getDebuggerDisplayValue_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap v)) =
        some (.i32 v, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 4 SnapshotMutableIntStateImpl_getDebuggerDisplayValue_annotations_prog 0
        SnapshotMutableIntStateImpl_getDebuggerDisplayValue_annotations_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_component2_lambda_0_prog 0
        SnapshotMutableIntStateImpl_component2_lambda_0_prog
        (scSnapInitState [(0, .heapRef 2), (1, .i32 newV)] {} (scSnapIntStateHeap v)) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 1 "value" = some (.i32 newV)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 4 SnapshotMutableIntStateImpl_clinit_prog 0
        SnapshotMutableIntStateImpl_clinit_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt)) := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩,
    ⟨_, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩⟩

/-- `SnapshotMutableIntStateImpl.toString` formats `"MutableIntState(value=<v>)@<hash>"`. -/
theorem scDrfSnapshotMutableIntStateImpl_toString :
    ∃ endSt,
      Jvm.runJvmResFast scSnapHooks 32 SnapshotMutableIntStateImpl_toString_prog 0
        SnapshotMutableIntStateImpl_toString_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapIntStateHeap 42)) =
        some (.str "MutableIntState(value=42)@1002", endSt) := by
  exact ⟨_, rfl⟩

/-- `SnapshotMutableIntStateImpl.mergeRecords`: returns `current` when `current.value == applied.value`,
and `null` when they differ. -/
theorem scDrfSnapshotMutableIntStateImpl_mergeRecords :
    let hEq : JvmHeap ScSnapExt :=
      let (_, j0) := ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
          [("snapshotId", .i64 1), ("value", .i32 5), ("next", .null)])
      let (_, j1) := j0.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
          [("snapshotId", .i64 2), ("value", .i32 9), ("next", .null)])
      let (_, j2) := j1.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
          [("snapshotId", .i64 3), ("value", .i32 9), ("next", .null)])
      j2
    let hNe : JvmHeap ScSnapExt := scSnapSetField hEq 2 "value" (.i32 10)
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 32 SnapshotMutableIntStateImpl_mergeRecords_prog 0
        SnapshotMutableIntStateImpl_mergeRecords_prog
        (scSnapInitState [(0, .null), (1, .heapRef 0), (2, .heapRef 1), (3, .heapRef 2)] {} hEq) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 32 SnapshotMutableIntStateImpl_mergeRecords_prog 0
        SnapshotMutableIntStateImpl_mergeRecords_prog
        (scSnapInitState [(0, .null), (1, .heapRef 0), (2, .heapRef 1), (3, .heapRef 2)] {} hNe) =
        some (.null, endSt)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- All 6 lifted methods of `SnapshotMutableIntStateImpl$IntStateStateRecord`:
`<init>(J, I)`, `getValue()`, `setValue(I)`, `assign(StateRecord)`, `create()`, and `create(J)`. -/
theorem scDrfIntStateStateRecord_allMethods (sid newSid : UInt64) (v v2 : UInt32) :
    let hRec : JvmHeap ScSnapExt :=
      let (_, j0) := ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
          [("snapshotId", .i64 sid), ("value", .i32 v), ("next", .null)])
      let (_, j1) := j0.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableIntStateImpl$IntStateStateRecord"
          [("snapshotId", .i64 newSid), ("value", .i32 v2), ("next", .null)])
      j1
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableIntStateImpl_IntStateStateRecord_init_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 newSid), (3, .i32 v2)] {} hRec) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.i32 v2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableIntStateImpl_IntStateStateRecord_getValue_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_getValue_prog
        (scSnapInitState [(0, .heapRef 0)] {} hRec) = some (.i32 v, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableIntStateImpl_IntStateStateRecord_setValue_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_setValue_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i32 v2)] {} hRec) = some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.i32 v2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableIntStateImpl_IntStateStateRecord_assign_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_assign_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1)] {} hRec) = some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.i32 v2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableIntStateImpl_IntStateStateRecord_create_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_create_prog
        (scSnapInitState [(0, .heapRef 0)] { currentSnapshotId := newSid } hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.i32 v)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableIntStateImpl_IntStateStateRecord_create_1_prog 0
        SnapshotMutableIntStateImpl_IntStateStateRecord_create_1_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 newSid)] {} hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.i32 v)) := by
  refine ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩,
    ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Honest SC-DRF race witness for `IntStateStateRecord.setValue`:
because `IntStateStateRecord.value` is a plain (non-volatile) field, two threads invoking
`IntStateStateRecord_setValue_prog` concurrently WITHOUT holding `SnapshotKt.getLock()` genuinely
trigger `MtStepOutcome.dataRace 1 1 "value"` — demonstrating why `SnapshotMutableIntStateImpl.setIntValue`
MUST synchronize on `SnapshotKt.getLock()`. -/
theorem scDrfIntStateStateRecord_setValue_unsynchronized_races :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 4), (1, 3)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableIntStateImpl_IntStateStateRecord_setValue_prog
            locals := mkThreadLocals [(0, .heapRef 1), (1, .i32 42)]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableIntStateImpl_IntStateStateRecord_setValue_prog
            locals := mkThreadLocals [(0, .heapRef 1), (1, .i32 99)]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0 }
        jvmHeap := scSnapIntStateHeap 10
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .dataRace 1 1 "value" := by
  rfl

/-! ## Part 2: `SnapshotMutableStateImpl` (15 methods + SC-DRF monitor proofs) -/

/-- Shared JVM heap for `SnapshotMutableStateImpl` with monitor lock at `0`,
`StateStateRecord` at `1`, and `SnapshotMutableStateImpl` instance at `2`. -/
def scSnapObjStateHeap (initVal : JvmVal ScSnapExt) (pol : ScSnapExt := .structuralPolicy) :
    JvmHeap ScSnapExt :=
  let h0 : JvmHeap ScSnapExt := {}
  let (_, jh0) := h0.alloc (.instance "androidx/compose/runtime/SynchronizedObject" [])
  let (recAddr, jh1) := jh0.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord" [
      ("snapshotId", .i64 1),
      ("value", initVal),
      ("next", .null),
    ])
  let (_, jh2) := jh1.alloc
    (.instance "androidx/compose/runtime/SnapshotMutableStateImpl" [
      ("policy", .ext pol),
      ("next", .heapRef recAddr),
    ])
  jh2

/-- 2a. `SnapshotMutableStateImpl.setValue`: no-op equality short-circuit via
`policy.equivalent(cur, new) == true` skips monitor acquisition and `notifyWrite`. -/
theorem scDrfSnapshotMutableStateImpl_setValue_noop :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 26)]
        { threads := [{
            id := 0
            pc := 0
            prog := SnapshotMutableStateImpl_setValue_prog
            handlers := SnapshotMutableStateImpl_setValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .str "init")]
            clock := [(0, 1)]
            status := .running
          }]
          heap := { lockAddr := 0 }
          jvmHeap := scSnapObjStateHeap (.str "init")
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.str "init") ∧
      sEnd.heap.writeNotifications = 0 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- 2b. `SnapshotMutableStateImpl.setValue`: two-thread contention on `SnapshotKt.getLock()`
blocks Thread 1 when Thread 0 holds the monitor (mutual exclusion). -/
theorem scDrfSnapshotMutableStateImpl_setValue_contendedBlocks :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 47), (1, 47)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableStateImpl_setValue_prog
            handlers := SnapshotMutableStateImpl_setValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v1")]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableStateImpl_setValue_prog
            handlers := SnapshotMutableStateImpl_setValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v2")]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0 }
        jvmHeap := scSnapObjStateHeap (.str "init")
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .blocked 1 0 := by
  rfl

/-- 2c. `SnapshotMutableStateImpl.setValue`: two-thread interleaved monitor-protected MVCC
copy-on-write mutation completes data-race-free under full `fieldHistory` race tracking:
`overwritableRecord` allocates fresh records `3` (`"v1"`, snapshot 2) and `4` (`"v2"`, snapshot 3)
linked `4 → 3 → 1`, leaving old snapshot record `1` (`"init"`) intact, and releases the monitor. -/
theorem scDrfSnapshotMutableStateImpl_setValue_twoThreadDrf :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 47), (1, 46), (0, 40), (1, 41)]
        { threads := [
            { id := 0
              pc := 0
              prog := SnapshotMutableStateImpl_setValue_prog
              handlers := SnapshotMutableStateImpl_setValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v1")]
              clock := [(0, 1)]
              status := .running },
            { id := 1
              pc := 0
              prog := SnapshotMutableStateImpl_setValue_prog
              handlers := SnapshotMutableStateImpl_setValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v2")]
              clock := [(1, 1)]
              status := .running },
          ]
          heap := { lockAddr := 0 }
          jvmHeap := scSnapObjStateHeap (.str "init")
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.str "init") ∧
      scSnapGetField? sEnd.jvmHeap 3 "value" = some (.str "v1") ∧
      scSnapGetField? sEnd.jvmHeap 4 "value" = some (.str "v2") ∧
      scSnapGetField? sEnd.jvmHeap 4 "next" = some (.heapRef 3) ∧
      sEnd.heap.latestRecordAddr? = some 4 ∧
      sEnd.heap.strWriteLog = ["v1", "v2"] ∧
      sEnd.heap.writeNotifications = 2 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) = some (.returned .unit) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- 2c-neg. Honest JMM read-write race witness for `SnapshotMutableStateImpl.setValue`:
if `overwritableRecord` mutates record `1` in-place (`copyOnWrite := false`) while Thread 1 has
already performed its unlocked pre-lock `getValue()` read on record `1` with no happens-before
edge to Thread 0, `scSnapSyncHook` genuinely detects `MtStepOutcome.dataRace 0 1 "value"`. -/
theorem scDrfSnapshotMutableStateImpl_setValue_inPlace_races :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 47), (1, 46), (0, 40), (1, 41)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableStateImpl_setValue_prog
            handlers := SnapshotMutableStateImpl_setValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v1")]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableStateImpl_setValue_prog
            handlers := SnapshotMutableStateImpl_setValue_handlers
            locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v2")]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0, copyOnWrite := false }
        jvmHeap := scSnapObjStateHeap (.str "init")
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .dataRace 0 1 "value" := by
  rfl

/-- 2d. `SnapshotMutableStateImpl.setValue`: exception inside `overwritableRecord` triggers the
lifted exception handler (`monitorexit` + `athrow`), leaving the monitor released so Thread 1
acquires it, allocates fresh MVCC record `3`, and completes `"v2"` cleanly. -/
theorem scDrfSnapshotMutableStateImpl_setValue_exceptionReleasesMonitor :
    ∃ sEnd,
      Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
        [(0, 63), (1, 87)]
        { threads := [
            { id := 0
              pc := 0
              prog := SnapshotMutableStateImpl_setValue_prog
              handlers := SnapshotMutableStateImpl_setValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v1")]
              clock := [(0, 1)]
              status := .running },
            { id := 1
              pc := 0
              prog := SnapshotMutableStateImpl_setValue_prog
              handlers := SnapshotMutableStateImpl_setValue_handlers
              locals := mkThreadLocals [(0, .heapRef 2), (1, .str "v2")]
              clock := [(1, 1)]
              status := .running },
          ]
          heap := { lockAddr := 0, throwNextOverwritable := true }
          jvmHeap := scSnapObjStateHeap (.str "init")
          volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
          finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .stepped sEnd ∧
      scSnapGetField? sEnd.jvmHeap 1 "value" = some (.str "init") ∧
      scSnapGetField? sEnd.jvmHeap 3 "value" = some (.str "v2") ∧
      sEnd.heap.latestRecordAddr? = some 3 ∧
      sEnd.heap.writeNotifications = 1 ∧
      sEnd.monitors = [] ∧
      (sEnd.findThread? 0).map (fun t => t.status) =
        some (.thrown (.ext (.exObj "java/lang/IllegalStateException" "overwritable-failed"))) ∧
      (sEnd.findThread? 1).map (fun t => t.status) = some (.returned .unit) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `SnapshotMutableStateImpl.<init>`: stores `policy` and initializes record list for both
global and nested snapshots. -/
theorem scDrfSnapshotMutableStateImpl_init (s : String) :
    let h0 : JvmHeap ScSnapExt :=
      ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl"
          [("policy", .null), ("next", .null)]) |>.2
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 55 SnapshotMutableStateImpl_init_prog 0
        SnapshotMutableStateImpl_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .str s), (2, .ext .structuralPolicy)]
          { currentSnapshotId := 9, isGlobalSnapshot := true } h0) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "policy" = some (.ext .structuralPolicy) ∧
      scSnapGetField? endSt.jvmHeap 0 "next" = some (.heapRef 1) ∧
      scSnapGetField? endSt.jvmHeap 1 "value" = some (.str s) ∧
      scSnapGetField? endSt.jvmHeap 1 "next" = some .null) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 65 SnapshotMutableStateImpl_init_prog 0
        SnapshotMutableStateImpl_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .str s), (2, .ext .structuralPolicy)]
          { currentSnapshotId := 9, isGlobalSnapshot := false } h0) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "next" = some (.heapRef 1) ∧
      scSnapGetField? endSt.jvmHeap 1 "next" = some (.heapRef 2) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 1) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.str s)) := by
  constructor <;> (refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl)

/-- `SnapshotMutableStateImpl` accessors, annotations, lambdas, and `<clinit>`. -/
theorem scDrfSnapshotMutableStateImpl_accessorsAndHelpers (s newS : String) :
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableStateImpl_getPolicy_prog 0
        SnapshotMutableStateImpl_getPolicy_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.ext .structuralPolicy, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableStateImpl_getValue_prog 0
        SnapshotMutableStateImpl_getValue_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.str s, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 4 SnapshotMutableStateImpl_getValue_annotations_prog 0
        SnapshotMutableStateImpl_getValue_annotations_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_getFirstStateRecord_prog 0
        SnapshotMutableStateImpl_getFirstStateRecord_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableStateImpl_prependStateRecord_prog 0
        SnapshotMutableStateImpl_prependStateRecord_prog
        (scSnapInitState [(0, .heapRef 2), (1, .heapRef 1)] {} (scSnapObjStateHeap (.str s))) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "next" = some (.heapRef 1)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_component1_prog 0
        SnapshotMutableStateImpl_component1_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.str s, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_component2_prog 0
        SnapshotMutableStateImpl_component2_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.ext (.setterLambda
          "REF_invokeStatic androidx/compose/runtime/SnapshotMutableStateImpl.component2$lambda$0:(Landroidx/compose/runtime/SnapshotMutableStateImpl;Ljava/lang/Object;)Lkotlin/Unit;"
          2), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 30 SnapshotMutableStateImpl_getDebuggerDisplayValue_prog 0
        SnapshotMutableStateImpl_getDebuggerDisplayValue_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str s))) =
        some (.str s, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 4 SnapshotMutableStateImpl_getDebuggerDisplayValue_annotations_prog 0
        SnapshotMutableStateImpl_getDebuggerDisplayValue_annotations_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_component2_lambda_0_prog 0
        SnapshotMutableStateImpl_component2_lambda_0_prog
        (scSnapInitState [(0, .heapRef 2), (1, .str newS)] {} (scSnapObjStateHeap (.str s))) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 1 "value" = some (.str newS)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 4 SnapshotMutableStateImpl_clinit_prog 0
        SnapshotMutableStateImpl_clinit_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt)) := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩,
    ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl⟩⟩

/-- `SnapshotMutableStateImpl.toString` formats `"MutableState(value=<s>)@<hash>"`. -/
theorem scDrfSnapshotMutableStateImpl_toString :
    ∃ endSt,
      Jvm.runJvmResFast scSnapHooks 32 SnapshotMutableStateImpl_toString_prog 0
        SnapshotMutableStateImpl_toString_prog
        (scSnapInitState [(0, .heapRef 2)] {} (scSnapObjStateHeap (.str "hello"))) =
        some (.str "MutableState(value=hello)@2002", endSt) := by
  exact ⟨_, rfl⟩

/-- `SnapshotMutableStateImpl.mergeRecords`: verifies all three policy branches — equivalent
values return `current`, custom `policy.merge` allocates a merged record with `applied`'s
snapshotId, and null merge returns `null`. -/
theorem scDrfSnapshotMutableStateImpl_mergeRecords :
    let mkMergeHeap (pol : ScSnapExt) (vCur vApp : String) : JvmHeap ScSnapExt :=
      let (_, j0) := ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl"
          [("policy", .ext pol), ("next", .null)])
      let (_, j1) := j0.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
          [("snapshotId", .i64 1), ("value", .str "prev"), ("next", .null)])
      let (_, j2) := j1.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
          [("snapshotId", .i64 2), ("value", .str vCur), ("next", .null)])
      let (_, j3) := j2.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
          [("snapshotId", .i64 3), ("value", .str vApp), ("next", .null)])
      j3
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 64 SnapshotMutableStateImpl_mergeRecords_prog 0
        SnapshotMutableStateImpl_mergeRecords_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3)] {}
          (mkMergeHeap .structuralPolicy "same" "same")) =
        some (.heapRef 2, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 80 SnapshotMutableStateImpl_mergeRecords_prog 0
        SnapshotMutableStateImpl_mergeRecords_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3)] {}
          (mkMergeHeap (.customMergePolicy "merged") "a" "b")) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "snapshotId" = some (.i64 3) ∧
      scSnapGetField? endSt.jvmHeap 4 "value" = some (.str "merged")) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 80 SnapshotMutableStateImpl_mergeRecords_prog 0
        SnapshotMutableStateImpl_mergeRecords_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .heapRef 2), (3, .heapRef 3)] {}
          (mkMergeHeap .structuralPolicy "a" "b")) =
        some (.null, endSt)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl⟩⟩

/-- All 8 lifted methods of `SnapshotMutableStateImpl$StateStateRecord`:
`<init>(J, Object)`, `assign(StateRecord)`, `create()`, `create(J)`, `getValue()`, `setValue(Object)`,
bridge `create() : StateRecord`, and bridge `create(J) : StateRecord`. -/
theorem scDrfStateStateRecord_allMethods (sid newSid : UInt64) (s1 s2 : String) :
    let hRec : JvmHeap ScSnapExt :=
      let (_, j0) := ({} : JvmHeap ScSnapExt).alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
          [("snapshotId", .i64 sid), ("value", .str s1), ("next", .null)])
      let (_, j1) := j0.alloc
        (.instance "androidx/compose/runtime/SnapshotMutableStateImpl$StateStateRecord"
          [("snapshotId", .i64 newSid), ("value", .str s2), ("next", .null)])
      j1
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_StateStateRecord_init_prog 0
        SnapshotMutableStateImpl_StateStateRecord_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 newSid), (3, .str s2)] {} hRec) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.str s2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableStateImpl_StateStateRecord_assign_prog 0
        SnapshotMutableStateImpl_StateStateRecord_assign_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1)] {} hRec) = some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.str s2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableStateImpl_StateStateRecord_create_prog 0
        SnapshotMutableStateImpl_StateStateRecord_create_prog
        (scSnapInitState [(0, .heapRef 0)] { currentSnapshotId := newSid } hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.str s1)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotMutableStateImpl_StateStateRecord_create_1_prog 0
        SnapshotMutableStateImpl_StateStateRecord_create_1_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 newSid)] {} hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.str s1)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableStateImpl_StateStateRecord_getValue_prog 0
        SnapshotMutableStateImpl_StateStateRecord_getValue_prog
        (scSnapInitState [(0, .heapRef 0)] {} hRec) = some (.str s1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotMutableStateImpl_StateStateRecord_setValue_prog 0
        SnapshotMutableStateImpl_StateStateRecord_setValue_prog
        (scSnapInitState [(0, .heapRef 0), (1, .str s2)] {} hRec) = some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "value" = some (.str s2)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_StateStateRecord_create_2_prog 0
        SnapshotMutableStateImpl_StateStateRecord_create_2_prog
        (scSnapInitState [(0, .heapRef 0)] { currentSnapshotId := newSid } hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.str s1)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 12 SnapshotMutableStateImpl_StateStateRecord_create_3_prog 0
        SnapshotMutableStateImpl_StateStateRecord_create_3_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 newSid)] {} hRec) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "snapshotId" = some (.i64 newSid) ∧
      scSnapGetField? endSt.jvmHeap 2 "value" = some (.str s1)) := by
  refine ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
    ⟨_, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Honest SC-DRF race witness for `StateStateRecord.setValue`:
two threads invoking `StateStateRecord_setValue_prog` concurrently WITHOUT holding
`SnapshotKt.getLock()` genuinely trigger `MtStepOutcome.dataRace 1 1 "value"`. -/
theorem scDrfStateStateRecord_setValue_unsynchronized_races :
    Jvm.Concurrency.runMtBursts scSnapHooks scSnapSyncHook scSnapThrowHook
      [(0, 4), (1, 3)]
      { threads := [
          { id := 0
            pc := 0
            prog := SnapshotMutableStateImpl_StateStateRecord_setValue_prog
            locals := mkThreadLocals [(0, .heapRef 1), (1, .str "v1")]
            clock := [(0, 1)]
            status := .running },
          { id := 1
            pc := 0
            prog := SnapshotMutableStateImpl_StateStateRecord_setValue_prog
            locals := mkThreadLocals [(0, .heapRef 1), (1, .str "v2")]
            clock := [(1, 1)]
            status := .running },
        ]
        heap := { lockAddr := 0 }
        jvmHeap := scSnapObjStateHeap (.str "init")
        volatileFields := ExternalDeps.KotlinJvmBytecode.volatileFields
        finalFields := ExternalDeps.KotlinJvmBytecode.finalFields } = .dataRace 1 1 "value" := by
  rfl

/-! ## Part 3: `SnapshotIdSet` (20 methods) -/

/-- Build a JVM heap containing `EMPTY` at address `0` and a custom `SnapshotIdSet` at address `1`
(plus optional `belowBound` `long[]` at address `2`). -/
def scSnapIdSetHeap (us ls lb : UInt64) (below? : Option (Array UInt64) := none) :
    JvmHeap ScSnapExt :=
  let (_, j0) := scSnapAllocIdSet {} 0 0 0 .null
  match below? with
  | none =>
    let (_, j1) := scSnapAllocIdSet j0 us ls lb .null
    j1
  | some arr =>
    let (arrAddr, j1) := j0.alloc (.longArray arr)
    let (_, j2) := scSnapAllocIdSet j1 us ls lb (.heapRef arrAddr)
    j2

/-- `SnapshotIdSet.<init>` stores `upperSet`, `lowerSet`, `lowerBound`, and `belowBound`. -/
theorem scDrfSnapshotIdSet_init (us ls lb : UInt64) :
    let h0 : JvmHeap ScSnapExt := scSnapAllocIdSet {} 0 0 0 .null |>.2
    ∃ endSt,
      Jvm.runJvmResFast scSnapHooks 24 SnapshotIdSet_init_prog 0 SnapshotIdSet_init_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 us), (3, .i64 ls), (5, .i64 lb), (7, .null)] {} h0) =
        some (.unit, endSt) ∧
      scSnapGetField? endSt.jvmHeap 0 "upperSet" = some (.i64 us) ∧
      scSnapGetField? endSt.jvmHeap 0 "lowerSet" = some (.i64 ls) ∧
      scSnapGetField? endSt.jvmHeap 0 "lowerBound" = some (.i64 lb) ∧
      scSnapGetField? endSt.jvmHeap 0 "belowBound" = some .null := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- `SnapshotIdSet` field accessors (`access$getBelowBound$p`, `access$getLowerSet$p`,
`access$getLowerBound$p`, `access$getUpperSet$p`, `access$getEMPTY$cp`), `iterator`, and `<clinit>`. -/
theorem scDrfSnapshotIdSet_accessorsIteratorAndClinit (us ls lb : UInt64) :
    let h := scSnapIdSetHeap us ls lb
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotIdSet_access_getBelowBound_p_prog 0
        SnapshotIdSet_access_getBelowBound_p_prog
        (scSnapInitState [(0, .heapRef 1)] { emptySetAddr := 0 } h) = some (.null, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotIdSet_access_getLowerSet_p_prog 0
        SnapshotIdSet_access_getLowerSet_p_prog
        (scSnapInitState [(0, .heapRef 1)] { emptySetAddr := 0 } h) = some (.i64 ls, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotIdSet_access_getLowerBound_p_prog 0
        SnapshotIdSet_access_getLowerBound_p_prog
        (scSnapInitState [(0, .heapRef 1)] { emptySetAddr := 0 } h) = some (.i64 lb, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotIdSet_access_getUpperSet_p_prog 0
        SnapshotIdSet_access_getUpperSet_p_prog
        (scSnapInitState [(0, .heapRef 1)] { emptySetAddr := 0 } h) = some (.i64 us, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 8 SnapshotIdSet_access_getEMPTY_cp_prog 0
        SnapshotIdSet_access_getEMPTY_cp_prog
        (scSnapInitState [] { emptySetAddr := 0 } h) = some (.heapRef 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 16 SnapshotIdSet_iterator_prog 0 SnapshotIdSet_iterator_prog
        (scSnapInitState [(0, .heapRef 1)] { emptySetAddr := 0 } h) =
        some (.ext (.iterOf 2), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 24 SnapshotIdSet_clinit_prog 0 SnapshotIdSet_clinit_prog
        (scSnapInitState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? "androidx/compose/runtime/snapshots/SnapshotIdSet" "EMPTY" =
        some (.heapRef 1)) := by
  refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `SnapshotIdSet.get`: verifies membership queries in `lowerSet`, `upperSet`, above-window,
and sorted `belowBound` array (hit and miss). -/
theorem scDrfSnapshotIdSet_get :
    let h := scSnapIdSetHeap ((1 : UInt64) <<< 6) ((1 : UInt64) <<< 5) 64 (some #[2, 10])
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 69)] {} h) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 70)] {} h) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 134)] {} h) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 250)] {} h) = some (.i32 0, endSt)) ∧
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 10)] {} h) = some (.i32 1, endSt)) ∧
    (∃ endSt, Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_get_prog 0 SnapshotIdSet_get_prog
      (scSnapInitState [(0, .heapRef 2), (1, .i64 7)] {} h) = some (.i32 0, endSt)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- `SnapshotIdSet.set`: verifies insertion into `lowerSet`, `upperSet`, empty-set rebase
(`>= 128`), window slide with eviction, and `belowBound` creation/insertion. -/
theorem scDrfSnapshotIdSet_set :
    let hEmpty := scSnapIdSetHeap 0 0 0
    let hWin := scSnapIdSetHeap ((1 : UInt64) <<< 2) ((1 : UInt64) <<< 1) 64
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_set_prog 0 SnapshotIdSet_set_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 5)] {} hEmpty) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "lowerSet" = some (.i64 ((1 : UInt64) <<< 5))) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_set_prog 0 SnapshotIdSet_set_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 70)] {} hEmpty) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "upperSet" = some (.i64 ((1 : UInt64) <<< 6))) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 160 SnapshotIdSet_set_prog 0 SnapshotIdSet_set_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 200)] {} hEmpty) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "lowerBound" = some (.i64 192) ∧
      scSnapGetField? endSt.jvmHeap 2 "lowerSet" = some (.i64 ((1 : UInt64) <<< 8))) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 220 SnapshotIdSet_set_prog 0 SnapshotIdSet_set_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 200)] {} hWin) =
        some (.heapRef 3, endSt) ∧
      scSnapGetField? endSt.jvmHeap 3 "lowerBound" = some (.i64 128) ∧
      scSnapGetField? endSt.jvmHeap 3 "lowerSet" = some (.i64 ((1 : UInt64) <<< 2)) ∧
      scSnapGetField? endSt.jvmHeap 3 "upperSet" = some (.i64 ((1 : UInt64) <<< 8))) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_set_prog 0 SnapshotIdSet_set_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 10)] {} hWin) =
        some (.heapRef 2, endSt) ∧
      scSnapGetField? endSt.jvmHeap 2 "belowBound" = some (.heapRef 3) ∧
      endSt.jvmHeap.get? 3 = some (.longArray #[10])) := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
    ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `SnapshotIdSet.appendEvictedSets`: zero masks short-circuit; non-zero masks copy `belowBound`
and append evicted bit indices in ascending order. -/
theorem scDrfSnapshotIdSet_appendEvictedSets :
    let h0 : JvmHeap ScSnapExt :=
      let (_, j0) := scSnapAllocIdSet {} 0 0 0 .null
      let (_, j1) := j0.alloc (.longArray #[3])
      j1
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 40 SnapshotIdSet_appendEvictedSets_prog 0
        SnapshotIdSet_appendEvictedSets_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .i64 64), (4, .i64 0),
          (6, .i64 128), (8, .i64 0)] {} h0) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 300 SnapshotIdSet_appendEvictedSets_prog 0
        SnapshotIdSet_appendEvictedSets_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1), (2, .i64 64), (4, .i64 5),
          (6, .i64 128), (8, .i64 2)] {} h0) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.longArray #[3, 64, 66, 129])) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `SnapshotIdSet.clear`: clearing bits in `lowerSet`, `upperSet`, and `belowBound`, collapsing
to `EMPTY` when the final bit is removed. -/
theorem scDrfSnapshotIdSet_clear :
    let hSingleLow := scSnapIdSetHeap 0 ((1 : UInt64) <<< 5) 0
    let hMulti := scSnapIdSetHeap ((1 : UInt64) <<< 3) ((1 : UInt64) <<< 5) 64 (some #[10])
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_clear_prog 0 SnapshotIdSet_clear_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 5)] { emptySetAddr := 0 } hSingleLow) =
        some (.heapRef 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_clear_prog 0 SnapshotIdSet_clear_prog
        (scSnapInitState [(0, .heapRef 2), (1, .i64 131)] { emptySetAddr := 0 } hMulti) =
        some (.heapRef 3, endSt) ∧
      scSnapGetField? endSt.jvmHeap 3 "upperSet" = some (.i64 0) ∧
      scSnapGetField? endSt.jvmHeap 3 "lowerSet" = some (.i64 ((1 : UInt64) <<< 5))) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120 SnapshotIdSet_clear_prog 0 SnapshotIdSet_clear_prog
        (scSnapInitState [(0, .heapRef 2), (1, .i64 10)] { emptySetAddr := 0 } hMulti) =
        some (.heapRef 3, endSt) ∧
      scSnapGetField? endSt.jvmHeap 3 "belowBound" = some .null) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `SnapshotIdSet.andNot`: empty identity, fast bitwise path (same window), and slow path
(different `lowerBound`). -/
theorem scDrfSnapshotIdSet_andNot :
    let h : JvmHeap ScSnapExt :=
      let (_, j0) := scSnapAllocIdSet {} 0 0 0 .null           -- 0: EMPTY
      let (_, j1) := scSnapAllocIdSet j0 0b110 0b1011 0 .null  -- 1: A (lb=0)
      let (_, j2) := scSnapAllocIdSet j1 0b010 0b0011 0 .null  -- 2: B (lb=0)
      let (_, j3) := scSnapAllocIdSet j2 0 0b10 64 .null       -- 3: C (lb=64, id=65)
      j3
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 20 SnapshotIdSet_andNot_prog 0 SnapshotIdSet_andNot_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 0)] { emptySetAddr := 0 } h) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 90 SnapshotIdSet_andNot_prog 0 SnapshotIdSet_andNot_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 2)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b100) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0b1000)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 220 SnapshotIdSet_andNot_prog 0 SnapshotIdSet_andNot_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 3)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b100) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0b1011)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `SnapshotIdSet.and`: empty absorbing element, fast bitwise intersection, and slow cross-window
intersection. -/
theorem scDrfSnapshotIdSet_and :
    let h : JvmHeap ScSnapExt :=
      let (_, j0) := scSnapAllocIdSet {} 0 0 0 .null           -- 0: EMPTY
      let (_, j1) := scSnapAllocIdSet j0 0b110 0b1011 0 .null  -- 1: A (lb=0)
      let (_, j2) := scSnapAllocIdSet j1 0b011 0b0110 0 .null  -- 2: B (lb=0)
      let (_, j3) := scSnapAllocIdSet j2 0 0b10 64 .null       -- 3: C (lb=64, id=65)
      j3
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 20 SnapshotIdSet_and_prog 0 SnapshotIdSet_and_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 0)] { emptySetAddr := 0 } h) =
        some (.heapRef 0, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 100 SnapshotIdSet_and_prog 0 SnapshotIdSet_and_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 2)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b010) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0b0010)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 220 SnapshotIdSet_and_prog 0 SnapshotIdSet_and_prog
        (scSnapInitState [(0, .heapRef 3), (1, .heapRef 1)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b10) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `SnapshotIdSet.or`: empty identity, fast bitwise union, and slow cross-window union. -/
theorem scDrfSnapshotIdSet_or :
    let h : JvmHeap ScSnapExt :=
      let (_, j0) := scSnapAllocIdSet {} 0 0 0 .null           -- 0: EMPTY
      let (_, j1) := scSnapAllocIdSet j0 0b100 0b0001 0 .null  -- 1: A (lb=0)
      let (_, j2) := scSnapAllocIdSet j1 0b010 0b0100 0 .null  -- 2: B (lb=0)
      let (_, j3) := scSnapAllocIdSet j2 0 0b10 64 .null       -- 3: C (lb=64, id=65)
      j3
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 20 SnapshotIdSet_or_prog 0 SnapshotIdSet_or_prog
        (scSnapInitState [(0, .heapRef 0), (1, .heapRef 1)] { emptySetAddr := 0 } h) =
        some (.heapRef 1, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 100 SnapshotIdSet_or_prog 0 SnapshotIdSet_or_prog
        (scSnapInitState [(0, .heapRef 1), (1, .heapRef 2)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b110) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0b0101)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 220 SnapshotIdSet_or_prog 0 SnapshotIdSet_or_prog
        (scSnapInitState [(0, .heapRef 3), (1, .heapRef 1)] { emptySetAddr := 0 } h) =
        some (.heapRef 4, endSt) ∧
      scSnapGetField? endSt.jvmHeap 4 "upperSet" = some (.i64 0b110) ∧
      scSnapGetField? endSt.jvmHeap 4 "lowerSet" = some (.i64 0b0001)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- `SnapshotIdSet.fastFold`, `fastForEach`, and `forEachSetBit` visit every set ID in ascending
order across `belowBound`, `lowerSet`, and `upperSet`. -/
theorem scDrfSnapshotIdSet_foldsAndIteration :
    let h := scSnapIdSetHeap ((1 : UInt64) <<< 1) ((1 : UInt64) <<< 2) 64 (some #[5])
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 260 SnapshotIdSet_fastFold_prog 0 SnapshotIdSet_fastFold_prog
        (scSnapInitState [(0, .heapRef 2), (1, .heapRef 0), (2, .ext .unionIdFn2)]
          { emptySetAddr := 0 } h) =
        some (.heapRef 6, endSt) ∧
      endSt.heap.visitedIds = [5, 66, 129]) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 260 SnapshotIdSet_fastForEach_prog 0
        SnapshotIdSet_fastForEach_prog
        (scSnapInitState [(0, .heapRef 2), (1, .ext .recordIdFn1)]
          { emptySetAddr := 0 } h) =
        some (.unit, endSt) ∧
      endSt.heap.visitedIds = [5, 66, 129]) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 120
        SnapshotIdSet_forEachSetBit_androidx_compose_runtime_runtime_prog 0
        SnapshotIdSet_forEachSetBit_androidx_compose_runtime_runtime_prog
        (scSnapInitState [(0, .heapRef 0), (1, .i64 100), (3, .i64 0b1010), (5, .ext .recordIdFn1)]
          {} h) =
        some (.unit, endSt) ∧
      endSt.heap.visitedIds = [101, 103]) := by
  exact ⟨⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩⟩

/-- `SnapshotIdSet.lowest`: prioritizes `belowBound[0]`, then `lowerSet`, then `upperSet`,
falling back to `default` when empty. -/
theorem scDrfSnapshotIdSet_lowest (defId : UInt64) :
    let hBelow := scSnapIdSetHeap ((1 : UInt64) <<< 1) ((1 : UInt64) <<< 2) 64 (some #[5, 12])
    let hLower := scSnapIdSetHeap ((1 : UInt64) <<< 1) ((1 : UInt64) <<< 3) 64
    let hUpper := scSnapIdSetHeap ((1 : UInt64) <<< 4) 0 64
    let hEmpty := scSnapIdSetHeap 0 0 64
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 30 SnapshotIdSet_lowest_prog 0 SnapshotIdSet_lowest_prog
        (scSnapInitState [(0, .heapRef 2), (1, .i64 defId)] {} hBelow) = some (.i64 5, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 60 SnapshotIdSet_lowest_prog 0 SnapshotIdSet_lowest_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 defId)] {} hLower) = some (.i64 67, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 80 SnapshotIdSet_lowest_prog 0 SnapshotIdSet_lowest_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 defId)] {} hUpper) = some (.i64 132, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmResFast scSnapHooks 60 SnapshotIdSet_lowest_prog 0 SnapshotIdSet_lowest_prog
        (scSnapInitState [(0, .heapRef 1), (1, .i64 defId)] {} hEmpty) = some (.i64 defId, endSt)) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- `SnapshotIdSet.toString` joins all snapshot IDs in ascending order into
`"<Object.toString> [id1, id2, ...]"`. -/
theorem scDrfSnapshotIdSet_toString :
    let h := scSnapIdSetHeap ((1 : UInt64) <<< 1) ((1 : UInt64) <<< 2) 64 (some #[5])
    ∃ endSt,
      Jvm.runJvmResFast scSnapHooks 220 SnapshotIdSet_toString_prog 0 SnapshotIdSet_toString_prog
        (scSnapInitState [(0, .heapRef 2)] {} h) =
        some (.str "SnapshotIdSet@2 [5, 66, 129]", endSt) := by
  exact ⟨_, rfl⟩

end ExternalDeps.KotlinJvmVerification

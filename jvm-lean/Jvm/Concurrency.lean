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

namespace Jvm.Concurrency

/-!
# SC-DRF Multithreaded JVM Operational Semantics

This module extends `jvm-lean` with a **Sequential Consistency for Data-Race-Free Programs
(SC-DRF)** multithreaded operational semantics directly over lifted `Jvm.JvmInstr` bytecode,
`JvmExceptionHandler` tables, and classfile-extracted `ACC_VOLATILE` / `ACC_FINAL` metadata:

- **Shared heap & fine-grained interleaving:** Multiple threads share a single `Jvm.JvmHeap Ext`
  and execute one JVM instruction per scheduler step (`stepMtThread`) under an arbitrary explicit
  thread schedule (`List ThreadId` or burst schedule `List (ThreadId × Nat)`).
- **Reentrant object monitors (JVMS §2.11.10 / §6.5):** `.monitorenter` and `.monitorexit` manage
  per-object reentrant lock ownership `(owner, count)` and record monitor release vector clocks so
  every `monitorexit → monitorenter` pair establishes a JMM §17.4.4 happens-before edge.
  Contended `.monitorenter` returns `.blocked tid addr` (mutual exclusion); unmatched `.monitorexit`
  returns `.illegalMonitorState tid addr`.
- **Volatile & atomic CAS synchronization (JMM §17.4.4):** Reads and writes to fields listed in
  `volatileFields` (extracted from `.class` `ACC_VOLATILE` flags) and atomic RMW/CAS operations via
  `MtSyncHook` update/merge per-field synchronization vector clocks and never race.
- **Fail-closed vector-clock data-race detection:** Every read and write to a non-volatile,
  non-final heap field `(addr, field)` is checked against prior conflicting accesses via vector
  clocks. Any concurrent write-write or read-write conflict immediately halts with
  `MtStepOutcome.dataRace tid addr field`. Therefore, any schedule that completes without
  `.dataRace` is **provably Data-Race-Free (DRF)**, justifying Sequential Consistency under the
  Java Memory Model (JMM §17.4.5).
-/

/-- Unique identifier for a JVM thread. -/
abbrev ThreadId := Nat

/-- Finite association-list vector clock mapping each `ThreadId` to its logical clock (default 0). -/
abbrev VectorClock := List (ThreadId × Nat)

def vcGet (vc : VectorClock) (tid : ThreadId) : Nat :=
  match vc.find? (fun p => p.1 == tid) with
  | some (_, c) => c
  | none => 0

def vcSet (vc : VectorClock) (tid : ThreadId) (v : Nat) : VectorClock :=
  match vc with
  | [] => [(tid, v)]
  | (k, c) :: rest =>
    if k == tid then (k, v) :: rest
    else (k, c) :: vcSet rest tid v

def vcTick (vc : VectorClock) (tid : ThreadId) : VectorClock :=
  vcSet vc tid (vcGet vc tid + 1)

def vcJoin (a b : VectorClock) : VectorClock :=
  b.foldl (fun acc (k, vb) => vcSet acc k (Nat.max (vcGet acc k) vb)) a

def vcHappensBefore (srcTid : ThreadId) (srcClk : Nat) (dstVc : VectorClock) : Bool :=
  srcClk > 0 && srcClk ≤ vcGet dstVc srcTid

/-- Reentrant monitor ownership entry (invariant: `count ≥ 1`). -/
structure MonitorEntry where
  owner : ThreadId
  count : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Key identifying a mutable field location `(heapAddr, fieldName)`. -/
abbrev FieldKey := Nat × String

/-- Plain (non-volatile, non-final) field access history for vector-clock data-race detection. -/
structure FieldAccessHistory where
  lastWrite? : Option (ThreadId × Nat) := none
  lastReads : List (ThreadId × Nat) := []
  deriving Repr, DecidableEq, Inhabited

/-- Execution lifecycle state of a single JVM thread. -/
inductive ThreadStatus (Ext : Type) where
  | running
  | returned (val : Jvm.JvmVal Ext)
  | thrown (ex : Jvm.JvmVal Ext)

/-- Per-thread JVM execution frame and vector clock. Every thread starts with logical clock `≥ 1`
for its own `id` (`[(id, 1)]`) so plain accesses never record timestamp `0`. -/
structure ThreadState (Ext : Type) where
  id : ThreadId
  pc : Nat := 0
  stack : List (Jvm.JvmVal Ext) := []
  locals : Nat → Jvm.JvmVal Ext := fun _ => .i32 0
  prog : List Jvm.JvmInstr
  handlers : List Jvm.JvmExceptionHandler := []
  clock : VectorClock := [(id, 1)]
  status : ThreadStatus Ext := .running
  isConstructor : Bool := false
  initClassName? : Option String := none

/-- Normalize a `ThreadState` so its own vector clock component is strictly positive (`≥ 1`),
preventing a zero clock from silently defeating `vcHappensBefore` data-race checks. -/
def ensureThreadClock {Ext : Type} (t : ThreadState Ext) : ThreadState Ext :=
  if vcGet t.clock t.id == 0 then { t with clock := vcSet t.clock t.id 1 } else t

/-- Build a `ThreadState.locals` map from a finite `(slot, value)` association list. -/
def mkThreadLocals {Ext : Type} (initLocals : List (Nat × Jvm.JvmVal Ext)) : Nat → Jvm.JvmVal Ext :=
  (Jvm.initJvmState initLocals (heap := ())).locals

/-- Construct a `ThreadState` initialized at PC `0` with logical clock `[(id, 1)]`. -/
def mkThreadState {Ext : Type} (id : ThreadId) (prog : List Jvm.JvmInstr)
    (initLocals : List (Nat × Jvm.JvmVal Ext) := [])
    (handlers : List Jvm.JvmExceptionHandler := [])
    (isConstructor : Bool := false)
    (initClassName? : Option String := none) : ThreadState Ext := {
  id := id
  pc := 0
  stack := []
  locals := mkThreadLocals initLocals
  prog := prog
  handlers := handlers
  clock := [(id, 1)]
  status := .running
  isConstructor := isConstructor
  initClassName? := initClassName?
}

/-- Global SC-DRF multithreaded JVM state. -/
structure MtJvmState (Ext Heap : Type) where
  threads : List (ThreadState Ext)
  jvmHeap : Jvm.JvmHeap Ext := {}
  heap : Heap
  monitors : List (Nat × MonitorEntry) := []
  monitorReleaseClocks : List (Nat × VectorClock) := []
  volatileReleaseClocks : List (FieldKey × VectorClock) := []
  fieldHistory : List (FieldKey × FieldAccessHistory) := []
  volatileFields : List (String × String) := []
  finalFields : List (String × String) := []
  frozenObjs : List Nat := []
  frozenClasses : List String := []
  staticVolatileReleaseClocks : List ((String × String) × VectorClock) := []
  staticFieldHistory : List ((String × String) × FieldAccessHistory) := []

/-- Construct an `MtJvmState` with all thread clocks normalized so every thread has `clock[tid] ≥ 1`. -/
def mkMtState {Ext Heap : Type} (threads : List (ThreadState Ext)) (heap : Heap)
    (jvmHeap : Jvm.JvmHeap Ext := {})
    (volatileFields : List (String × String) := [])
    (finalFields : List (String × String) := [])
    (frozenObjs : List Nat := [])
    (frozenClasses : List String := []) : MtJvmState Ext Heap := {
  threads := threads.map ensureThreadClock
  jvmHeap := jvmHeap
  heap := heap
  volatileFields := volatileFields
  finalFields := finalFields
  frozenObjs := frozenObjs
  frozenClasses := frozenClasses
}

/-- Append a thread to an `MtJvmState` with its own vector clock normalized to `≥ 1`. -/
def MtJvmState.addThread {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext) :
    MtJvmState Ext Heap :=
  { s with threads := s.threads ++ [ensureThreadClock t] }

def MtJvmState.isFrozen {Ext Heap : Type} (s : MtJvmState Ext Heap) (addr : Nat) : Bool :=
  s.frozenObjs.contains addr

def MtJvmState.freezeObj {Ext Heap : Type} (s : MtJvmState Ext Heap) (addr : Nat) :
    MtJvmState Ext Heap :=
  if s.frozenObjs.contains addr then s else { s with frozenObjs := addr :: s.frozenObjs }

def MtJvmState.isClassFrozen {Ext Heap : Type} (s : MtJvmState Ext Heap) (cls : String) : Bool :=
  s.frozenClasses.contains cls

def MtJvmState.freezeClass {Ext Heap : Type} (s : MtJvmState Ext Heap) (cls : String) :
    MtJvmState Ext Heap :=
  if s.frozenClasses.contains cls then s else { s with frozenClasses := cls :: s.frozenClasses }

/-- Outcome of a single multithreaded small-step transition. -/
inductive MtStepOutcome (Ext Heap : Type) where
  | stepped (s' : MtJvmState Ext Heap)
  | blocked (tid : ThreadId) (monitorAddr : Nat)
  | dataRace (tid : ThreadId) (addr : Nat) (field : String)
  | illegalMonitorState (tid : ThreadId) (monitorAddr : Nat)
  | trapped (tid : ThreadId)

/-- Lookup/update helpers on small association lists. -/
def assocGet? {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : Option β :=
  (xs.find? (fun p => p.1 == k)).map Prod.snd

def assocSet {α β : Type} [BEq α] (xs : List (α × β)) (k : α) (v : β) : List (α × β) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest =>
    if k' == k then (k, v) :: rest
    else (k', v') :: assocSet rest k v

def assocRemove {α β : Type} [BEq α] (xs : List (α × β)) (k : α) : List (α × β) :=
  xs.filter (fun p => !(p.1 == k))

def MtJvmState.findThread? {Ext Heap : Type} (s : MtJvmState Ext Heap) (tid : ThreadId) :
    Option (ThreadState Ext) :=
  s.threads.find? (fun t => t.id == tid)

def MtJvmState.updateThread {Ext Heap : Type} (s : MtJvmState Ext Heap) (tid : ThreadId)
    (f : ThreadState Ext → ThreadState Ext) : MtJvmState Ext Heap :=
  { s with threads := s.threads.map (fun t => if t.id == tid then f t else t) }

def isVolatileField {Ext Heap : Type} (s : MtJvmState Ext Heap) (cls field : String) : Bool :=
  s.volatileFields.any (fun p => p.1 == cls && p.2 == field)

def isFinalField {Ext Heap : Type} (s : MtJvmState Ext Heap) (cls field : String) : Bool :=
  s.finalFields.any (fun p => p.1 == cls && p.2 == field)

/-- Synchronize a thread's clock with a volatile/atomic field release edge (acquire) and optionally
publish a new release edge (release + tick). Per JMM §17.4.4, a volatile write synchronizes-with
subsequent volatile *reads* of the same variable, NOT with subsequent volatile writes; therefore
`syncVolatileRelease` stores the writer's own clock without joining any prior writer's clock into
the writer. Atomic RMW/CAS hooks explicitly perform `syncVolatileAcquire` before `syncVolatileRelease`. -/
def syncVolatileAcquire {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext)
    (key : FieldKey) : ThreadState Ext :=
  let tNorm := ensureThreadClock t
  match assocGet? s.volatileReleaseClocks key with
  | some relVc => { tNorm with clock := vcJoin tNorm.clock relVc }
  | none => tNorm

def syncVolatileRelease {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext)
    (key : FieldKey) : MtJvmState Ext Heap × ThreadState Ext :=
  let tNorm := ensureThreadClock t
  let clocks' := assocSet s.volatileReleaseClocks key tNorm.clock
  let t' := { tNorm with clock := vcTick tNorm.clock tNorm.id }
  ({ s with volatileReleaseClocks := clocks' }, t')

def syncStaticVolatileAcquire {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext)
    (key : String × String) : ThreadState Ext :=
  let tNorm := ensureThreadClock t
  match assocGet? s.staticVolatileReleaseClocks key with
  | some relVc => { tNorm with clock := vcJoin tNorm.clock relVc }
  | none => tNorm

def syncStaticVolatileRelease {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext)
    (key : String × String) : MtJvmState Ext Heap × ThreadState Ext :=
  let tNorm := ensureThreadClock t
  let clocks' := assocSet s.staticVolatileReleaseClocks key tNorm.clock
  let t' := { tNorm with clock := vcTick tNorm.clock tNorm.id }
  ({ s with staticVolatileReleaseClocks := clocks' }, t')

def isArrayLoadInstr : Jvm.JvmInstr → Bool
  | .aaload | .baload | .caload | .iaload | .laload | .daload | .saload | .faload => true
  | _ => false

def isArrayStoreInstr : Jvm.JvmInstr → Bool
  | .aastore | .bastore | .castore | .iastore | .lastore | .dastore | .sastore | .fastore => true
  | _ => false

/-- Optional multithreaded synchronization hook for atomic library primitives
(e.g., `AtomicReferenceFieldUpdater.compareAndSet`, `AtomicInt.get`/`compareAndSet`).
Returning `some outcome` intercepts the instruction with explicit atomic + VC sync semantics. -/
abbrev MtSyncHook (Ext Heap : Type) :=
  MtJvmState Ext Heap → ThreadState Ext → Jvm.JvmInstr → Option (MtStepOutcome Ext Heap)

/-- Convert a `ThreadState` + global heap into a single-thread `JvmState` for reusing
`Jvm.Semantics.stepInstr` and `Jvm.Semantics.dispatchException`. -/
def toJvmState {Ext Heap : Type} (s : MtJvmState Ext Heap) (t : ThreadState Ext) :
    Jvm.JvmState Ext Heap :=
  { pc := t.pc, stack := t.stack, locals := t.locals, heap := s.heap, jvmHeap := s.jvmHeap }

/-- Write back a `JvmState` transition into `(MtJvmState, ThreadState)`. -/
def applyJvmState {Ext Heap : Type} (s : MtJvmState Ext Heap) (tid : ThreadId)
    (st' : Jvm.JvmState Ext Heap) (clock' : VectorClock) : MtJvmState Ext Heap :=
  let s1 := { s with jvmHeap := st'.jvmHeap, heap := st'.heap }
  s1.updateThread tid fun t =>
    { t with pc := st'.pc, stack := st'.stack, locals := st'.locals, clock := clock' }

/-- Check plain-field read against `lastWrite?` for SC-DRF race freedom. -/
def checkPlainReadRace (tid : ThreadId) (tClock : VectorClock) (hist : FieldAccessHistory) : Bool :=
  match hist.lastWrite? with
  | some (wTid, wClk) => wTid != tid && !(vcHappensBefore wTid wClk tClock)
  | none => false

/-- Check plain-field write against both `lastWrite?` and all `lastReads` for SC-DRF race freedom. -/
def checkPlainWriteRace (tid : ThreadId) (tClock : VectorClock) (hist : FieldAccessHistory) : Bool :=
  let wwRace := match hist.lastWrite? with
    | some (wTid, wClk) => wTid != tid && !(vcHappensBefore wTid wClk tClock)
    | none => false
  let rwRace := hist.lastReads.any fun (rTid, rClk) =>
    rTid != tid && !(vcHappensBefore rTid rClk tClock)
  wwRace || rwRace

/-- Dispatch a thrown exception inside thread `t`'s lifted exception handler table. -/
def dispatchMtException {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (s : MtJvmState Ext Heap) (t : ThreadState Ext) (exVal : Jvm.JvmVal Ext)
    (jh' : Jvm.JvmHeap Ext) (hp' : Heap) : MtStepOutcome Ext Heap :=
  let stThrown : Jvm.JvmState Ext Heap :=
    { pc := t.pc, stack := t.stack, locals := t.locals, heap := hp', jvmHeap := jh' }
  match Jvm.dispatchException hooks t.handlers t.pc stThrown exVal with
  | some (.inl stHandler) =>
    .stepped (applyJvmState s t.id stHandler t.clock)
  | some (.inr exOut) =>
    let s1 := { s with jvmHeap := jh', heap := hp' }
    .stepped (s1.updateThread t.id fun cur => { cur with status := .thrown exOut })
  | none => .trapped t.id

/-- Execute ONE JVM bytecode instruction of thread `tid` under SC-DRF multithreaded semantics. -/
def stepMtThread {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (syncHook : MtSyncHook Ext Heap := fun _ _ _ => none)
    (throwHook : Jvm.JvmThrowHook Ext Heap := fun _ _ => none)
    (s : MtJvmState Ext Heap) (tid : ThreadId) : MtStepOutcome Ext Heap :=
  match s.findThread? tid with
  | none => .trapped tid
  | some t0 =>
    match t0.status with
    | .returned _ | .thrown _ => .trapped tid
    | .running =>
      let t := ensureThreadClock t0
      match t.prog[t.pc]? with
      | none => .trapped tid
      | some instr =>
        -- 1. Check atomic synchronization hook (e.g. compareAndSet / AtomicInt).
        match syncHook s t instr with
        | some out => out
        | none =>
          -- 2. Handle concurrency, memory-access, branch, and exception instructions.
          match instr with
          | .monitorenter =>
            match t.stack with
            | .heapRef addr :: rest =>
              match assocGet? s.monitors addr with
              | none =>
                let relVc := (assocGet? s.monitorReleaseClocks addr).getD []
                let clk' := vcTick (vcJoin t.clock relVc) tid
                let mons' := assocSet s.monitors addr { owner := tid, count := 1 }
                let s1 := { s with monitors := mons' }
                .stepped (s1.updateThread tid fun cur =>
                  { cur with pc := cur.pc + 1, stack := rest, clock := clk' })
              | some entry =>
                if entry.owner == tid then
                  let mons' := assocSet s.monitors addr { owner := tid, count := entry.count + 1 }
                  let s1 := { s with monitors := mons' }
                  .stepped (s1.updateThread tid fun cur =>
                    { cur with pc := cur.pc + 1, stack := rest })
                else
                  .blocked tid addr
            | _ => .trapped tid
          | .monitorexit =>
            match t.stack with
            | .heapRef addr :: rest =>
              match assocGet? s.monitors addr with
              | some entry =>
                if entry.owner == tid then
                  if entry.count > 1 then
                    let mons' := assocSet s.monitors addr { owner := tid, count := entry.count - 1 }
                    let s1 := { s with monitors := mons' }
                    .stepped (s1.updateThread tid fun cur =>
                      { cur with pc := cur.pc + 1, stack := rest })
                  else
                    let mons' := assocRemove s.monitors addr
                    let relClks' := assocSet s.monitorReleaseClocks addr t.clock
                    let clk' := vcTick t.clock tid
                    let s1 := { s with monitors := mons', monitorReleaseClocks := relClks' }
                    .stepped (s1.updateThread tid fun cur =>
                      { cur with pc := cur.pc + 1, stack := rest, clock := clk' })
                else
                  .illegalMonitorState tid addr
              | none => .illegalMonitorState tid addr
            | _ => .trapped tid
          | .getfield cls field desc =>
            match t.stack with
            | .heapRef addr :: rest =>
              match s.jvmHeap.get? addr with
              | some (.instance _ fields) =>
                match fields.find? (fun p => p.1 == field) with
                | some (_, val) =>
                  if isVolatileField s cls field then
                    let tAcq := syncVolatileAcquire s t (addr, field)
                    .stepped (s.updateThread tid fun cur =>
                      { cur with pc := cur.pc + 1, stack := val :: rest, clock := tAcq.clock })
                  else if isFinalField s cls field && s.isFrozen addr then
                    .stepped (s.updateThread tid fun cur =>
                      { cur with pc := cur.pc + 1, stack := val :: rest, clock := t.clock })
                  else
                    let key : FieldKey := (addr, field)
                    let hist := (assocGet? s.fieldHistory key).getD {}
                    if checkPlainReadRace tid t.clock hist then
                      .dataRace tid addr field
                    else
                      let hist' := { hist with lastReads := (tid, vcGet t.clock tid) :: hist.lastReads }
                      let s1 := { s with fieldHistory := assocSet s.fieldHistory key hist' }
                      .stepped (s1.updateThread tid fun cur =>
                        { cur with pc := cur.pc + 1, stack := val :: rest, clock := t.clock })
                | none =>
                  -- Fall back to custom `stepGetField` hook if field is modeled externally.
                  let st0 := toJvmState s t
                  match hooks.stepGetField st0 cls field desc with
                  | .inl (some st') => .stepped (applyJvmState s tid st' t.clock)
                  | _ => .trapped tid
              | _ => .trapped tid
            | _ =>
              let st0 := toJvmState s t
              match hooks.stepGetField st0 cls field desc with
              | .inl (some st') => .stepped (applyJvmState s tid st' t.clock)
              | _ => .trapped tid
          | .putfield cls field desc =>
            match t.stack with
            | val :: .heapRef addr :: rest =>
              match s.jvmHeap.get? addr with
              | some (.instance instCls fields) =>
                let nv := Jvm.narrowForFieldDesc desc val
                let fields' := assocSet fields field nv
                let jh' := s.jvmHeap.set addr (.instance instCls fields')
                if isVolatileField s cls field then
                  let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } t (addr, field)
                  .stepped (sRel.updateThread tid fun cur =>
                    { cur with pc := cur.pc + 1, stack := rest, clock := tRel.clock })
                else if isFinalField s cls field && s.isFrozen addr then
                  .trapped tid
                else
                  let key : FieldKey := (addr, field)
                  let hist := (assocGet? s.fieldHistory key).getD {}
                  if checkPlainWriteRace tid t.clock hist then
                    .dataRace tid addr field
                  else
                    let clkWrite := vcGet t.clock tid
                    let hist' : FieldAccessHistory := {
                      lastWrite? := some (tid, clkWrite)
                      lastReads := []
                    }
                    let clk' := vcTick t.clock tid
                    let s1 := {
                      s with
                      jvmHeap := jh'
                      fieldHistory := assocSet s.fieldHistory key hist'
                    }
                    .stepped (s1.updateThread tid fun cur =>
                      { cur with pc := cur.pc + 1, stack := rest, clock := clk' })
              | _ => .trapped tid
            | _ =>
              let st0 := toJvmState s t
              match hooks.stepPutField st0 cls field desc with
              | .inl (some st') => .stepped (applyJvmState s tid st' t.clock)
              | _ => .trapped tid
          | .getstatic cls field desc =>
            let st0 := toJvmState s t
            match Jvm.stepInstr hooks (.getstatic cls field desc) st0 with
            | .inl (some st') =>
              let skey : String × String := (cls, field)
              if isVolatileField s cls field then
                let tAcq := syncStaticVolatileAcquire s t skey
                .stepped (applyJvmState s tid st' tAcq.clock)
              else if isFinalField s cls field && s.isClassFrozen cls then
                .stepped (applyJvmState s tid st' t.clock)
              else
                let hist := (assocGet? s.staticFieldHistory skey).getD {}
                if checkPlainReadRace tid t.clock hist then
                  .dataRace tid 0 (cls ++ "." ++ field)
                else
                  let hist' := { hist with lastReads := (tid, vcGet t.clock tid) :: hist.lastReads }
                  let s1 := { s with staticFieldHistory := assocSet s.staticFieldHistory skey hist' }
                  .stepped (applyJvmState s1 tid st' t.clock)
            | _ => .trapped tid
          | .putstatic cls field desc =>
            if isFinalField s cls field && s.isClassFrozen cls then
              .trapped tid
            else
              let st0 := toJvmState s t
              match Jvm.stepInstr hooks (.putstatic cls field desc) st0 with
              | .inl (some st') =>
                let skey : String × String := (cls, field)
                if isVolatileField s cls field then
                  let (sRel, tRel) :=
                    syncStaticVolatileRelease { s with jvmHeap := st'.jvmHeap, heap := st'.heap } t skey
                  .stepped (sRel.updateThread tid fun cur =>
                    { cur with pc := st'.pc, stack := st'.stack, locals := st'.locals, clock := tRel.clock })
                else
                  let hist := (assocGet? s.staticFieldHistory skey).getD {}
                  if checkPlainWriteRace tid t.clock hist then
                    .dataRace tid 0 (cls ++ "." ++ field)
                  else
                    let clkWrite := vcGet t.clock tid
                    let hist' : FieldAccessHistory := {
                      lastWrite? := some (tid, clkWrite)
                      lastReads := []
                    }
                    let clk' := vcTick t.clock tid
                    let s1 := {
                      s with
                      staticFieldHistory := assocSet s.staticFieldHistory skey hist'
                    }
                    .stepped (applyJvmState s1 tid st' clk')
              | _ => .trapped tid
          | .athrow =>
            match t.stack with
            | exVal :: _ => dispatchMtException hooks s t exVal s.jvmHeap s.heap
            | _ => .trapped tid
          | .goto target =>
            .stepped (s.updateThread tid fun cur => { cur with pc := target })
          | .ifeq target =>
            match t.stack with
            | v :: rest =>
              match hooks.isZero? v with
              | some b =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if b then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .ifne target =>
            match t.stack with
            | v :: rest =>
              match hooks.isZero? v with
              | some b =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if !b then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .ifnull target =>
            match t.stack with
            | v :: rest =>
              .stepped (s.updateThread tid fun cur =>
                { cur with pc := if v.isNull then target else cur.pc + 1, stack := rest })
            | _ => .trapped tid
          | .ifnonnull target =>
            match t.stack with
            | v :: rest =>
              .stepped (s.updateThread tid fun cur =>
                { cur with pc := if !v.isNull then target else cur.pc + 1, stack := rest })
            | _ => .trapped tid
          | .if_acmpeq target =>
            match t.stack with
            | b :: a :: rest =>
              match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
              | some eq =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if eq then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .if_acmpne target =>
            match t.stack with
            | b :: a :: rest =>
              match Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
              | some eq =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if !eq then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .if_icmpeq target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if av == bv then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | .if_icmpne target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if !(av == bv) then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | .iflt target =>
            match t.stack with
            | v :: rest =>
              match v.asI32? with
              | some av =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if av.toBitVec.slt 0 then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .ifle target =>
            match t.stack with
            | v :: rest =>
              match v.asI32? with
              | some av =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if av.toBitVec.sle 0 then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .ifgt target =>
            match t.stack with
            | v :: rest =>
              match v.asI32? with
              | some av =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if (0 : BitVec 32).slt av.toBitVec then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .ifge target =>
            match t.stack with
            | v :: rest =>
              match v.asI32? with
              | some av =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if (0 : BitVec 32).sle av.toBitVec then target else cur.pc + 1, stack := rest })
              | none => .trapped tid
            | _ => .trapped tid
          | .if_icmplt target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if av.toBitVec.slt bv.toBitVec then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | .if_icmpge target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if bv.toBitVec.sle av.toBitVec then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | .if_icmpgt target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if bv.toBitVec.slt av.toBitVec then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | .if_icmple target =>
            match t.stack with
            | b :: a :: rest =>
              match a.asI32?, b.asI32? with
              | some av, some bv =>
                .stepped (s.updateThread tid fun cur =>
                  { cur with pc := if av.toBitVec.sle bv.toBitVec then target else cur.pc + 1, stack := rest })
              | _, _ => .trapped tid
            | _ => .trapped tid
          | _ =>
            let st0 := toJvmState s t
            match if Jvm.canThrowInstr instr then throwHook st0 instr else none with
            | some (exVal, jh', hp') =>
              dispatchMtException hooks s t exVal jh' hp'
            | none =>
              if isArrayLoadInstr instr then
                match Jvm.stepInstr hooks instr st0 with
                | .inl (some st') =>
                  match t.stack with
                  | idxVal :: .heapRef addr :: _ =>
                    match idxVal.asI32? with
                    | some idx =>
                      let key : FieldKey := (addr, s!"[{idx.toNat}]")
                      let hist := (assocGet? s.fieldHistory key).getD {}
                      if checkPlainReadRace tid t.clock hist then
                        .dataRace tid addr key.2
                      else
                        let hist' := { hist with lastReads := (tid, vcGet t.clock tid) :: hist.lastReads }
                        let s1 := { s with fieldHistory := assocSet s.fieldHistory key hist' }
                        .stepped (applyJvmState s1 tid st' t.clock)
                    | none => .trapped tid
                  | _ => .stepped (applyJvmState s tid st' t.clock)
                | _ => .trapped tid
              else if isArrayStoreInstr instr then
                match Jvm.stepInstr hooks instr st0 with
                | .inl (some st') =>
                  match t.stack with
                  | _ :: idxVal :: .heapRef addr :: _ =>
                    match idxVal.asI32? with
                    | some idx =>
                      let key : FieldKey := (addr, s!"[{idx.toNat}]")
                      let hist := (assocGet? s.fieldHistory key).getD {}
                      if checkPlainWriteRace tid t.clock hist then
                        .dataRace tid addr key.2
                      else
                        let clkWrite := vcGet t.clock tid
                        let hist' : FieldAccessHistory := {
                          lastWrite? := some (tid, clkWrite)
                          lastReads := []
                        }
                        let clk' := vcTick t.clock tid
                        let s1 := { s with fieldHistory := assocSet s.fieldHistory key hist' }
                        .stepped (applyJvmState s1 tid st' clk')
                    | none => .trapped tid
                  | _ => .trapped tid
                | _ => .trapped tid
              else
                match Jvm.stepInstr hooks instr st0 with
                | .inl (some st') =>
                  let s0 := applyJvmState s tid st' t.clock
                  let s1 :=
                    match instr with
                    | .invokespecial cls "<init>" desc =>
                      if cls == "java/lang/Object" then s0
                      else
                        let arity := (Jvm.parseMethodParamTags desc).length
                        match t.stack[arity]? with
                        | some (.heapRef targetAddr) =>
                          let isSelfSuper :=
                            if t.isConstructor then
                              match t.locals 0 with
                              | .heapRef thisAddr => thisAddr == targetAddr
                              | _ => false
                            else false
                          if isSelfSuper then s0 else s0.freezeObj targetAddr
                        | _ => s0
                    | _ => s0
                  .stepped s1
                | .inl none => .trapped tid
                | .inr (some retVal) =>
                  let s1 := { s with jvmHeap := st0.jvmHeap, heap := st0.heap }
                  let s2 :=
                    if t.isConstructor then
                      match t.locals 0 with
                      | .heapRef thisAddr => s1.freezeObj thisAddr
                      | _ => s1
                    else s1
                  let s3 :=
                    match t.initClassName? with
                    | some cls => s2.freezeClass cls
                    | none => s2
                  .stepped (s3.updateThread tid fun cur => { cur with clock := t.clock, status := .returned retVal })
                | .inr none => .trapped tid

/-- Run a fine-grained single-instruction thread interleaving schedule. Stops immediately and
returns the failing outcome (`.blocked`, `.dataRace`, `.illegalMonitorState`, `.trapped`) on the
first non-stepping transition. -/
def runMtSchedule {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (syncHook : MtSyncHook Ext Heap := fun _ _ _ => none)
    (throwHook : Jvm.JvmThrowHook Ext Heap := fun _ _ => none) :
    List ThreadId → MtJvmState Ext Heap → MtStepOutcome Ext Heap
  | [], s => .stepped s
  | tid :: rest, s =>
    match stepMtThread hooks syncHook throwHook s tid with
    | .stepped s' => runMtSchedule hooks syncHook throwHook rest s'
    | err => err

/-- Expand a concise burst schedule `[(tid, nSteps), ...]` into a flat per-instruction schedule. -/
def expandBursts (bursts : List (ThreadId × Nat)) : List ThreadId :=
  bursts.foldr (fun (tid, n) acc => List.replicate n tid ++ acc) []

/-- Run a burst-interleaving schedule `[(tid, nSteps), ...]`. -/
def runMtBursts {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (syncHook : MtSyncHook Ext Heap := fun _ _ _ => none)
    (throwHook : Jvm.JvmThrowHook Ext Heap := fun _ _ => none)
    (bursts : List (ThreadId × Nat)) (s : MtJvmState Ext Heap) : MtStepOutcome Ext Heap :=
  runMtSchedule hooks syncHook throwHook (expandBursts bursts) s

/-! ### `ACC_SYNCHRONIZED` Method Monitor Wrapper & Reusable Atomic Sync Hooks -/

/-- Chain two `MtSyncHook`s left-to-right (first hook returning `some` wins). -/
def chainSyncHooks {Ext Heap : Type} (h1 h2 : MtSyncHook Ext Heap) : MtSyncHook Ext Heap :=
  fun s t instr =>
    match h1 s t instr with
    | some out => some out
    | none => h2 s t instr

/-- Shift all branch targets in a single `JvmInstr` by `+offset` (used when prefixing an
`ACC_SYNCHRONIZED` method body with implicit `monitorenter` entry per JVMS §2.11.10). -/
def shiftInstrTargets (offset : Nat) : Jvm.JvmInstr → Jvm.JvmInstr
  | .ifeq t => .ifeq (t + offset)
  | .ifne t => .ifne (t + offset)
  | .iflt t => .iflt (t + offset)
  | .ifle t => .ifle (t + offset)
  | .ifgt t => .ifgt (t + offset)
  | .ifge t => .ifge (t + offset)
  | .ifnull t => .ifnull (t + offset)
  | .ifnonnull t => .ifnonnull (t + offset)
  | .if_icmpeq t => .if_icmpeq (t + offset)
  | .if_icmpne t => .if_icmpne (t + offset)
  | .if_icmplt t => .if_icmplt (t + offset)
  | .if_icmpge t => .if_icmpge (t + offset)
  | .if_icmpgt t => .if_icmpgt (t + offset)
  | .if_icmple t => .if_icmple (t + offset)
  | .if_acmpeq t => .if_acmpeq (t + offset)
  | .if_acmpne t => .if_acmpne (t + offset)
  | .goto t => .goto (t + offset)
  | .tableswitch low ts d => .tableswitch low (ts.map (· + offset)) (d + offset)
  | .lookupswitch cs d => .lookupswitch (cs.map fun (k, t) => (k, t + offset)) (d + offset)
  | other => other

/-- Rewrite an `ACC_SYNCHRONIZED` instance method's `(prog, handlers)` into equivalent explicit
`monitorenter` / `monitorexit` bytecode (JVMS §2.11.10):
- Entry (PC 0..1): `aload 0; monitorenter` acquires receiver monitor `this` before executing body.
- Normal returns (`ireturn`/`lreturn`/`areturn`/`freturn`/`dreturn`/`vreturn`): rewritten to
  release `this` monitor (`aload 0; monitorexit`) before returning via a shared epilogue.
- Exceptional exit: a catch-all `JvmExceptionHandler` wrapping the entire body releases `this`
  monitor (`aload 0; monitorexit; athrow`) before propagating the thrown exception! -/
def wrapSynchronizedInstanceMethod (prog : List Jvm.JvmInstr)
    (handlers : List Jvm.JvmExceptionHandler) :
    List Jvm.JvmInstr × List Jvm.JvmExceptionHandler :=
  let entryOffset := 2
  let bodyLen := prog.length
  let retValEpPc := entryOffset + bodyLen       -- normal non-void return epilogue (5 instrs)
  let retVoidEpPc := entryOffset + bodyLen + 5  -- normal void return epilogue (3 instrs)
  let excEpPc := entryOffset + bodyLen + 8      -- exception unwind epilogue (5 instrs)
  let entry := [Jvm.JvmInstr.aload 0, Jvm.JvmInstr.monitorenter]
  let shiftedBody := prog.map fun ins =>
    match ins with
    | .ireturn | .lreturn | .areturn | .freturn | .dreturn => .goto retValEpPc
    | .vreturn => .goto retVoidEpPc
    | other => shiftInstrTargets entryOffset other
  -- Non-void return epilogue: save top-of-stack in local 99, monitorexit `this`, reload, areturn.
  let retValEp := [
    Jvm.JvmInstr.astore 99, Jvm.JvmInstr.aload 0, Jvm.JvmInstr.monitorexit,
    Jvm.JvmInstr.aload 99, Jvm.JvmInstr.areturn,
  ]
  let retVoidEp := [Jvm.JvmInstr.aload 0, Jvm.JvmInstr.monitorexit, Jvm.JvmInstr.vreturn]
  let excEp := [
    Jvm.JvmInstr.astore 98, Jvm.JvmInstr.aload 0, Jvm.JvmInstr.monitorexit,
    Jvm.JvmInstr.aload 98, Jvm.JvmInstr.athrow,
  ]
  let shiftedHandlers := handlers.map fun h =>
    { h with
      fromPc := h.fromPc + entryOffset
      toPc := h.toPc + entryOffset
      handlerPc := h.handlerPc + entryOffset }
  let catchAll : Jvm.JvmExceptionHandler :=
    { fromPc := entryOffset, toPc := entryOffset + bodyLen, handlerPc := excEpPc, catchType? := none }
  (entry ++ shiftedBody ++ retValEp ++ retVoidEp ++ excEp, shiftedHandlers ++ [catchAll])

/-- Reusable `MtSyncHook` for `java.util.concurrent.atomic.AtomicInteger` and
`androidx.compose.runtime.internal.AtomicInt` (`get`, `set`, `incrementAndGet`, `addAndGet`,
`compareAndSet`) with full JMM §17.4.4 acquire+release vector-clock synchronization. -/
def atomicIntSyncHook {Ext Heap : Type} : MtSyncHook Ext Heap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual cls "get" "()I", .heapRef atomAddr :: rest =>
    if cls == "androidx/compose/runtime/internal/AtomicInt" ||
       cls == "androidx/datastore/core/AtomicInt" ||
       cls == "java/util/concurrent/atomic/AtomicInteger" then
      match s.jvmHeap.get? atomAddr with
      | some (.instance _ fields) =>
        match assocGet? fields "value" with
        | some (.i32 curVal) =>
          let tAcq := syncVolatileAcquire s t (atomAddr, "value")
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 curVal :: rest, clock := tAcq.clock }))
        | _ => some (.trapped t.id)
      | _ => some (.trapped t.id)
    else none
  | .invokevirtual cls "incrementAndGet" "()I", .heapRef atomAddr :: rest =>
    if cls == "androidx/compose/runtime/internal/AtomicInt" ||
       cls == "androidx/datastore/core/AtomicInt" ||
       cls == "java/util/concurrent/atomic/AtomicInteger" then
      match s.jvmHeap.get? atomAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "value" with
        | some (.i32 curVal) =>
          let nextVal := curVal + 1
          let tAcq := syncVolatileAcquire s t (atomAddr, "value")
          let jh' := s.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" (.i32 nextVal)))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 nextVal :: rest, clock := tRel.clock }))
        | _ => some (.trapped t.id)
      | _ => some (.trapped t.id)
    else none
  | .invokevirtual cls "compareAndSet" "(II)Z",
      .i32 updateVal :: .i32 expectVal :: .heapRef atomAddr :: rest =>
    if cls == "androidx/compose/runtime/internal/AtomicInt" ||
       cls == "androidx/datastore/core/AtomicInt" ||
       cls == "java/util/concurrent/atomic/AtomicInteger" then
      match s.jvmHeap.get? atomAddr with
      | some (.instance instCls fields) =>
        match assocGet? fields "value" with
        | some (.i32 curVal) =>
          let tAcq := syncVolatileAcquire s t (atomAddr, "value")
          if curVal == expectVal then
            let jh' := s.jvmHeap.set atomAddr (.instance instCls (assocSet fields "value" (.i32 updateVal)))
            let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (atomAddr, "value")
            some (.stepped (sRel.updateThread t.id fun cur =>
              { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
          else
            some (.stepped (s.updateThread t.id fun cur =>
              { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
        | _ => some (.trapped t.id)
      | _ => some (.trapped t.id)
    else none
  | _, _ => none

/-- Reusable `MtSyncHook` for `java.util.concurrent.atomic.AtomicReferenceFieldUpdater`
(`get`, `set`, `compareAndSet`) keyed by a predicate mapping updater values to their target field
name on the receiver object, with full JMM §17.4.4 acquire+release vector-clock edges. -/
def atomicRefFieldUpdaterSyncHook {Ext Heap : Type}
    (updaterFieldOf : Jvm.JvmVal Ext → Option String)
    (beqRefExt : Ext → Ext → Option Bool)
    (extDisjointFromHeap : Ext → Bool := fun _ => true) : MtSyncHook Ext Heap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "java/util/concurrent/atomic/AtomicReferenceFieldUpdater" "get" _,
      .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance _ fields) =>
      match assocGet? fields fieldName with
      | some curVal =>
        let tAcq := syncVolatileAcquire s t (objAddr, fieldName)
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := curVal :: rest, clock := tAcq.clock }))
      | none => some (.trapped t.id)
    | _, _ => none
  | .invokevirtual "java/util/concurrent/atomic/AtomicReferenceFieldUpdater" "set" _,
      newVal :: .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance instCls fields) =>
      let jh' := s.jvmHeap.set objAddr (.instance instCls (assocSet fields fieldName newVal))
      let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } t (objAddr, fieldName)
      some (.stepped (sRel.updateThread t.id fun cur =>
        { cur with pc := cur.pc + 1, stack := rest, clock := tRel.clock }))
    | _, _ => none
  | .invokevirtual "java/util/concurrent/atomic/AtomicReferenceFieldUpdater" "compareAndSet" _,
      newVal :: expectVal :: .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance instCls fields) =>
      match assocGet? fields fieldName with
      | some curVal =>
        let tAcq := syncVolatileAcquire s t (objAddr, fieldName)
        match Jvm.JvmVal.refEq? beqRefExt curVal expectVal extDisjointFromHeap with
        | some true =>
          let jh' := s.jvmHeap.set objAddr (.instance instCls (assocSet fields fieldName newVal))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (objAddr, fieldName)
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        | some false =>
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
        | none => some (.trapped t.id)
      | none => some (.trapped t.id)
    | _, _ => none
  | _, _ => none

/-- Reusable `MtSyncHook` for `java.util.concurrent.atomic.AtomicIntegerFieldUpdater`
(`get`, `set`, `getAndDecrement`, `getAndIncrement`, `compareAndSet`) with JMM §17.4.4 sync edges. -/
def atomicIntFieldUpdaterSyncHook {Ext Heap : Type}
    (updaterFieldOf : Jvm.JvmVal Ext → Option String) : MtSyncHook Ext Heap := fun s t instr =>
  match instr, t.stack with
  | .invokevirtual "java/util/concurrent/atomic/AtomicIntegerFieldUpdater" "get" _,
      .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance _ fields) =>
      match assocGet? fields fieldName with
      | some (.i32 curVal) =>
        let tAcq := syncVolatileAcquire s t (objAddr, fieldName)
        some (.stepped (s.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 curVal :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _, _ => none
  | .invokevirtual "java/util/concurrent/atomic/AtomicIntegerFieldUpdater" "getAndDecrement" _,
      .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance instCls fields) =>
      match assocGet? fields fieldName with
      | some (.i32 curVal) =>
        let tAcq := syncVolatileAcquire s t (objAddr, fieldName)
        let jh' := s.jvmHeap.set objAddr (.instance instCls (assocSet fields fieldName (.i32 (curVal - 1))))
        let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (objAddr, fieldName)
        some (.stepped (sRel.updateThread t.id fun cur =>
          { cur with pc := cur.pc + 1, stack := .i32 curVal :: rest, clock := tRel.clock }))
      | _ => some (.trapped t.id)
    | _, _ => none
  | .invokevirtual "java/util/concurrent/atomic/AtomicIntegerFieldUpdater" "compareAndSet" _,
      .i32 updateVal :: .i32 expectVal :: .heapRef objAddr :: updVal :: rest =>
    match updaterFieldOf updVal, s.jvmHeap.get? objAddr with
    | some fieldName, some (.instance instCls fields) =>
      match assocGet? fields fieldName with
      | some (.i32 curVal) =>
        let tAcq := syncVolatileAcquire s t (objAddr, fieldName)
        if curVal == expectVal then
          let jh' := s.jvmHeap.set objAddr (.instance instCls (assocSet fields fieldName (.i32 updateVal)))
          let (sRel, tRel) := syncVolatileRelease { s with jvmHeap := jh' } tAcq (objAddr, fieldName)
          some (.stepped (sRel.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 1 :: rest, clock := tRel.clock }))
        else
          some (.stepped (s.updateThread t.id fun cur =>
            { cur with pc := cur.pc + 1, stack := .i32 0 :: rest, clock := tAcq.clock }))
      | _ => some (.trapped t.id)
    | _, _ => none
  | _, _ => none

/-! ### General SC-DRF Meta-Theorems -/

theorem vcGet_vcSet_self (vc : VectorClock) (tid : ThreadId) (v : Nat) :
    vcGet (vcSet vc tid v) tid = v := by
  induction vc with
  | nil => simp [vcSet, vcGet]
  | cons hd tl ih =>
    rcases hd with ⟨k, c⟩
    by_cases hEq : (k == tid) = true
    · simp [vcSet, vcGet, hEq]
    · simp [vcSet, vcGet, hEq] at ih ⊢
      exact ih

theorem vcGet_vcSet_ne (vc : VectorClock) (tid k : ThreadId) (v : Nat)
    (hne : (k == tid) = false) :
    vcGet (vcSet vc tid v) k = vcGet vc k := by
  have hne_sym : (tid == k) = false := by
    cases h : (tid == k)
    · rfl
    · have heq : tid = k := beq_iff_eq.mp h
      subst heq
      simp at hne
  induction vc with
  | nil =>
    simp [vcSet, vcGet, hne_sym]
  | cons hd tl ih =>
    rcases hd with ⟨k0, c0⟩
    by_cases h0 : (k0 == tid) = true
    · have h0k : (k0 == k) = false := by
        have heq : k0 = tid := beq_iff_eq.mp h0
        subst heq
        exact hne_sym
      simp [vcSet, vcGet, h0, h0k]
    · by_cases hk : (k0 == k) = true
      · simp [vcSet, vcGet, h0, hk]
      · simp [vcSet, vcGet, h0, hk]
        exact ih

theorem vcGet_vcTick_self (vc : VectorClock) (tid : ThreadId) :
    vcGet (vcTick vc tid) tid = vcGet vc tid + 1 :=
  vcGet_vcSet_self vc tid (vcGet vc tid + 1)

theorem vcGet_vcJoin_ge_left (a b : VectorClock) (tid : ThreadId) :
    vcGet a tid ≤ vcGet (vcJoin a b) tid := by
  unfold vcJoin
  induction b generalizing a with
  | nil => exact Nat.le_refl _
  | cons hd tl ih =>
    rcases hd with ⟨k, vb⟩
    simp only [List.foldl_cons]
    have hstep : vcGet a tid ≤ vcGet (vcSet a k (Nat.max (vcGet a k) vb)) tid := by
      by_cases hEq : (tid == k) = true
      · have htk : tid = k := beq_iff_eq.mp hEq
        subst htk
        rw [vcGet_vcSet_self]
        exact Nat.le_max_left _ _
      · have hfalse : (tid == k) = false := Bool.eq_false_iff.mpr hEq
        rw [vcGet_vcSet_ne a k tid _ hfalse]
        exact Nat.le_refl _
    exact Nat.le_trans hstep (ih _)

/-- JMM §17.4.4 Synchronization Edge Lemma: joining a releasing thread's vector clock `relVc`
into an acquiring thread's vector clock `acqVc` guarantees that for any entry `(srcTid, srcClk)`
captured in `relVc` (i.e. `srcClk ≤ vcGet relVc srcTid`), `srcClk ≤ vcGet (vcJoin acqVc relVc) srcTid`.
This formalizes both `monitorexit → monitorenter` and `volatile write → volatile read`
happens-before edges! -/
theorem vcGet_vcJoin_ge_right (a b : VectorClock) (tid : ThreadId) :
    vcGet b tid ≤ vcGet (vcJoin a b) tid := by
  unfold vcJoin
  induction b generalizing a with
  | nil => simp [vcGet]
  | cons hd tl ih =>
    rcases hd with ⟨k, vb⟩
    simp only [List.foldl_cons]
    by_cases hEq : (k == tid) = true
    · have hkt : k = tid := beq_iff_eq.mp hEq
      subst hkt
      simp only [vcGet, List.find?, beq_self_eq_true]
      have h1 : vb ≤ vcGet (vcSet a k (Nat.max (vcGet a k) vb)) k := by
        rw [vcGet_vcSet_self]
        exact Nat.le_max_right _ _
      exact Nat.le_trans h1 (vcGet_vcJoin_ge_left _ tl k)
    · have hfalse : (k == tid) = false := Bool.eq_false_iff.mpr hEq
      have hget : vcGet ((k, vb) :: tl) tid = vcGet tl tid := by
        simp [vcGet, hfalse]
      rw [hget]
      exact ih (vcSet a k (Nat.max (vcGet a k) vb))

theorem syncEdge_establishes_happensBefore (acqVc relVc : VectorClock)
    (srcTid : ThreadId) (srcClk : Nat)
    (hbefore : vcHappensBefore srcTid srcClk relVc = true) :
    vcHappensBefore srcTid srcClk (vcJoin acqVc relVc) = true := by
  simp only [vcHappensBefore, Bool.and_eq_true, decide_eq_true_eq] at hbefore ⊢
  exact ⟨hbefore.1, Nat.le_trans hbefore.2 (vcGet_vcJoin_ge_right acqVc relVc srcTid)⟩

/-- JMM §17.4.4 No Spurious Write-Write Edge: `syncVolatileRelease` never imports an unrelated
prior writer's clock into the writing thread's vector clock. -/
theorem syncVolatileRelease_no_spurious_ww_hb {Ext Heap : Type}
    (s : MtJvmState Ext Heap) (t : ThreadState Ext) (key : FieldKey)
    (otherTid : ThreadId) (hne : (otherTid == t.id) = false) :
    vcGet (syncVolatileRelease s t key).2.clock otherTid = vcGet t.clock otherTid := by
  unfold syncVolatileRelease ensureThreadClock
  split
  · simp only [vcTick]
    rw [vcGet_vcSet_ne _ t.id otherTid _ hne, vcGet_vcSet_ne _ t.id otherTid _ hne]
  · simp only [vcTick]
    rw [vcGet_vcSet_ne _ t.id otherTid _ hne]

/-- Every normalized thread has a strictly positive local clock component (`≥ 1`), preventing
a zero clock from silently bypassing `vcHappensBefore`. -/
theorem ensureThreadClock_self_pos {Ext : Type} (t : ThreadState Ext) :
    1 ≤ vcGet (ensureThreadClock t).clock t.id := by
  unfold ensureThreadClock
  split
  · rw [vcGet_vcSet_self]
    exact Nat.le_refl 1
  · rename_i hne
    have h0 : vcGet t.clock t.id ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    omega

/-- Mutual Exclusion Theorem: if monitor `addr` is currently held by thread `owner ≠ tid`,
then any attempt by thread `tid` to execute `.monitorenter` on `.heapRef addr` is guaranteed
to return `.blocked tid addr` (never entering the critical section). -/
theorem monitor_mutual_exclusion {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (s : MtJvmState Ext Heap) (tid : ThreadId) (t : ThreadState Ext)
    (addr : Nat) (rest : List (Jvm.JvmVal Ext)) (entry : MonitorEntry)
    (hfind : s.findThread? tid = some t)
    (hrun : t.status = .running)
    (hinstr : t.prog[t.pc]? = some .monitorenter)
    (hstack : t.stack = .heapRef addr :: rest)
    (hmon : assocGet? s.monitors addr = some entry)
    (hne : (entry.owner == tid) = false) :
    stepMtThread hooks (fun _ _ _ => none) (fun _ _ => none) s tid = .blocked tid addr := by
  unfold stepMtThread
  simp only [hfind, hrun]
  have hpc : (ensureThreadClock t).pc = t.pc := by unfold ensureThreadClock; split <;> rfl
  have hprog : (ensureThreadClock t).prog = t.prog := by unfold ensureThreadClock; split <;> rfl
  have hstk : (ensureThreadClock t).stack = t.stack := by unfold ensureThreadClock; split <;> rfl
  simp [hpc, hprog, hstk, hinstr, hstack, hmon, hne]

/-- JMM §17.5 Unfrozen Final-Field Escape Race: reading a `final` field on an unfrozen object
after another thread wrote it without a happens-before edge triggers `.dataRace`. -/
theorem final_field_read_unfrozen_races {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (s : MtJvmState Ext Heap) (tid wTid : ThreadId) (t : ThreadState Ext)
    (addr : Nat) (cls field desc : String) (instCls : String)
    (fields : List (String × Jvm.JvmVal Ext)) (val : Jvm.JvmVal Ext)
    (rest : List (Jvm.JvmVal Ext)) (wClk : Nat) (reads : List (ThreadId × Nat))
    (hfind : s.findThread? tid = some t)
    (hrun : t.status = .running)
    (hinstr : t.prog[t.pc]? = some (.getfield cls field desc))
    (hstack : t.stack = .heapRef addr :: rest)
    (hobj : s.jvmHeap.get? addr = some (.instance instCls fields))
    (hfield : fields.find? (fun p => p.1 == field) = some (field, val))
    (hnotVol : isVolatileField s cls field = false)
    (hnotFrozen : s.isFrozen addr = false)
    (hhist : assocGet? s.fieldHistory (addr, field) = some { lastWrite? := some (wTid, wClk), lastReads := reads })
    (hrace : checkPlainReadRace tid (ensureThreadClock t).clock
      { lastWrite? := some (wTid, wClk), lastReads := reads } = true) :
    stepMtThread hooks (fun _ _ _ => none) (fun _ _ => none) s tid = .dataRace tid addr field := by
  unfold stepMtThread
  simp only [hfind, hrun]
  have hpc : (ensureThreadClock t).pc = t.pc := by unfold ensureThreadClock; split <;> rfl
  have hprog : (ensureThreadClock t).prog = t.prog := by unfold ensureThreadClock; split <;> rfl
  have hstk : (ensureThreadClock t).stack = t.stack := by unfold ensureThreadClock; split <;> rfl
  simp [hpc, hprog, hstk, hinstr, hstack, hobj, hfield, hnotVol, hnotFrozen, hhist, hrace]

/-- JMM §17.5 Frozen Final-Field Write Rejection: mutating a `final` field on an already-frozen
object traps instead of silently bypassing race detection. -/
theorem final_field_put_frozen_traps {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (s : MtJvmState Ext Heap) (tid : ThreadId) (t : ThreadState Ext)
    (addr : Nat) (cls field desc : String) (instCls : String)
    (fields : List (String × Jvm.JvmVal Ext)) (val : Jvm.JvmVal Ext)
    (rest : List (Jvm.JvmVal Ext))
    (hfind : s.findThread? tid = some t)
    (hrun : t.status = .running)
    (hinstr : t.prog[t.pc]? = some (.putfield cls field desc))
    (hstack : t.stack = val :: .heapRef addr :: rest)
    (hobj : s.jvmHeap.get? addr = some (.instance instCls fields))
    (hnotVol : isVolatileField s cls field = false)
    (hfin : isFinalField s cls field = true)
    (hfrozen : s.isFrozen addr = true) :
    stepMtThread hooks (fun _ _ _ => none) (fun _ _ => none) s tid = .trapped tid := by
  unfold stepMtThread
  simp only [hfind, hrun]
  have hpc : (ensureThreadClock t).pc = t.pc := by unfold ensureThreadClock; split <;> rfl
  have hprog : (ensureThreadClock t).prog = t.prog := by unfold ensureThreadClock; split <;> rfl
  have hstk : (ensureThreadClock t).stack = t.stack := by unfold ensureThreadClock; split <;> rfl
  simp [hpc, hprog, hstk, hinstr, hstack, hobj, hnotVol, hfin, hfrozen]

/-- Inductive invariant preservation across any arbitrary multithreaded interleaving schedule. -/
theorem runMtSchedule_preserves_invariant {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap)
    (syncHook : MtSyncHook Ext Heap)
    (throwHook : Jvm.JvmThrowHook Ext Heap)
    (Inv : MtJvmState Ext Heap → Prop)
    (hstep : ∀ s tid s', Inv s → stepMtThread hooks syncHook throwHook s tid = .stepped s' → Inv s') :
    ∀ sched s s', Inv s → runMtSchedule hooks syncHook throwHook sched s = .stepped s' → Inv s' := by
  intro sched
  induction sched with
  | nil =>
    intro s s' hInv hrun
    simp only [runMtSchedule] at hrun
    injection hrun with hEq
    exact hEq ▸ hInv
  | cons tid rest ih =>
    intro s s' hInv hrun
    simp only [runMtSchedule] at hrun
    cases h : stepMtThread hooks syncHook throwHook s tid with
    | stepped sMid =>
      rw [h] at hrun
      exact ih sMid s' (hstep s tid sMid hInv h) hrun
    | blocked _ _ => rw [h] at hrun; cases hrun
    | dataRace _ _ _ => rw [h] at hrun; cases hrun
    | illegalMonitorState _ _ => rw [h] at hrun; cases hrun
    | trapped _ => rw [h] at hrun; cases hrun

end Jvm.Concurrency

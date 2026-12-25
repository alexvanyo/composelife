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
import Jvm.Coroutines
import KotlinJvmBytecode

namespace Algorithm.KotlinJvmVerification
open Algorithm.KotlinJvmBytecode
open Jvm.Coroutines

set_option maxRecDepth 8000

/-!
# Cooperative Coroutine Cancellation Proofs for `TemporalGameOfLifeStateImpl`

Applies `Jvm.Coroutines.runSchedule` directly over ComposeLife's real lifted production suspend
bytecode and JVM exception tables in `KotlinJvmBytecode`:

1. `TemporalGameOfLifeStateImpl.evolve` (`TemporalGameOfLifeStateImpl_evolve_prog`,
   `TemporalGameOfLifeStateImpl_evolve_handlers`, and
   `TemporalGameOfLifeStateImpl_evolve_1_invokeSuspend_prog`):
   - `evolveMutex.lock()` (label `0 → 1`), then nested
     `try { try { coroutineScope { evolveImpl(...) } } finally { seedCellState = cellState } } finally { evolveMutex.unlock(null) }`
     (label `1 → 2`).
   - Proves cancellation at lock wait (`label = 1`), cancellation during evolution (`label = 2`),
     structured parent-to-child `ScheduleAction.cancelTree` unwind, and a universal `Fin 2`
     cancellation theorem guaranteeing `evolveMutexLocked = false`.
2. `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1.invokeSuspend`
   (`TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_prog` and
   `TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers`):
   - Proves normal multi-turn completion (snapshot made current, restored, applied, checked, and
     disposed; `flow.collect` resumed and completed) as well as cancellation/failure unwind inside
     `Snapshot.withMutableSnapshot` (snapshot `restoreCurrent` + `dispose` WITHOUT `apply` or
     `check`), cancellation during `flow.collect`, and pre-entry cancellation.
-/

/-! ### Class Constants, Domain Model, Heap Layout, and Hooks -/

private abbrev tglCoroClsImpl :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl"
private abbrev tglCoroClsGenealogy :=
  "com/alexvanyo/composelife/model/GameOfLifeGenealogy"
private abbrev tglCoroClsRecord :=
  "com/alexvanyo/composelife/model/ComputationRecord"
private abbrev tglCoroClsMutSnap :=
  "androidx/compose/runtime/snapshots/MutableSnapshot"
private abbrev tglCoroClsSnap :=
  "androidx/compose/runtime/snapshots/Snapshot"
private abbrev tglCoroClsApplyRes :=
  "androidx/compose/runtime/snapshots/SnapshotApplyResult"
private abbrev tglCoroClsEvolve1 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1"
private abbrev tglCoroClsEvolve21 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1"
private abbrev tglCoroClsEvolveImpl211 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1"
private abbrev tglCoroClsEvolveImpl2112 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2"
private abbrev tglCoroClsEvolveImpl2113 :=
  "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3"

/-- Mathematical model of `ComputationRecord(computedGenerations, computedTime)`. -/
structure TglCoroRecord where
  computedGenerations : UInt32
  computedTime : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- Domain extension values for cooperative coroutine cancellation over `TemporalGameOfLifeStateImpl`. -/
inductive TglCoroExt where
  | unitObj
  | suspended
  | cancelEx
  | resultFailure (ex : TglCoroExt)
  | cellState (id : Nat)
  | algorithm (id : Nat)
  | clock (id : Nat)
  | dispatchers (id : Nat)
  | continuation (id : Nat)
  | mutex
  | flow (tag : String)
  | instant (raw : UInt64)
  | record (r : TglCoroRecord)
  | recordList (xs : List TglCoroRecord)
  | snapshotCompanion
  deriving DecidableEq, Repr, Inhabited

/-- Shared auxiliary heap tracking `evolveMutexLocked`, `seedCellState`, `cellState`,
and `Snapshot.withMutableSnapshot` lifecycle effects. -/
structure TglCoroHeap where
  evolveMutexLocked : Bool := false
  evolveMutexUnlockCount : Nat := 0
  mutexLockSuspends : Bool := false
  coroutineScopeSuspends : Bool := true
  seedCellState : Nat := 0
  cellState : Nat := 0
  clockNow : UInt64 := 0
  clockNowThrows : Bool := false
  flowCollectSuspends : Bool := true
  completedGenerationTracker : List TglCoroRecord := []
  snapshotMadeCurrent : Bool := false
  snapshotRestored : Bool := false
  snapshotApplied : Bool := false
  snapshotChecked : Bool := false
  snapshotDisposed : Bool := false
  deriving DecidableEq, Repr, Inhabited

private abbrev TglCoroVal := Jvm.JvmVal TglCoroExt
private abbrev TglCoroState := Jvm.JvmState TglCoroExt TglCoroHeap

private def tglCoroUpdFields (fs : List (String × TglCoroVal)) (k : String) (v : TglCoroVal) :
    List (String × TglCoroVal) :=
  (k, v) :: fs.filter (fun p => p.1 != k)

private def tglCoroSetObjField (jh : Jvm.JvmHeap TglCoroExt) (addr : Nat)
    (k : String) (v : TglCoroVal) : Option (Jvm.JvmHeap TglCoroExt) :=
  match jh.get? addr with
  | some (.instance cls fs) => some (jh.setFast addr (.instance cls (tglCoroUpdFields fs k v)))
  | _ => none

private def tglCoroIsSubtype (sub sup : String) : Bool :=
  sub == sup || sup == "java/lang/Object" ||
  match sub, sup with
  | "androidx/compose/runtime/snapshots/MutableSnapshot",
    "androidx/compose/runtime/snapshots/Snapshot"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1",
    "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1",
    "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2",
    "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2",
    "kotlin/jvm/functions/Function3"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3",
    "kotlinx/coroutines/flow/FlowCollector"
  | "java/util/concurrent/CancellationException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => false

private def tglCoroCheckInstanceOfExt (cls : String) (e : TglCoroExt) : Bool :=
  match e, cls with
  | .mutex, "kotlinx/coroutines/sync/Mutex"
  | .dispatchers _, "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers"
  | .clock _, "kotlin/time/Clock"
  | .algorithm _, "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | .continuation _, "kotlin/coroutines/Continuation"
  | .cellState _, "com/alexvanyo/composelife/model/CellState"
  | .flow _, "kotlinx/coroutines/flow/Flow"
  | .recordList _, "java/util/Collection"
  | .recordList _, "java/util/List"
  | .recordList _, "java/lang/Iterable"
  | .cancelEx, "java/lang/Throwable"
  | .cancelEx, "java/util/concurrent/CancellationException"
  | .unitObj, "kotlin/Unit" => true
  | _, "java/lang/Object" => true
  | _, _ => false

private def tglCoroCheckInstanceOf (cls : String) (v : TglCoroVal) : Bool :=
  match v with
  | .ext e => tglCoroCheckInstanceOfExt cls e
  | _ => false

private def tglCoroCheckCast (cls : String) (v : TglCoroVal) : Option TglCoroVal :=
  match v with
  | .null => some .null
  | .ext e => if tglCoroCheckInstanceOfExt cls e then some (.ext e) else none
  | _ => none

private def tglCoroBeqRefExt : TglCoroExt → TglCoroExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def tglCoroExtractFailure? : TglCoroVal → Option TglCoroVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

private def tglCoroAsRecord? (jh : Jvm.JvmHeap TglCoroExt) : TglCoroVal → Option TglCoroRecord
  | .ext (.record r) => some r
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "computedGenerations",
          jh.readField? (.heapRef addr) "computedTime" with
    | some (.i32 g), some (.ext (.instant t)) => some ⟨g, t⟩
    | _, _ => none
  | _ => none

private def tglCoroNewClassInitFields (cls : String) : List (String × TglCoroVal) :=
  match cls with
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1" =>
    [("label", .i32 0), ("result", .null)]
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1"
  | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2" =>
    [("label", .i32 0)]
  | _ => []

/-- Leaf JVM hooks for `TemporalGameOfLifeStateImpl.evolve`, `evolve$1`, and
`evolveImpl$2$1$1.invokeSuspend`. -/
private def tglCoroLeafHooks : Jvm.JvmHooks TglCoroExt TglCoroHeap where
  isSubtypeOf := tglCoroIsSubtype
  beqRefExt := tglCoroBeqRefExt
  extDisjointFromHeap := fun
    | .suspended | .unitObj => true
    | _ => false
  checkInstanceOf := tglCoroCheckInstanceOf
  checkCast := tglCoroCheckCast
  resolveStatic _st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/snapshots/Snapshot", "Companion" => some (.ext .snapshotCompanion)
    | _, _ => none
  stepNewClass st cls :=
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls (tglCoroNewClassInitFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/coroutines/intrinsics/IntrinsicsKt", "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | "kotlin/ResultKt", "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SpillingKt", "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .null :: rest })
    | "kotlinx/coroutines/CoroutineScopeKt", "coroutineScope",
        "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: rest =>
      let rv : TglCoroVal := if st.heap.coroutineScopeSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "androidx/compose/runtime/snapshots/Snapshot$Companion", "takeMutableSnapshot$default",
        "(Landroidx/compose/runtime/snapshots/Snapshot$Companion;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILjava/lang/Object;)Landroidx/compose/runtime/snapshots/MutableSnapshot;",
        .null :: .i32 3 :: .null :: .null :: .ext .snapshotCompanion :: rest =>
      let (a, jh') := st.jvmHeap.allocFast (.instance tglCoroClsMutSnap [])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef a :: rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "access$getCompletedGenerationTracker",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)Ljava/util/List;",
        .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.recordList st.heap.completedGenerationTracker) :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "access$setCompletedGenerationTracker",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Ljava/util/List;)V",
        .ext (.recordList xs) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with completedGenerationTracker := xs } })
    | "kotlin/collections/CollectionsKt", "plus",
        "(Ljava/util/Collection;Ljava/lang/Object;)Ljava/util/List;",
        elem :: .ext (.recordList xs) :: rest =>
      match tglCoroAsRecord? st.jvmHeap elem with
      | some r =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.recordList (xs ++ [r])) :: rest })
      | none => .inr none
    | "kotlinx/coroutines/flow/FlowKt", "buffer$default",
        "(Lkotlinx/coroutines/flow/Flow;ILkotlinx/coroutines/channels/BufferOverflow;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
        .null :: .i32 _ :: .null :: .i32 _ :: .ext (.flow tag) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow ("buffer:" ++ tag)) :: rest })
    | "kotlinx/coroutines/flow/FlowKt", "zip",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;",
        _ :: .ext (.flow _) :: .ext (.flow _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "zipped") :: rest })
    | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/coroutines/sync/Mutex", "lock",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext .mutex :: rest =>
      if st.heap.mutexLockSuspends then
        -- Contended: suspends at label 1 BEFORE acquiring the mutex.
        .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
      else
        -- Uncontended: acquires the mutex immediately and proceeds into the try/finally body.
        .inl (some { st with
          pc := st.pc + 1, stack := .ext .unitObj :: rest
          heap := { st.heap with evolveMutexLocked := true } })
    | "kotlinx/coroutines/sync/Mutex", "unlock", "(Ljava/lang/Object;)V",
        _ :: .ext .mutex :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with
          evolveMutexLocked := false
          evolveMutexUnlockCount := st.heap.evolveMutexUnlockCount + 1 } })
    | "kotlin/time/Clock", "now", "()Lkotlin/time/Instant;", .ext (.clock _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.instant st.heap.clockNow) :: rest })
    | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 _ :: .ext (.cellState _) :: .ext (.algorithm _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "computedGenerations") :: rest })
    | "kotlinx/coroutines/flow/Flow", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.flow _) :: rest =>
      let rv : TglCoroVal := if st.heap.flowCollectSuspends then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _, _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef a :: rest =>
      match tglCoroSetObjField st.jvmHeap a "message" (.str msg) with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "kotlin/KotlinNothingValueException", "<init>", "()V", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef a :: rest =>
      match tglCoroSetObjField st.jvmHeap a "completion" comp with
      | some jh' => .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | none => .inr none
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$2$1", "<init>",
        "(Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/time/Clock;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lkotlin/coroutines/Continuation;)V",
        comp :: disp :: clk :: alg :: this0 :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglCoroClsEvolve21
        [ ("label", .i32 0), ("this$0", this0), ("$$context-GameOfLifeAlgorithm", alg)
        , ("$$context-Clock", clk), ("$$context-ComposeLifeDispatchers", disp), ("completion", comp) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/ComputationRecord", "<init>",
        "(ILkotlin/time/Instant;)V", instVal :: .i32 gps :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglCoroClsRecord
        [ ("computedGenerations", .i32 gps), ("computedTime", instVal) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$2", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", comp :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglCoroClsEvolveImpl2112
        [("label", .i32 0), ("completion", comp)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolveImpl$2$1$1$3", "<init>",
        "(Lkotlin/time/Clock;Lcom/alexvanyo/composelife/model/GameOfLifeGenealogy;Lcom/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl;)V",
        this0 :: gen :: clk :: .heapRef a :: rest =>
      let jh' := st.jvmHeap.setFast a (.instance tglCoroClsEvolveImpl2113
        [ ("$clock", clk), ("$cellStateGenealogy", gen), ("this$0", this0) ])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "getCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.cellState st.heap.cellState) :: rest })
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "setSeedCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)V", .ext (.cellState c) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with seedCellState := c } })
    | "androidx/compose/runtime/snapshots/Snapshot", "makeCurrent",
        "()Landroidx/compose/runtime/snapshots/Snapshot;", .heapRef _ :: rest =>
      let (pa, jh') := st.jvmHeap.allocFast (.instance tglCoroClsSnap [])
      .inl (some { st with
        pc := st.pc + 1, stack := .heapRef pa :: rest, jvmHeap := jh'
        heap := { st.heap with snapshotMadeCurrent := true } })
    | "androidx/compose/runtime/snapshots/Snapshot", "restoreCurrent",
        "(Landroidx/compose/runtime/snapshots/Snapshot;)V", _ :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotRestored := true } })
    | "androidx/compose/runtime/snapshots/MutableSnapshot", "apply",
        "()Landroidx/compose/runtime/snapshots/SnapshotApplyResult;", .heapRef _ :: rest =>
      let (ra, jh') := st.jvmHeap.allocFast (.instance tglCoroClsApplyRes [])
      .inl (some { st with
        pc := st.pc + 1, stack := .heapRef ra :: rest, jvmHeap := jh'
        heap := { st.heap with snapshotApplied := true } })
    | "androidx/compose/runtime/snapshots/SnapshotApplyResult", "check", "()V", .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotChecked := true } })
    | "androidx/compose/runtime/snapshots/MutableSnapshot", "dispose", "()V", .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest
        heap := { st.heap with snapshotDisposed := true } })
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "getSeedCellState",
        "()Lcom/alexvanyo/composelife/model/CellState;", .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "seedCellState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "com/alexvanyo/composelife/model/GameOfLifeGenealogy", "getGenerationsPerStep", "()I",
        .heapRef a :: rest =>
      match st.jvmHeap.readField? (.heapRef a) "generationsPerStep" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _, _ => .inr none

/-- Base hooks executing the real lifted `TemporalGameOfLifeStateImpl$evolve$1.<init>` bytecode. -/
private def tglCoroBaseHooks : Jvm.JvmHooks TglCoroExt TglCoroHeap := {
  tglCoroLeafHooks with
  stepInvokeSpecial := fun st cls method desc =>
    match cls, method, st.stack with
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl$evolve$1", "<init>",
        cont :: this0 :: recv :: rest =>
      let stCall := Jvm.initJvmState [(0, recv), (1, this0), (2, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match Jvm.runJvmRes tglCoroLeafHooks 15 TemporalGameOfLifeStateImpl_evolve_1_init_prog stCall with
      | some (_, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | none => .inr none
    | _, _, _ => tglCoroLeafHooks.stepInvokeSpecial st cls method desc
}

/-- Throw hook delegating uncaught exceptions from `TemporalGameOfLifeStateImpl.evolve` out of
`evolve$1.invokeSuspend`, and optionally injecting `CancellationException` at `Clock.now()` inside
`evolveImpl$2$1$1.invokeSuspend`'s `Snapshot.withMutableSnapshot` block. -/
private def tglCoroDelegateThrowHook : Jvm.JvmThrowHook TglCoroExt TglCoroHeap := fun st instr =>
  match instr, st.stack with
  | .invokevirtual "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl" "evolve" _,
      cont :: disp :: clk :: alg :: recv :: _ =>
    match (st.jvmHeap.readField? cont "result").bind tglCoroExtractFailure? with
    | some _ =>
      let stCall := Jvm.initJvmState [(0, recv), (1, alg), (2, clk), (3, disp), (4, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match Jvm.runJvmResWithHandlers tglCoroBaseHooks
          TemporalGameOfLifeStateImpl_evolve_handlers
          (coroThrowOnFailureHook tglCoroExtractFailure?)
          120 TemporalGameOfLifeStateImpl_evolve_prog stCall with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | none => none
  | .invokeinterface "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;",
      .ext (.clock _) :: _ =>
    if st.heap.clockNowThrows then
      some (.ext .cancelEx, st.jvmHeap, st.heap)
    else
      none
  | _, _ => none

/-- Resume hooks dispatching `evolve$1.invokeSuspend`'s call to `this$0.evolve(...)` directly into
the real lifted `TemporalGameOfLifeStateImpl_evolve_prog` + `TemporalGameOfLifeStateImpl_evolve_handlers`. -/
private def tglCoroResumeHooks : Jvm.JvmHooks TglCoroExt TglCoroHeap := {
  tglCoroBaseHooks with
  stepInvokeVirtual := fun st cls method desc =>
    match cls, method, st.stack with
    | "com/alexvanyo/composelife/model/TemporalGameOfLifeStateImpl", "evolve",
        cont :: disp :: clk :: alg :: recv :: rest =>
      let stCall := Jvm.initJvmState [(0, recv), (1, alg), (2, clk), (3, disp), (4, cont)]
        (heap := st.heap) (jvmHeap := st.jvmHeap)
      match Jvm.runJvmResWithHandlers tglCoroBaseHooks
          TemporalGameOfLifeStateImpl_evolve_handlers
          (coroThrowOnFailureHook tglCoroExtractFailure?)
          120 TemporalGameOfLifeStateImpl_evolve_prog stCall with
      | some (.returned retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                             jvmHeap := endSt.jvmHeap, heap := endSt.heap })
      | _ => .inr none
    | _, _, _ => tglCoroBaseHooks.stepInvokeVirtual st cls method desc
}

/-- Cooperative scheduler configuration driving both `evolve$1.invokeSuspend` (delegating to
`TemporalGameOfLifeStateImpl_evolve_prog` + `TemporalGameOfLifeStateImpl_evolve_handlers`) and
`TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_prog` +
`TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers`. -/
def tglCoroSchedCfg : SchedulerConfig TglCoroExt TglCoroHeap where
  hooks := tglCoroResumeHooks
  lookupProgram := fun
    | "evolve" =>
      some {
        prog := TemporalGameOfLifeStateImpl_evolve_1_invokeSuspend_prog
        handlers := []
        fuel := 25
      }
    | "evolveImpl_2_1_1" =>
      some {
        prog := TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_prog
        handlers := TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers
        fuel := 140
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := tglCoroExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .suspended, .ext .suspended => true
    | _, _ => false
  baseThrowHook := tglCoroDelegateThrowHook

/-! ### Part 1: `TemporalGameOfLifeStateImpl.evolve` Cancellation & Nested `finally` Unwind -/

private def tglCoroInitialEvolveJvmHeap : Jvm.JvmHeap TglCoroExt :=
  { objects := Array.mk
      [ .instance tglCoroClsImpl [("evolveMutex", .ext .mutex)] ]
    statics := [] }

/-- Start `TemporalGameOfLifeStateImpl.evolve` from `label = 0` via the real lifted bytecode.
- When `lockSuspends = true`, `evolveMutex.lock()` suspends at suspension point 1 (`label = 1`)
  before acquiring the mutex (`evolveMutexLocked = false`).
- When `lockSuspends = false`, `evolveMutex.lock()` acquires the mutex (`evolveMutexLocked = true`)
  and enters `coroutineScope { evolveImpl(...) }`, suspending at suspension point 2 (`label = 2`).
The resulting `SchedulerState` has parent UI job `0` and suspended child coroutine `1` (`evolve`). -/
def tglCoroStartEvolve? (lockSuspends : Bool) (seedCell computedCell : Nat) :
    Option (SchedulerState TglCoroExt TglCoroHeap) :=
  let hp0 : TglCoroHeap := {
    evolveMutexLocked := false
    evolveMutexUnlockCount := 0
    mutexLockSuspends := lockSuspends
    coroutineScopeSuspends := true
    seedCellState := seedCell
    cellState := computedCell
  }
  let st0 := Jvm.initJvmState
    [ (0, .heapRef 0), (1, .ext (.algorithm 0)), (2, .ext (.clock 0))
    , (3, .ext (.dispatchers 0)), (4, .ext (.continuation 0)) ]
    (heap := hp0) (jvmHeap := tglCoroInitialEvolveJvmHeap)
  match Jvm.runJvmResWithHandlers tglCoroBaseHooks
      TemporalGameOfLifeStateImpl_evolve_handlers
      (coroThrowOnFailureHook tglCoroExtractFailure?)
      120 TemporalGameOfLifeStateImpl_evolve_prog st0 with
  | some (.returned (.ext .suspended), endSt) =>
    some {
      tasks := [
        { id := 1
          parent? := some 0
          contRef := 1
          programKey := "evolve"
          status := .suspended },
        { id := 0
          parent? := none
          contRef := 99
          programKey := "parentUiJob"
          status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .suspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

/-- Concrete `SchedulerState` produced by `tglCoroStartEvolve? lockSuspends seedCell computedCell`.
Factoring out the exact suspended state avoids re-evaluating `label = 0` inside downstream proofs. -/
private def tglCoroEvolveSuspendedState (lockSuspends : Bool) (seedCell computedCell : Nat) :
    SchedulerState TglCoroExt TglCoroHeap :=
  let contObj : Jvm.HeapObj TglCoroExt :=
    if lockSuspends then
      .instance tglCoroClsEvolve1
        [ ("label", .i32 1)
        , ("L$3", .ext .mutex)
        , ("L$2", .ext (.dispatchers 0))
        , ("L$1", .ext (.clock 0))
        , ("L$0", .ext (.algorithm 0))
        , ("completion", .ext (.continuation 0))
        , ("this$0", .heapRef 0)
        , ("result", .null) ]
    else
      .instance tglCoroClsEvolve1
        [ ("label", .i32 2)
        , ("L$3", .ext .mutex)
        , ("L$2", .null)
        , ("L$1", .null)
        , ("L$0", .null)
        , ("completion", .ext (.continuation 0))
        , ("this$0", .heapRef 0)
        , ("result", .null) ]
  let evolve21Obj : Jvm.HeapObj TglCoroExt :=
    .instance tglCoroClsEvolve21
      [ ("label", .i32 0)
      , ("this$0", .heapRef 0)
      , ("$$context-GameOfLifeAlgorithm", .ext (.algorithm 0))
      , ("$$context-Clock", .ext (.clock 0))
      , ("$$context-ComposeLifeDispatchers", .ext (.dispatchers 0))
      , ("completion", .null) ]
  let objs : List (Jvm.HeapObj TglCoroExt) :=
    if lockSuspends then
      [ .instance tglCoroClsImpl [("evolveMutex", .ext .mutex)], contObj ]
    else
      [ .instance tglCoroClsImpl [("evolveMutex", .ext .mutex)], contObj, evolve21Obj ]
  {
    tasks := [
      { id := 1
        parent? := some 0
        contRef := 1
        programKey := "evolve"
        status := .suspended },
      { id := 0
        parent? := none
        contRef := 99
        programKey := "parentUiJob"
        status := .suspended }
    ]
    jvmHeap := { objects := Array.mk objs, statics := [] }
    heap := {
      evolveMutexLocked := !lockSuspends
      evolveMutexUnlockCount := 0
      mutexLockSuspends := lockSuspends
      coroutineScopeSuspends := true
      seedCellState := seedCell
      cellState := computedCell
    }
    suspendedSentinel := .ext .suspended
    cancelExVal := .ext .cancelEx
  }

private def tglCoroEvolveAfterLockResumeState (seedCell computedCell : Nat) :
    SchedulerState TglCoroExt TglCoroHeap :=
  let contObj : Jvm.HeapObj TglCoroExt :=
    .instance tglCoroClsEvolve1
      [ ("label", .i32 2)
      , ("L$3", .ext .mutex)
      , ("L$2", .null)
      , ("L$1", .null)
      , ("L$0", .null)
      , ("result", .ext .unitObj)
      , ("completion", .ext (.continuation 0))
      , ("this$0", .heapRef 0) ]
  let evolve21Obj : Jvm.HeapObj TglCoroExt :=
    .instance tglCoroClsEvolve21
      [ ("label", .i32 0)
      , ("this$0", .heapRef 0)
      , ("$$context-GameOfLifeAlgorithm", .ext (.algorithm 0))
      , ("$$context-Clock", .ext (.clock 0))
      , ("$$context-ComposeLifeDispatchers", .ext (.dispatchers 0))
      , ("completion", .null) ]
  {
    tasks := [
      { id := 1
        parent? := some 0
        contRef := 1
        programKey := "evolve"
        status := .suspended
        pendingResume := .ok (.ext .unitObj) },
      { id := 0
        parent? := none
        contRef := 99
        programKey := "parentUiJob"
        status := .suspended }
    ]
    jvmHeap := {
      objects := Array.mk
        [ .instance tglCoroClsImpl [("evolveMutex", .ext .mutex)], contObj, evolve21Obj ]
      statics := []
    }
    heap := {
      evolveMutexLocked := false
      evolveMutexUnlockCount := 0
      mutexLockSuspends := true
      coroutineScopeSuspends := true
      seedCellState := seedCell
      cellState := computedCell
    }
    suspendedSentinel := .ext .suspended
    cancelExVal := .ext .cancelEx
  }

private theorem tglCoroStartEvolve_eq (lockSuspends : Bool) (seedCell computedCell : Nat) :
    tglCoroStartEvolve? lockSuspends seedCell computedCell =
      some (tglCoroEvolveSuspendedState lockSuspends seedCell computedCell) := by
  cases lockSuspends <;> rfl

/-- Initial suspension of `evolve`:
- `lockSuspends = true` suspends at `label = 1` with `evolveMutexLocked = false`.
- `lockSuspends = false` acquires `evolveMutex` (`evolveMutexLocked = true`) and suspends inside
  `evolveImpl` at `label = 2`. -/
theorem tglCoro_evolve_initialSuspend_state
    (lockSuspends : Bool) (seedCell computedCell : Nat) :
    ∃ s0, tglCoroStartEvolve? lockSuspends seedCell computedCell = some s0 ∧
      s0.heap.evolveMutexLocked = !lockSuspends ∧
      s0.heap.seedCellState = seedCell ∧
      s0.heap.cellState = computedCell ∧
      s0.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 (if lockSuspends then 1 else 2)) := by
  refine ⟨tglCoroEvolveSuspendedState lockSuspends seedCell computedCell,
    tglCoroStartEvolve_eq lockSuspends seedCell computedCell, ?_, ?_, ?_, ?_⟩
  · cases lockSuspends <;> rfl
  · cases lockSuspends <;> rfl
  · cases lockSuspends <;> rfl
  · cases lockSuspends <;> rfl

/-- (1a) Cancellation at suspension point 1 (`evolveMutex.lock()` resumed with `.failure cancelEx`)
throws outside the nested `try`/`finally` blocks, terminating `.failed (.ext .cancelEx)` with
`evolveMutexLocked = false`, zero spurious `unlock` calls, and untouched `seedCellState`. -/
theorem tglCoro_evolve_cancelAtLockWait (seedCell computedCell : Nat) :
    ∃ s0 sEnd, tglCoroStartEvolve? true seedCell computedCell = some s0 ∧
      runSchedule tglCoroSchedCfg
        [.deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1] s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.evolveMutexLocked = false ∧
      sEnd.heap.evolveMutexUnlockCount = 0 ∧
      sEnd.heap.seedCellState = seedCell :=
  ⟨tglCoroEvolveSuspendedState true seedCell computedCell, _,
    tglCoroStartEvolve_eq true seedCell computedCell, rfl, rfl, rfl, rfl, rfl⟩

/-- (1b) Normal `evolveMutex.lock()` acquire (`evolveMutexLocked = true`) → enters `evolveImpl`
(suspends at `label = 2`) → cancellation at suspension point 2 (`evolveImpl` resumed with
`.failure cancelEx`) executes BOTH nested `finally` blocks from the real lifted
`TemporalGameOfLifeStateImpl_evolve_handlers`:
1. Inner `finally` sets `seedCellState = cellState` (`computedCell`).
2. Outer `finally` calls `evolveMutex.unlock(null)` (`evolveMutexLocked = false`).
3. Task terminates `.failed (.ext .cancelEx)`. -/
theorem tglCoro_evolve_cancelInEvolveImpl_runsBothFinally (seedCell computedCell : Nat) :
    ∃ s0 sEnd, tglCoroStartEvolve? false seedCell computedCell = some s0 ∧
      s0.heap.evolveMutexLocked = true ∧
      runSchedule tglCoroSchedCfg
        [.deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1] s0 = some sEnd ∧
      sEnd.heap.seedCellState = computedCell ∧
      sEnd.heap.seedCellState = sEnd.heap.cellState ∧
      sEnd.heap.evolveMutexLocked = false ∧
      sEnd.heap.evolveMutexUnlockCount = 1 ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
  ⟨tglCoroEvolveSuspendedState false seedCell computedCell, _,
    tglCoroStartEvolve_eq false seedCell computedCell, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Multi-turn state-machine trace through BOTH suspension points (`label 0 → 1 → 2 → unwind`):
suspends at `evolveMutex.lock()`, resumes normally into `evolveImpl` (`label = 2`), then cancels
at `label = 2`, unwinding both nested `finally` blocks (`seedCellState = cellState` and
`evolveMutex.unlock(null)`). -/
theorem tglCoro_evolve_twoTurnLockResumeThenCancelInImpl (seedCell computedCell : Nat) :
    ∃ s0 sEnd, tglCoroStartEvolve? true seedCell computedCell = some s0 ∧
      runSchedule tglCoroSchedCfg
        [ .deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1
        , .deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1 ] s0 = some sEnd ∧
      sEnd.heap.seedCellState = computedCell ∧
      sEnd.heap.evolveMutexLocked = false ∧
      sEnd.heap.evolveMutexUnlockCount = 1 ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  have hTurn1 :
      runSchedule tglCoroSchedCfg [.deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1]
        (tglCoroEvolveSuspendedState true seedCell computedCell) =
        some (tglCoroEvolveAfterLockResumeState seedCell computedCell) := rfl
  have hTurn2 :
      ∃ sEnd, runSchedule tglCoroSchedCfg
        [.deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1]
        (tglCoroEvolveAfterLockResumeState seedCell computedCell) = some sEnd ∧
        sEnd.heap.seedCellState = computedCell ∧
        sEnd.heap.evolveMutexLocked = false ∧
        sEnd.heap.evolveMutexUnlockCount = 1 ∧
        (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
    ⟨_, rfl, rfl, rfl, rfl, rfl⟩
  rcases hTurn2 with ⟨sEnd, hEnd, hseed, hlock, hunl, hstat⟩
  refine ⟨tglCoroEvolveSuspendedState true seedCell computedCell, sEnd,
    tglCoroStartEvolve_eq true seedCell computedCell, ?_, hseed, hlock, hunl, hstat⟩
  have hSplit := runSchedule_append tglCoroSchedCfg
    [.deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1]
    [.deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1]
    (tglCoroEvolveSuspendedState true seedCell computedCell)
  simpa [hTurn1, hEnd] using hSplit

/-- (1c) Structured concurrency `ScheduleAction.cancelTree 0`: cancelling parent UI job `0` wakes
suspended child `1` (running `evolve` at `label = 2` with `evolveMutexLocked = true` and stale
`seedCellState ≠ cellState`), and its next `.stepTask 1` runs BOTH nested `finally` blocks
restoring `seedCellState = cellState` AND `evolveMutexLocked = false`. -/
private theorem tglCoro_evolve_cancelTree_atImpl_aux (seedCell computedCell : Nat) :
    ∃ s0 sMid sEnd, tglCoroStartEvolve? false seedCell computedCell = some s0 ∧
      s0.heap.evolveMutexLocked = true ∧
      s0.heap.seedCellState = seedCell ∧
      s0.heap.cellState = computedCell ∧
      runSchedule tglCoroSchedCfg [.cancelTree 0] s0 = some sMid ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .ready ∧
      (sMid.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      runSchedule tglCoroSchedCfg [.cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      sEnd.heap.seedCellState = computedCell ∧
      sEnd.heap.seedCellState = sEnd.heap.cellState ∧
      sEnd.heap.evolveMutexLocked = false ∧
      sEnd.heap.evolveMutexUnlockCount = 1 ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let s0 := tglCoroEvolveSuspendedState false seedCell computedCell
  have hSteps : ∃ sMid, stepScheduler tglCoroSchedCfg s0 (.cancelTree 0) = some sMid ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .ready ∧
      (sMid.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      ∃ sEnd, stepScheduler tglCoroSchedCfg sMid (.stepTask 1) = some sEnd ∧
        sEnd.heap.seedCellState = computedCell ∧
        sEnd.heap.seedCellState = sEnd.heap.cellState ∧
        sEnd.heap.evolveMutexLocked = false ∧
        sEnd.heap.evolveMutexUnlockCount = 1 ∧
        (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
        (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) :=
    ⟨_, rfl, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hSteps with
    ⟨sMid, hStep1, hReady, hReqMid, sEnd, hStep2, hSeed, hSeedEq, hLockEnd, hUnl, hReqEnd, hStat⟩
  refine ⟨s0, sMid, sEnd, tglCoroStartEvolve_eq false seedCell computedCell, rfl, rfl, rfl,
    ?_, hReady, hReqMid, ?_, hSeed, hSeedEq, hLockEnd, hUnl, hReqEnd, hStat⟩
  · simp [runSchedule, hStep1]
  · simp [runSchedule, hStep1, hStep2]

theorem tglCoro_evolve_structuredCancelTree_restoresSeedAndUnlocks
    (seedCell computedCell : Nat) (hStale : seedCell ≠ computedCell) :
    ∃ s0 sMid sEnd, tglCoroStartEvolve? false seedCell computedCell = some s0 ∧
      s0.heap.evolveMutexLocked = true ∧
      s0.heap.seedCellState ≠ s0.heap.cellState ∧
      runSchedule tglCoroSchedCfg [.cancelTree 0] s0 = some sMid ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .ready ∧
      (sMid.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      runSchedule tglCoroSchedCfg [.cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      sEnd.heap.seedCellState = computedCell ∧
      sEnd.heap.seedCellState = sEnd.heap.cellState ∧
      sEnd.heap.evolveMutexLocked = false ∧
      sEnd.heap.evolveMutexUnlockCount = 1 ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  rcases tglCoro_evolve_cancelTree_atImpl_aux seedCell computedCell with
    ⟨s0, sMid, sEnd, h0, hLock0, hSeed0, hCell0, hMid, hReady, hReqMid,
     hEnd, hSeed, hSeedEq, hLockEnd, hUnl, hReqEnd, hStat⟩
  refine ⟨s0, sMid, sEnd, h0, hLock0, ?_, hMid, hReady, hReqMid, hEnd,
    hSeed, hSeedEq, hLockEnd, hUnl, hReqEnd, hStat⟩
  rw [hSeed0, hCell0]
  exact hStale

/-- (1d) Universal cancellation safety theorem over `cancelPoint : Fin 2` (`0` = cancel at
`evolveMutex.lock()` wait, `1` = cancel during `evolveImpl` evolution): `evolveMutexLocked = false`
and termination `.failed (.ext .cancelEx)` ALWAYS hold upon cancellation. -/
theorem tglCoro_evolve_allCancelPoints_mutexUnlocked
    (cancelPoint : Fin 2) (seedCell computedCell : Nat) :
    let lockSuspends := cancelPoint.val == 0
    ∃ s0 sEnd, tglCoroStartEvolve? lockSuspends seedCell computedCell = some s0 ∧
      runSchedule tglCoroSchedCfg
        [.deliverResume 1 (.failure (.ext .cancelEx)), .stepTask 1] s0 = some sEnd ∧
      sEnd.heap.evolveMutexLocked = false ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  rcases cancelPoint with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    rcases tglCoro_evolve_cancelAtLockWait seedCell computedCell with
      ⟨s0, sEnd, h0, hrun, hstat, hlock, _, _⟩
    exact ⟨s0, sEnd, h0, hrun, hlock, hstat⟩
  | 1, _ =>
    rcases tglCoro_evolve_cancelInEvolveImpl_runsBothFinally seedCell computedCell with
      ⟨s0, sEnd, h0, _, hrun, _, _, hlock, _, hstat⟩
    exact ⟨s0, sEnd, h0, hrun, hlock, hstat⟩

/-- Universal structured-cancellation theorem over `cancelPoint : Fin 2`: cancelling parent job `0`
via `[.cancelTree 0, .stepTask 1]` at EITHER suspension point ALWAYS leaves `evolveMutexLocked = false`
and terminates child `1` with `.failed (.ext .cancelEx)`. -/
theorem tglCoro_evolve_allCancelPoints_cancelTree_mutexUnlocked
    (cancelPoint : Fin 2) (seedCell computedCell : Nat) :
    let lockSuspends := cancelPoint.val == 0
    ∃ s0 sEnd, tglCoroStartEvolve? lockSuspends seedCell computedCell = some s0 ∧
      runSchedule tglCoroSchedCfg [.cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      sEnd.heap.evolveMutexLocked = false ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  rcases cancelPoint with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ =>
    exact ⟨tglCoroEvolveSuspendedState true seedCell computedCell, _,
      tglCoroStartEvolve_eq true seedCell computedCell, rfl, rfl, rfl, rfl⟩
  | 1, _ =>
    rcases tglCoro_evolve_cancelTree_atImpl_aux seedCell computedCell with
      ⟨s0, _, sEnd, h0, _, _, _, _, _, _, hEnd, _, _, hLockEnd, _, hReqEnd, hStat⟩
    exact ⟨s0, sEnd, h0, hEnd, hLockEnd, hReqEnd, hStat⟩

/-! ### Part 2: `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1.invokeSuspend` Snapshot Lifecycle -/

/-- Initial `SchedulerState` for `TemporalGameOfLifeStateImpl$evolveImpl$2$1$1.invokeSuspend`
with parent job `0` and ready child coroutine `1` at `label = 0`. -/
def tglCoroStartSnapshotState (nowVal : UInt64) (clockNowThrows : Bool)
    (tracker : List TglCoroRecord) (seedCell : Nat) (gensPerStep : UInt32) :
    SchedulerState TglCoroExt TglCoroHeap :=
  let jh0 : Jvm.JvmHeap TglCoroExt := {
    objects := Array.mk [
      .instance tglCoroClsImpl [("evolveMutex", .ext .mutex)],
      .instance tglCoroClsGenealogy
        [ ("seedCellState", .ext (.cellState seedCell))
        , ("generationsPerStep", .i32 gensPerStep)
        , ("computedCellState", .ext (.cellState seedCell)) ],
      .instance tglCoroClsEvolveImpl211
        [ ("label", .i32 0)
        , ("L$0", .heapRef 1)
        , ("$algorithm", .ext (.algorithm 0))
        , ("$stepTicker", .ext (.flow "merged"))
        , ("this$0", .heapRef 0)
        , ("$clock", .ext (.clock 0)) ]
    ]
    statics := []
  }
  let hp0 : TglCoroHeap := {
    clockNow := nowVal
    clockNowThrows := clockNowThrows
    flowCollectSuspends := true
    completedGenerationTracker := tracker
    snapshotMadeCurrent := false
    snapshotRestored := false
    snapshotApplied := false
    snapshotChecked := false
    snapshotDisposed := false
  }
  {
    tasks := [
      { id := 1
        parent? := some 0
        contRef := 2
        programKey := "evolveImpl_2_1_1"
        status := .ready
        pendingResume := .ok (.ext .unitObj) },
      { id := 0
        parent? := none
        contRef := 99
        programKey := "parentUiJob"
        status := .suspended }
    ]
    jvmHeap := jh0
    heap := hp0
    suspendedSentinel := .ext .suspended
    cancelExVal := .ext .cancelEx
  }

/-- (2a) Normal multi-turn completion of `evolveImpl$2$1$1.invokeSuspend` via `runSchedule`:
- Turn 1 runs `Snapshot.withMutableSnapshot` (`makeCurrent`, appends `ComputationRecord(0, nowVal)`,
  `restoreCurrent`, `apply`, `check`, `dispose`) and suspends in `flow.collect` at `label = 1`.
- Turn 2 resumes `flow.collect` with `Unit`, completing `.completed (.ext .unitObj)`. -/
theorem tglCoro_evolveImpl_2_1_1_normalCompletion_appliesAndDisposesSnapshot
    (nowVal : UInt64) (tracker : List TglCoroRecord) (seedCell : Nat) (gensPerStep : UInt32) :
    let s0 := tglCoroStartSnapshotState nowVal false tracker seedCell gensPerStep
    ∃ sMid sEnd,
      runSchedule tglCoroSchedCfg [.stepTask 1] s0 = some sMid ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .suspended ∧
      runSchedule tglCoroSchedCfg
        [.stepTask 1, .deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1] s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) ∧
      sEnd.heap.completedGenerationTracker = tracker ++ [TglCoroRecord.mk 0 nowVal] ∧
      sEnd.heap.snapshotMadeCurrent = true ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotApplied = true ∧
      sEnd.heap.snapshotChecked = true ∧
      sEnd.heap.snapshotDisposed = true := by
  intro s0
  have hTurn1 : ∃ sMid, stepScheduler tglCoroSchedCfg s0 (.stepTask 1) = some sMid ∧
      (sMid.findTask? 1).map (fun t => t.status) = some .suspended ∧
      ∃ sEnd, runSchedule tglCoroSchedCfg
        [.deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1] sMid = some sEnd ∧
        (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) ∧
        sEnd.heap.completedGenerationTracker = tracker ++ [TglCoroRecord.mk 0 nowVal] ∧
        sEnd.heap.snapshotMadeCurrent = true ∧
        sEnd.heap.snapshotRestored = true ∧
        sEnd.heap.snapshotApplied = true ∧
        sEnd.heap.snapshotChecked = true ∧
        sEnd.heap.snapshotDisposed = true :=
    ⟨_, rfl, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hTurn1 with
    ⟨sMid, hStep1, hSusp, sEnd, hRest, hStat, hTrk, hmc, hres, happ, hchk, hdisp⟩
  refine ⟨sMid, sEnd, ?_, hSusp, ?_, hStat, hTrk, hmc, hres, happ, hchk, hdisp⟩
  · rw [runSchedule_cons, hStep1]; rfl
  · rw [runSchedule_cons, hStep1]; exact hRest

/-- (2b) Failure / cancellation unwind inside `Snapshot.withMutableSnapshot` via `runSchedule` and
the real lifted `TemporalGameOfLifeStateImpl_evolveImpl_2_1_1_invokeSuspend_handlers`:
when `Clock.now()` throws `cancelEx`, the inner `finally` runs `restoreCurrent`, the outer `catch`
sets the failure flag, and the outer `finally` runs `dispose` WITHOUT calling `apply` or `check`,
leaving `completedGenerationTracker` unmodified and terminating `.failed (.ext .cancelEx)`. -/
theorem tglCoro_evolveImpl_2_1_1_failureInsideSnapshot_restoresAndDisposesWithoutApply
    (nowVal : UInt64) (tracker : List TglCoroRecord) (seedCell : Nat) (gensPerStep : UInt32) :
    let s0 := tglCoroStartSnapshotState nowVal true tracker seedCell gensPerStep
    ∃ sEnd,
      runSchedule tglCoroSchedCfg [.stepTask 1] s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.completedGenerationTracker = tracker ∧
      sEnd.heap.snapshotMadeCurrent = true ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotApplied = false ∧
      sEnd.heap.snapshotChecked = false ∧
      sEnd.heap.snapshotDisposed = true :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- (2c) Structured `cancelTree 0` during `flow.collect` suspension (`label = 1`): after Turn 1
commits and disposes the snapshot and suspends in `flow.collect`, cancelling parent job `0` triggers
`coroThrowOnFailureHook` at `label = 1` (`ResultKt.throwOnFailure`), terminating
`.failed (.ext .cancelEx)` with the snapshot cleanly restored, applied, checked, and disposed. -/
theorem tglCoro_evolveImpl_2_1_1_cancelDuringFlowCollect
    (nowVal : UInt64) (tracker : List TglCoroRecord) (seedCell : Nat) (gensPerStep : UInt32) :
    let s0 := tglCoroStartSnapshotState nowVal false tracker seedCell gensPerStep
    ∃ sEnd,
      runSchedule tglCoroSchedCfg [.stepTask 1, .cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotApplied = true ∧
      sEnd.heap.snapshotChecked = true ∧
      sEnd.heap.snapshotDisposed = true := by
  let s0 := tglCoroStartSnapshotState nowVal false tracker seedCell gensPerStep
  have hSteps : ∃ sMid, stepScheduler tglCoroSchedCfg s0 (.stepTask 1) = some sMid ∧
      ∃ sEnd, runSchedule tglCoroSchedCfg [.cancelTree 0, .stepTask 1] sMid = some sEnd ∧
        (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
        (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
        sEnd.heap.snapshotRestored = true ∧
        sEnd.heap.snapshotApplied = true ∧
        sEnd.heap.snapshotChecked = true ∧
        sEnd.heap.snapshotDisposed = true :=
    ⟨_, rfl, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hSteps with ⟨sMid, hStep1, sEnd, hRest, hReq, hStat, hres, happ, hchk, hdisp⟩
  refine ⟨sEnd, ?_, hReq, hStat, hres, happ, hchk, hdisp⟩
  rw [runSchedule_cons, hStep1]; exact hRest

/-- (2d) Pre-entry cancellation via `cancelTree 0` before `evolveImpl$2$1$1` enters
`Snapshot.withMutableSnapshot`: `coroThrowOnFailureHook` throws at `label = 0` before any snapshot
is created, terminating `.failed (.ext .cancelEx)` with all snapshot flags `false`. -/
theorem tglCoro_evolveImpl_2_1_1_cancelBeforeSnapshotEntry
    (nowVal : UInt64) (tracker : List TglCoroRecord) (seedCell : Nat) (gensPerStep : UInt32) :
    let s0 := tglCoroStartSnapshotState nowVal false tracker seedCell gensPerStep
    ∃ sEnd,
      runSchedule tglCoroSchedCfg [.cancelTree 0, .stepTask 1] s0 = some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.heap.snapshotMadeCurrent = false ∧
      sEnd.heap.snapshotApplied = false ∧
      sEnd.heap.snapshotDisposed = false :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- Universal snapshot-safety theorem over `throwsInSnapshot : Bool`: whenever `evolveImpl$2$1$1`
enters `Snapshot.withMutableSnapshot`, `restoreCurrent` and `dispose` ALWAYS run, while `apply` and
`check` run if and only if no exception occurred inside the snapshot block. -/
theorem tglCoro_evolveImpl_2_1_1_snapshotSafety
    (throwsInSnapshot : Bool) (nowVal : UInt64) (tracker : List TglCoroRecord)
    (seedCell : Nat) (gensPerStep : UInt32) :
    let s0 := tglCoroStartSnapshotState nowVal throwsInSnapshot tracker seedCell gensPerStep
    let sched := if throwsInSnapshot then [.stepTask 1]
                 else [.stepTask 1, .deliverResume 1 (.ok (.ext .unitObj)), .stepTask 1]
    ∃ sEnd,
      runSchedule tglCoroSchedCfg sched s0 = some sEnd ∧
      sEnd.heap.snapshotMadeCurrent = true ∧
      sEnd.heap.snapshotRestored = true ∧
      sEnd.heap.snapshotDisposed = true ∧
      sEnd.heap.snapshotApplied = !throwsInSnapshot ∧
      sEnd.heap.snapshotChecked = !throwsInSnapshot := by
  cases throwsInSnapshot with
  | false =>
    rcases tglCoro_evolveImpl_2_1_1_normalCompletion_appliesAndDisposesSnapshot
      nowVal tracker seedCell gensPerStep with
      ⟨_, sEnd, _, _, hrun, _, _, hmc, hres, happ, hchk, hdisp⟩
    exact ⟨sEnd, hrun, hmc, hres, hdisp, happ, hchk⟩
  | true =>
    rcases tglCoro_evolveImpl_2_1_1_failureInsideSnapshot_restoresAndDisposesWithoutApply
      nowVal tracker seedCell gensPerStep with
      ⟨sEnd, hrun, _, _, hmc, hres, happ, hchk, hdisp⟩
    exact ⟨sEnd, hrun, hmc, hres, hdisp, happ, hchk⟩

end Algorithm.KotlinJvmVerification

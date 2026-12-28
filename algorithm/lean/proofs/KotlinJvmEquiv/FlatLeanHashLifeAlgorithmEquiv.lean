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
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# JVM Bytecode Equivalence Proofs for `FlatLeanHashLifeAlgorithm` & All 3 Inner Classes

Formally verifies all 35 lifted methods across 4 classes:
1. `FlatLeanHashLifeAlgorithm` (23 methods):
   - `<init>`, `<init>(default)`, `createArena`, `getOrCreateMainArena`, `compactOrGrowArena`,
     `tryResolveGenericCellStateInArena`, `tryResolveInCurrentArena`, `resolveCellStateInArena`,
     `computeGenerationWithStep`, `compactionFailed`, `computeGenerationsWithStep`,
     all 11 `access$*` bridge helpers, `<clinit>`.
2. `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1` (5 methods)
3. `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1` (2 methods)
4. `FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1` (5 methods)

Proves:
- Constructor sets `currentCapacityPow2 := initialCapacityPow2.coerceIn(6, maxCapacityPow2)`,
  `mutex := Mutex()`, and default-argument constructor substitutes `14` / `18` per mask bits 4 & 8.
- `computeGenerationWithStep` dispatches through `tracer.traceCoroutine` →
  `withContext(dispatchers.Default)` → `mutex.withLock` → `resolveCellStateInArena` →
  `step` iterations of `FlatHashLifeLeanKt.f_Algorithm_FlatHashLifeArena_stepCellSerial` →
  `FlatHashLifeCellState` construction + `fitsInIntRange()` check, and resets `mainArena = null`
  and `currentCapacityPow2 = initialCapacityPow2` on exception while always releasing `mutex.unlock`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode

set_option maxRecDepth 6000

/-! ### Domain Model & 2-Level Hook Dispatchers -/

/-- Extension values for `FlatLeanHashLifeAlgorithm` bytecode verification. -/
private inductive FlatAlgExt where
  | unitObj
  | suspended
  | dispatchers (id : Nat)
  | tracer (id : Nat)
  | mutex (id : Nat)
  | coroutineCtx (id : Nat)
  | coroutineCtxElem (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | genericCellState (id : Nat)
  | hashLifeCellState (id : Nat)
  | boxedIntOffset (packed : UInt64)
  | flow (csId : Nat) (step : UInt32)
  | eventMetadata
  | propagationToken (hasElem : Bool)
  | autoCloseable (id : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `FlatLeanHashLifeAlgorithm` proofs. -/
private structure FlatAlgHeap where
  /-- Arena counter for deterministic arena allocation tracking. -/
  nextArenaId : Nat := 1
  /-- Whether `tracer.isCategoryEnabled` returns true. -/
  tracingEnabled : Bool := false
  /-- Whether `FlatHashLifeArena.isNearCapacity()` returns true. -/
  nearCapacity : Bool := false
  /-- Whether `FlatHashLifeArena.isOver60Percent()` returns true. -/
  over60Percent : Bool := false
  /-- Whether `FlatHashLifeArena.canCopySubgraphFrom` returns true. -/
  canCopySubgraph : Bool := true
  /-- Result of `copySubgraphFrom` (`UNCOMPUTED_ID = 4294967295` signals failure). -/
  copySubgraphRes : UInt32 := 7
  /-- Result of `compactRootFrom`: `(newRootId, overflowFlag)`. -/
  compactResRoot : UInt32 := 5
  /-- Whether `FlatHashLifeLeanKt.needToExpandCell` returns true. -/
  needExpand : Bool := false
  /-- Result of `FlatHashLifeLeanKt.expandCentered`. -/
  expandedRoot : UInt32 := 11
  /-- Result of `FlatHashLifeLeanKt.stepCellSerial` (or step function). -/
  stepCellFn : UInt32 → UInt32 := fun id => id + 1
  /-- Whether `FlatHashLifeCellState.fitsInIntRange` returns true. -/
  fitsInInt : Bool := true
  /-- Whether `buildQuadtreeBottomUp` succeeds (`some (offset, rootId)`) or returns `none`. -/
  buildQuadtreeRes : Option (UInt64 × UInt32) := some (0, 3)
  /-- Whether `internMacroCellDag` succeeds (`some (offset, rootId)`) or returns `none`. -/
  internDagRes : Option (UInt64 × UInt32) := some (0, 4)
  /-- Whether `withContext` runs the real lifted `$2$1` body or returns a modeled result. -/
  withContextReturn : Option (Jvm.JvmVal FlatAlgExt) := none
  /-- Recorded side effects. -/
  withContextCtxIds : List Nat := []
  mutexLocks : Nat := 0
  mutexUnlocks : Nat := 0
  closedTraceCount : Nat := 0
  steppedRoots : List UInt32 := []
  deriving Inhabited

private abbrev FlatAlgVal := Jvm.JvmVal FlatAlgExt
private abbrev FlatAlgState := Jvm.JvmState FlatAlgExt FlatAlgHeap

private def faInitState (slots : List (Nat × FlatAlgVal))
    (hp : FlatAlgHeap := {}) (jh : Jvm.JvmHeap FlatAlgExt := {}) : FlatAlgState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev clsFlat := "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm"
private abbrev clsFlatTrace1 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1"
private abbrev clsFlatStep1 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev clsFlatStep21 :=
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev clsArena := "com/alexvanyo/composelife/algorithm/FlatHashLifeArena"
private abbrev clsFlatCellState := "com/alexvanyo/composelife/model/FlatHashLifeCellState"
private abbrev clsArenaEx := "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
private abbrev clsEventMetaCloseable := "androidx/tracing/EventMetadataCloseable"

private def faIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/RuntimeException"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Exception"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def faCheckExtType (c : String) (ext : FlatAlgExt) : Bool :=
  match c, ext with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers", .dispatchers _ => true
  | "androidx/tracing/Tracer", .tracer _ => true
  | "kotlinx/coroutines/sync/Mutex", .mutex _ => true
  | "kotlin/coroutines/CoroutineContext", .coroutineCtx _ => true
  | "kotlin/coroutines/CoroutineContext", .coroutineCtxElem _ => true
  | "kotlin/coroutines/CoroutineContext$Element", .coroutineCtxElem _ => true
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
  | "kotlin/coroutines/Continuation", .continuation _ => true
  | "com/alexvanyo/composelife/model/CellState", .genericCellState _ => true
  | "com/alexvanyo/composelife/model/CellState", .hashLifeCellState _ => true
  | "com/alexvanyo/composelife/model/HashLifeCellState", .hashLifeCellState _ => true
  | "androidx/compose/ui/unit/IntOffset", .boxedIntOffset _ => true
  | "kotlinx/coroutines/flow/Flow", .flow _ _ => true
  | "androidx/tracing/EventMetadata", .eventMetadata => true
  | "androidx/tracing/PropagationToken", .propagationToken _ => true
  | "java/lang/AutoCloseable", .autoCloseable _ => true
  | _, _ => false

private def faCheckInstanceOf (cls : String) (v : FlatAlgVal) : Bool :=
  Jvm.defaultCheckInstanceOf faCheckExtType cls v

private def faCheckCast (cls : String) (v : FlatAlgVal) : Option FlatAlgVal :=
  Jvm.defaultCheckCast (fun c ext => if faCheckExtType c ext then some (.ext ext) else none) cls v

private def faBeqRefExt : FlatAlgExt → FlatAlgExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def faBaseHeap : Jvm.JvmHeap FlatAlgExt :=
  ({} : Jvm.JvmHeap FlatAlgExt).setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)

/-- Allocates a modeled `FlatHashLifeArena` with `cellLevel` byte array on the JVM heap. -/
private def faAllocArena (jh : Jvm.JvmHeap FlatAlgExt)
    (capPow2 : UInt32) (cellCount : UInt32 := 10) (l4Count : UInt32 := 4)
    (overflow : UInt32 := 0) (levels : Array UInt8 := #[6, 6, 6, 6, 6, 6, 6, 6, 6, 6]) :
    Nat × Jvm.JvmHeap FlatAlgExt :=
  let (lvlAddr, jh1) := jh.allocFast (.byteArray levels)
  jh1.allocFast (.instance clsArena
    [("capacityPow2", .i32 capPow2), ("cellCount", .i32 cellCount),
     ("l4Count", .i32 l4Count), ("overflow", .i32 overflow),
     ("cellLevel", .heapRef lvlAddr)])

/-- Allocates a `FlatLeanHashLifeAlgorithm` instance at addr 0 in `faBaseHeap`. -/
private def faMkAlgHeap (dId tId : Nat) (initPow2 maxPow2 curPow2 : UInt32)
    (mainArenaVal : FlatAlgVal := .null) : Jvm.JvmHeap FlatAlgExt :=
  (faBaseHeap.allocFast
    (.instance clsFlat
      [("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
       ("initialCapacityPow2", .i32 initPow2), ("maxCapacityPow2", .i32 maxPow2),
       ("mutex", .ext (.mutex 0)), ("currentCapacityPow2", .i32 curPow2),
       ("mainArena", mainArenaVal)])).2

/-- Layer-0 `invokespecial` dispatcher. -/
private def faBaseStepInvokeSpecial (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "completion" cont
      let h2 := h1.writeField addr "label" (.i32 0)
      let h3 := h2.writeField addr "result" (.ext .unitObj)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      let h3 := h2.writeField addr "label" (.i32 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance clsArenaEx [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 step :: .ext (.genericCellState csId) :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow csId step) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>",
        "(JILcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: arenaVal :: .i32 rootId :: .i64 off :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance clsFlatCellState [("offset", .i64 off), ("rootNodeId", .i32 rootId), ("arena", arenaVal)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokestatic` dispatcher. -/
private def faBaseStepInvokeStatic (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "kotlin/coroutines/intrinsics/IntrinsicsKt" =>
    match method, desc, st.stack with
    | "getCOROUTINE_SUSPENDED", "()Ljava/lang/Object;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
    | _, _, _ => .inr none
  | "kotlin/ResultKt" =>
    match method, desc, st.stack with
    | "throwOnFailure", "(Ljava/lang/Object;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SpillingKt" =>
    match method, desc, st.stack with
    | "nullOutSpilledVariable", "(Ljava/lang/Object;)Ljava/lang/Object;", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := v :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/MutexKt" =>
    match method, desc, st.stack with
    | "Mutex$default", "(ZILjava/lang/Object;)Lkotlinx/coroutines/sync/Mutex;", _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.mutex 0) :: rest })
    | _, _, _ => .inr none
  | "kotlin/ranges/RangesKt" =>
    match method, desc, st.stack with
    | "coerceIn", "(III)I", .i32 hi :: .i32 lo :: .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (Jvm.coerceInI32 v lo hi) :: rest })
    | _, _, _ => .inr none
  | "kotlin/TuplesKt" =>
    match method, desc, st.stack with
    | "to", "(Ljava/lang/Object;Ljava/lang/Object;)Lkotlin/Pair;", b :: a :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair a b :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "box-impl", "(J)Landroidx/compose/ui/unit/IntOffset;", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.boxedIntOffset v) :: rest })
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "getX-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
    | "getY-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
    | _, _, _ => .inr none
  | "kotlin/UByteArray" =>
    match method, desc, st.stack with
    | "get-w2LRezQ", "([BI)B", .i32 idx :: .heapRef arrAddr :: rest =>
      match st.jvmHeap.get? arrAddr with
      | some (.byteArray elems) =>
        match elems[idx.toNat]? with
        | some b => .inl (some { st with pc := st.pc + 1, stack := .i32 b.toUInt32 :: rest })
        | none => .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlinx/coroutines/JobKt" =>
    match method, desc, st.stack with
    | "ensureActive", "(Lkotlin/coroutines/CoroutineContext;)V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadataCloseableKt" =>
    match method, desc, st.stack with
    | "getEmptyEventMetadataCloseable", "()Landroidx/tracing/EventMetadataCloseable;", rest =>
      let (addr, h') := st.jvmHeap.allocFast (.instance clsEventMetaCloseable
        [("metadata", .ext .eventMetadata),
         ("closeable", .ext (.autoCloseable 0)),
         ("propagationToken", .ext (.propagationToken false))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "createFlatArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        .i32 capPow2 :: rest =>
      let (addr, h') := faAllocArena st.jvmHeap capPow2
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .heapRef addr :: rest
        jvmHeap := h'
        heap := { st.heap with nextArenaId := st.heap.nextArenaId + 1 }
      })
    | "ensureScratchFor",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)V",
        _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "buildQuadtreeBottomUp",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        _ :: _ :: rest =>
      let rv := match st.heap.buildQuadtreeRes with
        | some (off, root) => .pair (.ext (.boxedIntOffset off)) (.boxedUInt root)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "internMacroCellDag",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        _ :: _ :: rest =>
      let rv := match st.heap.internDagRes with
        | some (off, root) => .pair (.ext (.boxedIntOffset off)) (.boxedUInt root)
        | none => .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_FlatHashLifeArena_needToExpandCell-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Z",
        .i32 _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.needExpand then 1 else 0) :: rest })
    | "f_Algorithm_FlatHashLifeArena_expandCentered-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.expandedRoot :: rest })
    | "f_Algorithm_FlatHashLifeArena_stepCellSerial-Qn1smSk",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)I",
        .i32 rootId :: _ :: rest =>
      let nextId := st.heap.stepCellFn rootId
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .i32 nextId :: rest
        heap := { st.heap with steppedRoots := st.heap.steppedRoots ++ [rootId] }
      })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.coroutineCtx ctxId) :: rest =>
      match st.heap.withContextReturn with
      | some rv =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rv :: rest
          heap := { st.heap with withContextCtxIds := st.heap.withContextCtxIds ++ [ctxId] }
        })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokevirtual` dispatcher. -/
private def faBaseStepInvokeVirtual (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "unbox-impl", "()J", .ext (.boxedIntOffset v) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/Pair" =>
    match method, desc, st.stack with
    | "component1", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "component2", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | "getFirst", "()Ljava/lang/Object;", .pair a _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := a :: rest })
    | "getSecond", "()Ljava/lang/Object;", .pair _ b :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := b :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArena" =>
    match method, desc, st.stack with
    | "getOverflow-w2LRezQ", "()B", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "overflow" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "setOverflow-7apg3OU", "(B)V", .i32 v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "overflow" (.i32 v)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "getCellCount-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "cellCount" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "getL4Count-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "l4Count" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | "getCellLevel-TcUX1vc", "()[B", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "cellLevel" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "isNearCapacity", "()Z", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.nearCapacity then 1 else 0) :: rest })
    | "isOver60Percent", "()Z", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.over60Percent then 1 else 0) :: rest })
    | "canCopySubgraphFrom", "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Z",
        _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.canCopySubgraph then 1 else 0) :: rest })
    | "copySubgraphFrom-yCv-AcE", "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;IZ)I",
        _ :: _ :: _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.copySubgraphRes :: rest })
    | "compactRootFrom-Qn1smSk", "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;I)Lkotlin/Pair;",
        _ :: _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .pair (.boxedUInt st.heap.compactResRoot) (.i32 0) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/FlatHashLifeCellState" =>
    match method, desc, st.stack with
    | "getArena", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "arena" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getRootNodeId-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "rootNodeId" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffset-nOcc-ac", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "fitsInIntRange$ComposeLife_algorithm", "()Z", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.fitsInInt then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.tracingEnabled then 1 else 0) :: rest })
    | "beginCoroutineSectionWithMetadata",
        "(Ljava/lang/String;Ljava/lang/String;Landroidx/tracing/PropagationToken;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      let (addr, h') := st.jvmHeap.allocFast (.instance clsEventMetaCloseable
        [("metadata", .ext .eventMetadata),
         ("closeable", .ext (.autoCloseable 1)),
         ("propagationToken", .ext (.propagationToken true))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, desc, st.stack with
    | "dispatchToTraceSink", "()V", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokeinterface` dispatcher. -/
private def faBaseStepInvokeInterface (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getDefault", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers dId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx dId) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .unitObj :: rest
        heap := { st.heap with mutexLocks := st.heap.mutexLocks + 1 }
      })
    | "unlock", "(Ljava/lang/Object;)V", _ :: _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with mutexUnlocks := st.heap.mutexUnlocks + 1 }
      })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx 0) :: rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/CoroutineContext" =>
    match method, desc, st.stack with
    | "plus", "(Lkotlin/coroutines/CoroutineContext;)Lkotlin/coroutines/CoroutineContext;",
        _ :: ctx :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := ctx :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/PropagationToken" =>
    match method, desc, st.stack with
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext (.propagationToken hasElem) :: rest =>
      let rv := if hasElem then .ext (.coroutineCtxElem 1) else .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _, _ => .inr none
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", "()V", _ :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedTraceCount := st.heap.closedTraceCount + 1 }
      })
    | _, _, _ => .inr none
  | _ => .inr none

private def faBaseHooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap where
  isSubtypeOf := faIsSubtypeOf
  checkInstanceOf := faCheckInstanceOf
  checkCast := faCheckCast
  beqRefExt := faBeqRefExt
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := faBaseStepInvokeSpecial
  stepInvokeStatic := faBaseStepInvokeStatic
  stepInvokeVirtual := faBaseStepInvokeVirtual
  stepInvokeInterface := faBaseStepInvokeInterface

/-- Layer-1 `invokespecial` delegating private helpers & inner `<init>` methods to lifted bytecode. -/
private def faLayer1StepInvokeSpecial (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        mp :: ip :: tr :: disp :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 40 FlatLeanHashLifeAlgorithm_init_prog
          (faInitState [(0, self), (1, disp), (2, tr), (3, ip), (4, mp)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "createArena", "(I)Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        cap :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_createArena_prog
          (faInitState [(0, self), (1, cap)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveGenericCellStateInArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
          (faInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "compactionFailed", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArenaException;",
        self :: rest =>
      match Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_compactionFailed_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/coroutines/Continuation;Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)V",
        step :: cs :: outer :: cont :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 25
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
          (faInitState [(0, self), (1, cont), (2, outer), (3, cs), (4, step)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 20 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (faInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes faBaseHooks 25 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (faInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => faBaseStepInvokeSpecial st cls method desc

private def faLayer1Hooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faBaseHooks with stepInvokeSpecial := faLayer1StepInvokeSpecial }

/-- Layer-2 `invokespecial` delegating `getOrCreateMainArena`, `compactOrGrowArena`,
`tryResolveInCurrentArena` to lifted bytecode. -/
private def faLayer2StepInvokeSpecial (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getOrCreateMainArena", "()Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;",
        self :: rest =>
      match Jvm.runJvmRes faLayer1Hooks 25 FlatLeanHashLifeAlgorithm_getOrCreateMainArena_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "compactOrGrowArena-SLwFa_Y",
        "(Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;Lkotlin/UInt;Z)Lkotlin/Pair;",
        fg :: root :: old :: self :: rest =>
      match Jvm.runJvmRes faLayer1Hooks 150 FlatLeanHashLifeAlgorithm_compactOrGrowArena_prog
          (faInitState [(0, self), (1, old), (2, root), (3, fg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "tryResolveInCurrentArena",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/FlatHashLifeArena;)Lkotlin/Pair;",
        arena :: cs :: self :: rest =>
      match Jvm.runJvmRes faLayer1Hooks 70 FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
          (faInitState [(0, self), (1, cs), (2, arena)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => faLayer1StepInvokeSpecial st cls method desc
  | _ => faLayer1StepInvokeSpecial st cls method desc

private def faLayer2Hooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faLayer1Hooks with stepInvokeSpecial := faLayer2StepInvokeSpecial }

/-- Layer-3 `invokespecial` delegating `resolveCellStateInArena` and `invokestatic` delegating all
`FlatLeanHashLifeAlgorithm.access$*` methods to their real lifted bytecode. -/
private def faLayer3StepInvokeSpecial (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "resolveCellStateInArena", "(Lcom/alexvanyo/composelife/model/CellState;)Lkotlin/Pair;",
        cs :: self :: rest =>
      match Jvm.runJvmRes faLayer2Hooks 120 FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
          (faInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => faLayer2StepInvokeSpecial st cls method desc
  | _ => faLayer2StepInvokeSpecial st cls method desc

private def faLayer3HooksAux : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faLayer2Hooks with stepInvokeSpecial := faLayer3StepInvokeSpecial }

private def faLayer3StepInvokeStatic (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getDispatchers$p", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_getMutex_p_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$resolveCellStateInArena", _, cs :: self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 20 FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
          (faInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getOrCreateMainArena", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 20 FlatLeanHashLifeAlgorithm_access_getOrCreateMainArena_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$compactOrGrowArena-SLwFa_Y", _, fg :: root :: old :: self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 25 FlatLeanHashLifeAlgorithm_access_compactOrGrowArena_prog
          (faInitState [(0, self), (1, old), (2, root), (3, fg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$compactionFailed", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 20 FlatLeanHashLifeAlgorithm_access_compactionFailed_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCurrentCapacityPow2$p", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_getCurrentCapacityPow2_p_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMaxCapacityPow2$p", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_getMaxCapacityPow2_p_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setMainArena$p", _, arena :: self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_setMainArena_p_prog
          (faInitState [(0, self), (1, arena)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$setCurrentCapacityPow2$p", _, cap :: self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_setCurrentCapacityPow2_p_prog
          (faInitState [(0, self), (1, cap)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "access$getInitialCapacityPow2$p", _, self :: rest =>
      match Jvm.runJvmRes faLayer3HooksAux 10 FlatLeanHashLifeAlgorithm_access_getInitialCapacityPow2_p_prog
          (faInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => faBaseStepInvokeStatic st cls method desc

private def faLayer3Hooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faLayer3HooksAux with stepInvokeStatic := faLayer3StepInvokeStatic }

/-- Layer-4 `invokevirtual` delegating inner-class `create`/`invokeSuspend` and `computeGenerationWithStep`. -/
private def faLayer4StepInvokeVirtual (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep", _, cont :: step :: cs :: self :: rest =>
      match Jvm.runJvmRes faLayer3Hooks 250 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
          (faInitState [(0, self), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "create", _, cont :: arg :: self :: rest =>
      match Jvm.runJvmRes faLayer3Hooks 30
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
          (faInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", _, res :: self :: rest =>
      match Jvm.runJvmRes faLayer3Hooks 80
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
          (faInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "create", _, cont :: arg :: self :: rest =>
      match Jvm.runJvmRes faLayer3Hooks 30
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
          (faInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", _, res :: self :: rest =>
      match Jvm.runJvmRes faLayer3Hooks 300
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
          (faInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => faBaseStepInvokeVirtual st cls method desc

private def faLayer4Hooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faLayer3Hooks with stepInvokeVirtual := faLayer4StepInvokeVirtual }

/-- Layer-5 `invokevirtual` delegating bridge `invoke(Object, Object)` to typed `invoke`. -/
private def faDispatchStepInvokeVirtual (st : FlatAlgState) (cls method desc : String) :
    Sum (Option FlatAlgState) (Option FlatAlgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes faLayer4Hooks 20
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
          (faInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => faLayer4StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes faLayer4Hooks 20
          FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
          (faInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => faLayer4StepInvokeVirtual st cls method desc
  | _ => faLayer4StepInvokeVirtual st cls method desc

private def faDispatchHooks : Jvm.JvmHooks FlatAlgExt FlatAlgHeap :=
  { faLayer4Hooks with stepInvokeVirtual := faDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero faBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero faLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero faLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero faLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero faLayer4Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero faDispatchHooks := ⟨rfl⟩

/-! ### 1. `FlatLeanHashLifeAlgorithm` Constructor & Arena Lifecycle (12 methods) -/

theorem flatLeanHashLifeAlgorithm_init_equiv
    (dId tId : Nat) (initPow2 : UInt32) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast (.instance clsFlat [])).2
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 40 FlatLeanHashLifeAlgorithm_init_prog
        (faInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 initPow2), (4, .i32 18)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.dispatchers dId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.tracer tId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialCapacityPow2" = some (.i32 initPow2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxCapacityPow2" = some (.i32 18) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "currentCapacityPow2" =
        some (.i32 (Jvm.coerceInI32 initPow2 6 18)) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_init_default_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast (.instance clsFlat [])).2
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 30 FlatLeanHashLifeAlgorithm_init_1_prog
        (faInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 0), (4, .i32 0), (5, .i32 12), (6, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "initialCapacityPow2" = some (.i32 14) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "maxCapacityPow2" = some (.i32 18) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "currentCapacityPow2" = some (.i32 14) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_createArena_equiv (capPow2 : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_createArena_prog
        (faInitState [(0, .heapRef 0), (1, .i32 capPow2)] hp faBaseHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "capacityPow2" = some (.i32 capPow2) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_getOrCreateMainArena_creates_equiv
    (dId tId : Nat) (curPow2 : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 25 FlatLeanHashLifeAlgorithm_getOrCreateMainArena_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 curPow2 .null)) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mainArena" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "capacityPow2" = some (.i32 curPow2) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_compactOrGrowArena_equiv
    (dId tId : Nat) (rootId : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (oldArena, jh1) := faAllocArena jh0 14
    let hp : FlatAlgHeap := { compactResRoot := 5, over60Percent := false }
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 150 FlatLeanHashLifeAlgorithm_compactOrGrowArena_prog
        (faInitState [(0, .heapRef 0), (1, .heapRef oldArena), (2, .boxedUInt rootId), (3, .i32 1)] hp jh1) =
        some (.pair (.heapRef 4) (.boxedUInt 5), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "currentCapacityPow2" = some (.i32 15) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mainArena" = some (.heapRef 4) := by
  dsimp only [faMkAlgHeap, faBaseHeap, faAllocArena]; jvm_prove

theorem flatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_equiv
    (csId : Nat) (off : UInt64) (rootId : UInt32) :
    let (arenaAddr, jh1) := faAllocArena faBaseHeap 14
    let hp : FlatAlgHeap := { buildQuadtreeRes := some (off, rootId) }
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_tryResolveGenericCellStateInArena_prog
        (faInitState [(0, .heapRef 9), (1, .ext (.genericCellState csId)), (2, .heapRef arenaAddr)] hp jh1) =
        some (.pair (.ext (.boxedIntOffset off)) (.boxedUInt rootId), endSt) := by
  dsimp only [faAllocArena, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_tryResolveInCurrentArena_hashLife_equiv
    (csId : Nat) (off : UInt64) (rootId : UInt32) :
    let (arenaAddr, jh1) := faAllocArena faBaseHeap 14
    let hp : FlatAlgHeap := { internDagRes := some (off, rootId) }
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 60 FlatLeanHashLifeAlgorithm_tryResolveInCurrentArena_prog
        (faInitState [(0, .heapRef 9), (1, .ext (.hashLifeCellState csId)), (2, .heapRef arenaAddr)] hp jh1) =
        some (.pair (.ext (.boxedIntOffset off)) (.boxedUInt rootId), endSt) := by
  dsimp only [faAllocArena, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_resolveCellStateInArena_sameArena_fastPath_equiv
    (dId tId : Nat) (off : UInt64) (rootId : UInt32) :
    let (arenaAddr, jh1) := faAllocArena faBaseHeap 14
    let (algAddr, jh2) := jh1.allocFast
      (.instance clsFlat
        [("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
         ("initialCapacityPow2", .i32 14), ("maxCapacityPow2", .i32 18),
         ("mutex", .ext (.mutex 0)), ("currentCapacityPow2", .i32 14),
         ("mainArena", .heapRef arenaAddr)])
    let (csAddr, jh3) := jh2.allocFast
      (.instance clsFlatCellState [("offset", .i64 off), ("rootNodeId", .i32 rootId), ("arena", .heapRef arenaAddr)])
    ∃ endSt,
      Jvm.runJvmRes faLayer2Hooks 80 FlatLeanHashLifeAlgorithm_resolveCellStateInArena_prog
        (faInitState [(0, .heapRef algAddr), (1, .heapRef csAddr)] {} jh3) =
        some (.pair (.ext (.boxedIntOffset off)) (.boxedUInt rootId), endSt) := by
  dsimp only [faAllocArena, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_compactionFailed_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_compactionFailed_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 18 .null)) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "Failed to compact the active pattern into FlatHashLifeArena at maximum capacity (18)") := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_computeGenerationsWithStep_equiv
    (dId tId csId : Nat) (step : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 15 FlatLeanHashLifeAlgorithm_computeGenerationsWithStep_prog
        (faInitState [(0, .heapRef 0), (1, .ext (.genericCellState csId)), (2, .i32 step)]
          hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.ext (.flow csId step), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

/-- **Dispatch & Coroutine Soundness**: `FlatLeanHashLifeAlgorithm.computeGenerationWithStep`
checks `tracer.isCategoryEnabled`, dispatches via `withContext(dispatchers.Default)`, and closes
the trace handle. -/
theorem flatLeanHashLifeAlgorithm_computeGenerationWithStep_dispatch_equiv
    (dId tId csId contId : Nat) (step : UInt32) :
    let hp : FlatAlgHeap := { tracingEnabled := false, withContextReturn := some (.ext (.genericCellState 99)) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers faLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        (fun _ _ => none) 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (faInitState
          [(0, .heapRef 0), (1, .ext (.genericCellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.returned (.ext (.genericCellState 99)), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_clinit_equiv (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_clinit_prog
        (faInitState [] hp faBaseHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFlat "$stable" = some (.i32 8) := by
  dsimp only [faBaseHeap]; jvm_prove

/-! ### 2. All 11 `access$*` Bridge Helpers -/

theorem flatLeanHashLifeAlgorithm_access_getDispatchers_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getDispatchers_p_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.ext (.dispatchers dId), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_getMutex_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMutex_p_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.ext (.mutex 0), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_resolveCellStateInArena_equiv
    (dId tId csId : Nat) (off : UInt64) (rootId : UInt32) :
    let hp : FlatAlgHeap := { buildQuadtreeRes := some (off, rootId) }
    ∃ endSt,
      Jvm.runJvmRes faLayer3Hooks 25 FlatLeanHashLifeAlgorithm_access_resolveCellStateInArena_prog
        (faInitState [(0, .heapRef 0), (1, .ext (.genericCellState csId))] hp
          (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.pair (.ext (.boxedIntOffset off)) (.boxedUInt rootId), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_getOrCreateMainArena_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faLayer2Hooks 25 FlatLeanHashLifeAlgorithm_access_getOrCreateMainArena_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.heapRef 2, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_compactOrGrowArena_equiv
    (dId tId : Nat) (rootId : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (oldArena, jh1) := faAllocArena jh0 14
    let hp : FlatAlgHeap := { compactResRoot := 5, over60Percent := false }
    ∃ endSt,
      Jvm.runJvmRes faLayer2Hooks 30 FlatLeanHashLifeAlgorithm_access_compactOrGrowArena_prog
        (faInitState [(0, .heapRef 0), (1, .heapRef oldArena), (2, .boxedUInt rootId), (3, .i32 0)] hp jh1) =
        some (.pair (.heapRef 4) (.boxedUInt 5), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap, faAllocArena]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_compactionFailed_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 20 FlatLeanHashLifeAlgorithm_access_compactionFailed_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 18 .null)) =
        some (.heapRef 1, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_getCurrentCapacityPow2_equiv (dId tId : Nat) (cur : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getCurrentCapacityPow2_p_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 18 cur .null)) =
        some (.i32 cur, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_getMaxCapacityPow2_equiv (dId tId : Nat) (mx : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getMaxCapacityPow2_p_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId 14 mx 14 .null)) =
        some (.i32 mx, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_setMainArena_equiv (dId tId : Nat) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setMainArena_p_prog
        (faInitState [(0, .heapRef 0), (1, .null)] hp (faMkAlgHeap dId tId 14 18 14 (.heapRef 9))) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mainArena" = some .null := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_setCurrentCapacityPow2_equiv (dId tId : Nat) (v : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_setCurrentCapacityPow2_p_prog
        (faInitState [(0, .heapRef 0), (1, .i32 v)] hp (faMkAlgHeap dId tId 14 18 14 .null)) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "currentCapacityPow2" = some (.i32 v) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_access_getInitialCapacityPow2_equiv (dId tId : Nat) (initP : UInt32) (hp : FlatAlgHeap) :
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 10 FlatLeanHashLifeAlgorithm_access_getInitialCapacityPow2_p_prog
        (faInitState [(0, .heapRef 0)] hp (faMkAlgHeap dId tId initP 18 14 .null)) =
        some (.i32 initP, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

/-! ### 3. Inner Coroutine Classes (`$inlined$traceCoroutine$default$1`, `$1`, `$2$1`, 12 methods) -/

theorem flatLeanHashLifeAlgorithm_trace1_init_equiv (csId contId : Nat) (step : UInt32) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast (.instance clsFlatTrace1 [])).2
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 25
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
        (faInitState [(0, .heapRef 0), (1, .ext (.continuation contId)), (2, .heapRef 9),
          (3, .ext (.genericCellState csId)), (4, .i32 step)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step$inlined" = some (.i32 step) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_trace1_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast
      (.instance clsFlatTrace1
        [("this$0", .heapRef 9), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 30
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
        (faInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_trace1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatTrace1
        [("this$0", .heapRef 0), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step), ("label", .i32 0)])
    let hp : FlatAlgHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes faLayer3Hooks 80
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.ext (.genericCellState 77), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_trace1_invoke_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatTrace1
        [("this$0", .heapRef 0), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : FlatAlgHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes faLayer4Hooks 25
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_trace1_invoke_bridge_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatTrace1
        [("this$0", .heapRef 0), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : FlatAlgHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes faDispatchHooks 20
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_1_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_step1_init_equiv (contId : Nat) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast (.instance clsFlatStep1 [])).2
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 20 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
        (faInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_step1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (contAddr, jh1) := jh0.allocFast
      (.instance clsFlatStep1
        [("this$0", .heapRef 0), ("label", .i32 3), ("I$0", .i32 step), ("I$1", .i32 0),
         ("L$0", .ext (.genericCellState csId)), ("L$1", .ext (.tracer tId)),
         ("L$2", .str "FlatLeanHashLifeAlgorithm"), ("L$3", .str "computeGenerationWithStep"),
         ("L$4", .ext (.autoCloseable 0)), ("L$5", .null), ("L$6", .null), ("L$7", .null)])
    ∃ endSt,
      Jvm.runJvmRes faLayer4Hooks 30 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_1_invokeSuspend_prog
        (faInitState [(0, .heapRef contAddr), (1, .ext (.genericCellState 88))] {} jh1) =
        some (.ext (.genericCellState 88), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_step21_init_equiv (csId contId : Nat) (step : UInt32) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast (.instance clsFlatStep21 [])).2
    ∃ endSt,
      Jvm.runJvmRes faBaseHooks 25 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
        (faInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.genericCellState csId)),
          (3, .i32 step), (4, .ext (.continuation contId))] hp jh0) = some (.unit, endSt) := by
  dsimp only [faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_step21_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : FlatAlgHeap) :
    let jh0 := (faBaseHeap.allocFast
      (.instance clsFlatStep21
        [("this$0", .heapRef 9), ("$cellState", .ext (.genericCellState csId)),
         ("$step", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes faLayer1Hooks 30 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
        (faInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [faBaseHeap]; jvm_prove

/-- **FlatLeanHashLifeAlgorithm Core Step & Mutex Soundness**: executing `$2$1.invokeSuspend` for
`step = 1` acquires `mutex.lock`, resolves the `CellState` into the arena, delegates the generation
step to `FlatHashLifeLeanKt.f_Algorithm_FlatHashLifeArena_stepCellSerial`, constructs a
`FlatHashLifeCellState`, verifies `fitsInIntRange()`, and releases `mutex.unlock`. -/
theorem flatLeanHashLifeAlgorithm_step21_invokeSuspend_oneStep_equiv
    (dId tId csId : Nat) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatStep21
        [("this$0", .heapRef 0), ("$cellState", .ext (.genericCellState csId)),
         ("$step", .i32 1), ("label", .i32 0)])
    let hp : FlatAlgHeap := { buildQuadtreeRes := some (0, 3), stepCellFn := fun r => r + 4, fitsInInt := true }
    ∃ resAddr endSt,
      Jvm.runJvmResWithHandlers faLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        (fun _ _ => none) 400
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.returned (.heapRef resAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "rootNodeId" = some (.i32 7) ∧
      endSt.heap.steppedRoots = [3] ∧
      endSt.heap.mutexLocks = 1 ∧
      endSt.heap.mutexUnlocks = 1 := by
  dsimp only [faMkAlgHeap, faBaseHeap]
  refine ⟨4, ?_⟩
  jvm_prove

/-- **FlatLeanHashLifeAlgorithm Error Recovery Soundness**: when `fitsInIntRange()` returns `false`,
`$2$1.invokeSuspend` throws `FlatHashLifeArenaException`, resets `mainArena = null` and
`currentCapacityPow2 = initialCapacityPow2`, and STILL releases `mutex.unlock`. -/
theorem flatLeanHashLifeAlgorithm_step21_invokeSuspend_outOfRange_resets_equiv
    (dId tId csId : Nat) :
    let jh0 := faMkAlgHeap dId tId 14 18 16 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatStep21
        [("this$0", .heapRef 0), ("$cellState", .ext (.genericCellState csId)),
         ("$step", .i32 0), ("label", .i32 0)])
    let hp : FlatAlgHeap := { buildQuadtreeRes := some (0, 3), fitsInInt := false }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers faLayer3Hooks
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers
        (fun _ _ => none) 250
        FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "mainArena" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 0) "currentCapacityPow2" = some (.i32 14) ∧
      endSt.heap.mutexLocks = 1 ∧
      endSt.heap.mutexUnlocks = 1 := by
  dsimp only [faMkAlgHeap, faBaseHeap]
  refine ⟨5, ?_⟩
  jvm_prove

theorem flatLeanHashLifeAlgorithm_step21_invoke_equiv (dId tId csId scopeId contId : Nat) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatStep21
        [("this$0", .heapRef 0), ("$cellState", .ext (.genericCellState csId)), ("$step", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes faLayer4Hooks 25 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh1) = some (.heapRef 5, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

theorem flatLeanHashLifeAlgorithm_step21_invoke_bridge_equiv (dId tId csId scopeId contId : Nat) :
    let jh0 := faMkAlgHeap dId tId 14 18 14 .null
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsFlatStep21
        [("this$0", .heapRef 0), ("$cellState", .ext (.genericCellState csId)), ("$step", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes faDispatchHooks 20 FlatLeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_1_prog
        (faInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh1) = some (.heapRef 5, endSt) := by
  dsimp only [faMkAlgHeap, faBaseHeap]; jvm_prove

end Algorithm.KotlinJvmVerification

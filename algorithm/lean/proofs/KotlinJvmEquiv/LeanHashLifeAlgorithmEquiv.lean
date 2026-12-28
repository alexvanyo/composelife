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

import KotlinJvmBytecode

/-!
# Formal JVM Bytecode Verification of `LeanHashLifeAlgorithm`

Verifies all 60 lifted methods across `LeanHashLifeAlgorithm` (45 methods) and its 4 inner classes
(15 methods):
- Primary and default (`256`/`1024`) constructors initializing all 5 caches, reusable query wrapper,
  and all 8 pre-allocated Lean callback lambdas
- `makeCanonical` & `$default` delegating to `MacroCellLeanKt.f_Algorithm_canonicalizeMacroCellWith`
- `Level4Node.computeNextGeneration` & `$default` (cache hit via `level4NodeMap` and uncached
  delegation to `MacroCellLeanKt.f_Algorithm_stepLevel4Node`)
- `CellNode.computeNextGeneration` & `$default` (cache hit via `cellNodeMap.getWithQuery` and
  uncached delegation to `MacroCellLeanKt.f_Algorithm_stepCellNodeWith`)
- `computeNextGenerationMemoized` delegating to `leafNodeMap`
- `computeGenerationWithStepImpl` delegating to `MacroCellLeanKt.f_Algorithm_computeGenerationStep`
  and pruning all 5 caches with `PruneThresholds.getOldestMacroToKeep` / `getOldestLeafToKeep`
- `computeGenerationWithStep` (coroutine dispatch via `withContext(dispatchers.Default)` & tracing)
- `computeGenerationsWithStep` delegating to `GameOfLifeAlgorithm`
- All 20 synthetic lambdas (`canonicalCellNodeMap`, `canonicalLevel4NodeMap`, `cellNodeMap`,
  `internLevel4Lambda`, `findExistingCellLambda`, `canonicalizeSubnodeLambda`, `internCellLambda`,
  `stepLevel4Lambda`, `stepCellLambda`, `computeLeafMemoizedLambda`, `level4NodeMap`, `leafNodeMap`,
  `stepPreparedLambda`, `computeGenerationWithStepImpl$lambda$0`)
- All 12 `access$*` bridge helpers and `<clinit>`
- All 4 inner classes (`$inlined$traceCoroutine$default$1`, `$1`, `$2$1`, `$computeNextGeneration$2$1`)
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.JvmVerification
open Algorithm.KotlinJvmBytecode

private inductive LhaExt where
  | suspended
  | unitObj
  | emptyCloseable
  | dispatchers (id : Nat)
  | tracer (id : Nat)
  | mutex (id : Nat)
  | coroutineCtx (id : Nat)
  | coroutineCtxElem (id : Nat)
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | genericCellState (id : Nat)
  | flow (csId : Nat) (step : UInt32)
  | eventMetadata
  | propagationToken (hasElem : Bool)
  | autoCloseable (id : Nat)
  | equivalence
  | wrapper (node : Nat)
  | lambda (tag : String)
  deriving DecidableEq, Repr

private structure LhaHeap where
  tracingEnabled : Bool := false
  withContextReturn : Option (Jvm.JvmVal LhaExt) := none
  withContextCtxIds : List Nat := []
  closedTraceCount : Nat := 0
  mutexLocks : Nat := 0
  mutexUnlocks : Nat := 0
  prunedCaches : List (String × UInt64) := []
  mapLookupRes : Option (Jvm.JvmVal LhaExt) := none
  cacheCellCanonRes : Option (Jvm.JvmVal LhaExt) := none
  cacheL4CanonRes : Option (Jvm.JvmVal LhaExt) := none
  cacheCellStepRes : Option (Jvm.JvmVal LhaExt) := none
  cacheL4StepRes : UInt64 := 0
  cacheLeafStepRes : UInt32 := 0
  leanCanonicalRes : Option (Jvm.JvmVal LhaExt) := none
  leanStepL4Res : UInt64 := 0
  leanStepCellRes : Option (Jvm.JvmVal LhaExt) := none
  leanStepStateRes : Option (Jvm.JvmVal LhaExt) := none
  leanBatchFinalOffX : UInt32 := 0
  leanBatchFinalOffY : UInt32 := 0
  leanBatchFinalCell : Option (Jvm.JvmVal LhaExt) := none
  leanBatchOldestMacro : UInt64 := 0
  leanBatchOldestLeaf : UInt64 := 0
  leafCompFn : UInt64 → UInt32 := fun _ => 0

private abbrev LhaVal := Jvm.JvmVal LhaExt
private abbrev LhaState := Jvm.JvmState LhaExt LhaHeap

private def lhaInitState (slots : List (Nat × LhaVal)) (hp : LhaHeap := {})
    (jh : Jvm.JvmHeap LhaExt := {}) : LhaState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev clsLeanHl := "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm"
private abbrev clsLhaTrace1 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1"
private abbrev clsLhaStep1 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev clsLhaStep21 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev clsLhaNext21 :=
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1"
private abbrev clsCache := "com/alexvanyo/composelife/algorithm/Cache"
private abbrev clsLongIntCache := "com/alexvanyo/composelife/algorithm/LongIntCache"
private abbrev clsObjectLongCache := "com/alexvanyo/composelife/algorithm/ObjectLongCache"
private abbrev clsReusableWrapper := "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper"
private abbrev clsHlCellState := "com/alexvanyo/composelife/model/HashLifeCellState"
private abbrev clsHlStepState := "com/alexvanyo/composelife/model/HashLifeStepState"
private abbrev clsStepBatchRes := "com/alexvanyo/composelife/model/StepBatchResult"
private abbrev clsPruneThresholds := "com/alexvanyo/composelife/model/PruneThresholds"
private abbrev clsCellNode := "com/alexvanyo/composelife/model/MacroCell$CellNode"
private abbrev clsLevel4Node := "com/alexvanyo/composelife/model/MacroCell$Level4Node"
private abbrev clsEventMetaCloseable := "androidx/tracing/EventMetadataCloseable"
private abbrev clsMap := "java/util/Map"

private def lhaIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/model/MacroCell$CellNode",
      "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node",
      "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper",
      "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1",
      "kotlin/jvm/functions/Function0"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def lhaCheckExtType (c : String) (ext : LhaExt) : Bool :=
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
  | "kotlinx/coroutines/flow/Flow", .flow _ _ => true
  | "androidx/tracing/EventMetadata", .eventMetadata => true
  | "androidx/tracing/PropagationToken", .propagationToken _ => true
  | "java/lang/AutoCloseable", .autoCloseable _ => true
  | "java/lang/AutoCloseable", .emptyCloseable => true
  | "androidx/tracing/EmptyCloseable", .emptyCloseable => true
  | "com/alexvanyo/composelife/algorithm/Equivalence", .equivalence => true
  | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper", .wrapper _ => true
  | "com/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper", .wrapper _ => true
  | "kotlin/jvm/functions/Function0", .lambda _ => true
  | "kotlin/jvm/functions/Function1", .lambda _ => true
  | _, _ => false

private def lhaCheckInstanceOf (cls : String) (v : LhaVal) : Bool :=
  Jvm.defaultCheckInstanceOf lhaCheckExtType cls v

private def lhaCheckCast (cls : String) (v : LhaVal) : Option LhaVal :=
  Jvm.defaultCheckCast (fun c ext => if lhaCheckExtType c ext then some (.ext ext) else none) cls v

private def lhaBeqRefExt : LhaExt → LhaExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def lhaBaseHeap : Jvm.JvmHeap LhaExt :=
  let h0 : Jvm.JvmHeap LhaExt := {}
  let h1 := h0.setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)
  h1.setStatic "androidx/tracing/EmptyCloseable" "INSTANCE" (.ext .emptyCloseable)

/-- Allocates caches at addrs 0..4, `cellNodeQueryWrapper` at addr 5, and `LeanHashLifeAlgorithm` at addr 6. -/
private def lhaMkAlgHeap (dId tId : Nat) (macroKeep leafKeep : UInt32 := 256)
    (computedGens : UInt64 := 0) : Jvm.JvmHeap LhaExt :=
  let (c1, h1) := lhaBaseHeap.allocFast (.instance clsCache [("tag", .str "canonicalCellNodeMap")])
  let (c2, h2) := h1.allocFast (.instance clsCache [("tag", .str "canonicalLevel4NodeMap")])
  let (c3, h3) := h2.allocFast (.instance clsCache [("tag", .str "cellNodeMap")])
  let (c4, h4) := h3.allocFast (.instance clsObjectLongCache [("tag", .str "level4NodeMap")])
  let (c5, h5) := h4.allocFast (.instance clsLongIntCache [("tag", .str "leafNodeMap")])
  let (qw, h6) := h5.allocFast (.instance clsReusableWrapper [("value", .null)])
  (h6.allocFast (.instance clsLeanHl
    [("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
     ("generationsToCacheInMacroCellMaps", .i32 macroKeep),
     ("generationsToCacheInLeafNodeMap", .i32 leafKeep),
     ("mutex", .ext (.mutex 0)),
     ("computedGenerations", .i64 computedGens),
     ("canonicalCellNodeMap", .heapRef c1),
     ("canonicalLevel4NodeMap", .heapRef c2),
     ("cellNodeMap", .heapRef c3),
     ("level4NodeMap", .heapRef c4),
     ("leafNodeMap", .heapRef c5),
     ("cellNodeQueryWrapper", .heapRef qw),
     ("internLevel4Lambda", .ext (.lambda "internLevel4")),
     ("findExistingCellLambda", .ext (.lambda "findExistingCell")),
     ("canonicalizeSubnodeLambda", .ext (.lambda "canonicalizeSubnode")),
     ("internCellLambda", .ext (.lambda "internCell")),
     ("stepLevel4Lambda", .ext (.lambda "stepLevel4")),
     ("stepCellLambda", .ext (.lambda "stepCell")),
     ("computeLeafMemoizedLambda", .ext (.lambda "computeLeafMemoized")),
     ("stepPreparedLambda", .ext (.lambda "stepPrepared"))])).2
-- In `lhaMkAlgHeap`: caches 0..4, queryWrapper 5, `LeanHashLifeAlgorithm` 6.

private def lhaBaseStepInvokeSpecial (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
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
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;)V",
        tsFn :: compFn :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "compute" compFn
      let h2 := h1.writeField addr "timestamp" tsFn
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;)V",
        tsFn :: compFn :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "compute" compFn
      let h2 := h1.writeField addr "timestamp" tsFn
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function0;)V",
        tsFn :: compFn :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "compute" compFn
      let h2 := h1.writeField addr "timestamp" tsFn
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/Equivalence;)V", eq :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "equivalence" eq
      let h2 := h1.writeField addr "value" .null
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: mc :: .i64 off :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance clsHlCellState [("offset", .i64 off), ("macroCell", mc)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "<init>", "(IILcom/alexvanyo/composelife/model/MacroCell;)V",
        mc :: .i32 oy :: .i32 ox :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr
        (.instance clsHlStepState [("offsetX", .i32 ox), ("offsetY", .i32 oy), ("macroCell", mc)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 step :: .ext (.genericCellState csId) :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow csId step) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def lhaBaseStepInvokeStatic (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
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
  | "kotlin/UInt" =>
    match method, desc, st.stack with
    | "constructor-impl", "(I)I", .i32 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
    | _, _, _ => .inr none
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "getX-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (v >>> 32).toUInt32 :: rest })
    | "getY-impl", "(J)I", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 v.toUInt32 :: rest })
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
  | "com/alexvanyo/composelife/algorithm/HashLifeCacheKt" =>
    match method, desc, st.stack with
    | "getCanonicalCellNodeEquivalence", "()Lcom/alexvanyo/composelife/algorithm/Equivalence;", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .equivalence :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeComputationKt" =>
    match method, desc, st.stack with
    | "computeNextGeneration-VKZWuLQ", "(J)I", .i64 leaf :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.leafCompFn leaf) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "toHashLifeCellState",
        "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef csAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef csAddr :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCellLeanKt" =>
    match method, desc, st.stack with
    | "f_Algorithm_canonicalizeMacroCellWith",
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;",
        _ :: _ :: _ :: _ :: mc :: rest =>
      let rv := st.heap.leanCanonicalRes.getD mc
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "f_Algorithm_stepLevel4Node", "(Lcom/alexvanyo/composelife/model/MacroCell;)J", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.leanStepL4Res :: rest })
    | "f_Algorithm_stepLevel4NodeWith",
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;)J",
        _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.leanStepL4Res :: rest })
    | "f_Algorithm_stepCellNodeWith",
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/MacroCell;",
        _ :: _ :: mc :: rest =>
      let rv := st.heap.leanStepCellRes.getD mc
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "f_Algorithm_stepHashLifeStateWith",
        "(Lcom/alexvanyo/composelife/model/HashLifeStepState;Lkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/HashLifeStepState;",
        _ :: stepSt :: rest =>
      let rv := st.heap.leanStepStateRes.getD stepSt
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "f_Algorithm_computeGenerationStep-KM9mx74",
        "(ILcom/alexvanyo/composelife/model/HashLifeStepState;JIILkotlin/jvm/functions/Function1;)Lcom/alexvanyo/composelife/model/StepBatchResult;",
        _ :: _ :: _ :: _ :: initStepSt :: _ :: rest =>
      let finalCell := match st.heap.leanBatchFinalCell with
        | some v => v
        | none => (st.jvmHeap.readField? initStepSt "macroCell").getD .null
      let (fsAddr, h1) := st.jvmHeap.allocFast (.instance clsHlStepState
        [("offsetX", .i32 st.heap.leanBatchFinalOffX),
         ("offsetY", .i32 st.heap.leanBatchFinalOffY),
         ("macroCell", finalCell)])
      let (thAddr, h2) := h1.allocFast (.instance clsPruneThresholds
        [("oldestMacroToKeep", .i64 st.heap.leanBatchOldestMacro),
         ("oldestLeafToKeep", .i64 st.heap.leanBatchOldestLeaf)])
      let (resAddr, h3) := h2.allocFast (.instance clsStepBatchRes
        [("finalState", .heapRef fsAddr), ("thresholds", .heapRef thAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef resAddr :: rest, jvmHeap := h3 })
    | _, _, _ => .inr none
  | _ => .inr none

private def lhaBaseStepInvokeVirtual (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffset-nOcc-ac", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offset" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeStepState" =>
    match method, desc, st.stack with
    | "getOffsetX", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetX" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOffsetY", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "offsetY" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getMacroCell", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "macroCell" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/StepBatchResult" =>
    match method, desc, st.stack with
    | "getFinalState", "()Lcom/alexvanyo/composelife/model/HashLifeStepState;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "finalState" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getThresholds", "()Lcom/alexvanyo/composelife/model/PruneThresholds;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "thresholds" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/PruneThresholds" =>
    match method, desc, st.stack with
    | "getOldestMacroToKeep-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "oldestMacroToKeep" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getOldestLeafToKeep-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "oldestLeafToKeep" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.wrapper nodeAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef nodeAddr :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper" =>
    match method, desc, st.stack with
    | "set", "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper;",
        v :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" v
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | "toPermanentWrapper", "()Lcom/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper;",
        .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.heapRef nodeAddr) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.wrapper nodeAddr) :: rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", key :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str "canonicalLevel4NodeMap") =>
        let rv := st.heap.cacheL4CanonRes.getD key
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | _ => .inr none
    | "getWithQuery", "(Ljava/lang/Object;Lkotlin/jvm/functions/Function0;)Ljava/lang/Object;",
        _ :: query :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str "canonicalCellNodeMap") =>
        let rv := match st.heap.cacheCellCanonRes with
          | some v => v
          | none => (st.jvmHeap.readField? query "value").getD query
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | some (.str "cellNodeMap") =>
        match st.heap.cacheCellStepRes with
        | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
        | none => .inr none
      | _ => .inr none
    | "getMap", "()Ljava/util/Map;", .heapRef cAddr :: rest =>
      let (mAddr, h') := st.jvmHeap.allocFast (.instance clsMap [("owner", .heapRef cAddr)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef mAddr :: rest, jvmHeap := h' })
    | "prune", "(J)V", .i64 oldest :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str tag) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(tag, oldest)] }
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ObjectLongCache" =>
    match method, desc, st.stack with
    | "get-I7RO_PI", "(Ljava/lang/Object;)J", _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.cacheL4StepRes :: rest })
    | "prune", "(J)V", .i64 oldest :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str tag) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(tag, oldest)] }
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/LongIntCache" =>
    match method, desc, st.stack with
    | "get-VKZWuLQ", "(J)I", .i64 _ :: .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 st.heap.cacheLeafStepRes :: rest })
    | "prune", "(J)V", .i64 oldest :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str tag) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with prunedCaches := st.heap.prunedCaches ++ [(tag, oldest)] }
        })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.tracingEnabled then 1 else 0) :: rest })
    | "beginSectionWithMetadata",
        "(Ljava/lang/String;Ljava/lang/String;Landroidx/tracing/PropagationToken;Z)Landroidx/tracing/EventMetadataCloseable;",
        _ :: _ :: _ :: _ :: _ :: rest =>
      let (addr, h') := st.jvmHeap.allocFast (.instance clsEventMetaCloseable
        [("metadata", .ext .eventMetadata),
         ("closeable", .ext (.autoCloseable 1)),
         ("propagationToken", .ext (.propagationToken false))])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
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

private def lhaBaseStepInvokeInterface (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "getDefault", "()Lkotlin/coroutines/CoroutineContext;", .ext (.dispatchers id) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx id) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/sync/Mutex" =>
    match method, desc, st.stack with
    | "lock", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.mutex _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := .ext .unitObj :: rest
        heap := { st.heap with mutexLocks := st.heap.mutexLocks + 1 }
      })
    | "unlock", "(Ljava/lang/Object;)V", _ :: .ext (.mutex _) :: rest =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with mutexUnlocks := st.heap.mutexUnlocks + 1 }
      })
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
  | "java/util/Map" =>
    match method, desc, st.stack with
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", _ :: _ :: rest =>
      let rv := st.heap.mapLookupRes.getD .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _, _ => .inr none
  | "androidx/tracing/PropagationToken" =>
    match method, desc, st.stack with
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext (.propagationToken hasElem) :: rest =>
      let rv := if hasElem then .ext (.coroutineCtxElem 1) else .null
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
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
  | _ => .inr none

private def lhaBaseStepInvokeDynamic (st : LhaState) (bsmKind bsmArg desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match bsmKind, desc, st.stack with
  | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
      _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function0;",
      _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function1;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | _, _, _ => .inr none

private def lhaBaseHooks : Jvm.JvmHooks LhaExt LhaHeap where
  isSubtypeOf := lhaIsSubtypeOf
  checkInstanceOf := lhaCheckInstanceOf
  checkCast := lhaCheckCast
  beqRefExt := lhaBeqRefExt
  extDisjointFromHeap := fun
    | .suspended => true
    | .unitObj => true
    | _ => false
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := lhaBaseStepInvokeSpecial
  stepInvokeStatic := lhaBaseStepInvokeStatic
  stepInvokeVirtual := lhaBaseStepInvokeVirtual
  stepInvokeInterface := lhaBaseStepInvokeInterface
  stepInvokeDynamic := lhaBaseStepInvokeDynamic

/-! ### Layered Real-Bytecode Dispatch Hooks for `LeanHashLifeAlgorithm` -/

private def lhaLayer1StepInvokeSpecial (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        leafKeep :: macroKeep :: tr :: disp :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 180 LeanHashLifeAlgorithm_init_prog
          (lhaInitState [(0, self), (1, disp), (2, tr), (3, macroKeep), (4, leafKeep)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "makeCanonical", "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        useCache :: mc :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 25 LeanHashLifeAlgorithm_makeCanonical_prog
          (lhaInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGenerationMemoized-VKZWuLQ", "(J)I", leaf :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
          (lhaInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (lhaInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/coroutines/Continuation;Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)V",
        step :: cs :: outer :: cont :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 25
          LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
          (lhaInitState [(0, self), (1, cont), (2, outer), (3, cs), (4, step)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (lhaInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 25 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (lhaInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)V", outer :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
          (lhaInitState [(0, self), (1, outer)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeSpecial st cls method desc
  | _ => lhaBaseStepInvokeSpecial st cls method desc

private def lhaLayer1Hooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaBaseHooks with stepInvokeSpecial := lhaLayer1StepInvokeSpecial }

/-- Layer-2 `invokestatic`: all `access$*` bridges and `makeCanonical$default`. -/
private def lhaLayer2StepInvokeStatic (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$makeCanonical",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        useCache :: mc :: self :: rest =>
      match Jvm.runJvmRes lhaLayer1Hooks 15 LeanHashLifeAlgorithm_access_makeCanonical_prog
          (lhaInitState [(0, self), (1, mc), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        marker :: mask :: useCache :: mc :: self :: rest =>
      match Jvm.runJvmRes lhaLayer1Hooks 20 LeanHashLifeAlgorithm_makeCanonical_default_prog
          (lhaInitState [(0, self), (1, mc), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getLevel4NodeMap$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCellNodeMap$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCellNodeQueryWrapper$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Equivalence$ReusableWrapper;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getStepLevel4Lambda$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getStepCellLambda$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getDispatchers_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getMutex_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes lhaLayer1Hooks 20 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (lhaInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getStepPreparedLambda$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getComputedGenerations$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;)J",
        self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$setComputedGenerations$p",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;J)V",
        v :: self :: rest =>
      match Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
          (lhaInitState [(0, self), (1, v)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeStatic st cls method desc
  | _ => lhaBaseStepInvokeStatic st cls method desc

private def lhaLayer2Hooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaLayer1Hooks with stepInvokeStatic := lhaLayer2StepInvokeStatic }

/-- Layer-3 `invokespecial`: `Level4Node.computeNextGeneration` & `CellNode.computeNextGeneration`. -/
private def lhaLayer3StepInvokeSpecial (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration-ZIaKswc",
        "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_handlers
          (fun _ _ => none) 120 LeanHashLifeAlgorithm_computeNextGeneration_prog
          (lhaInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_1_handlers
          (fun _ _ => none) 150 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
          (lhaInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaLayer1StepInvokeSpecial st cls method desc
  | _ => lhaLayer1StepInvokeSpecial st cls method desc

private def lhaLayer3Hooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaLayer2Hooks with stepInvokeSpecial := lhaLayer3StepInvokeSpecial }

/-- Layer-4 `invokestatic`: `computeNextGeneration-ZIaKswc$default` & `computeNextGeneration$default`. -/
private def lhaLayer4StepInvokeStatic (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration-ZIaKswc$default",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes lhaLayer3Hooks 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
          (lhaInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGeneration$default",
        "(Lcom/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes lhaLayer3Hooks 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
          (lhaInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaLayer2StepInvokeStatic st cls method desc
  | _ => lhaLayer2StepInvokeStatic st cls method desc

private def lhaLayer4Hooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaLayer3Hooks with stepInvokeStatic := lhaLayer4StepInvokeStatic }

/-- Layer-5 `invokevirtual`: inner coroutine `create`/`invokeSuspend`, `computeGenerationWithStep`,
and `$computeNextGeneration$2$1.invoke`. -/
private def lhaLayer5StepInvokeVirtual (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: self :: rest =>
      match Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeGenerationWithStep_handlers
          (fun _ _ => none) 250 LeanHashLifeAlgorithm_computeGenerationWithStep_prog
          (lhaInitState [(0, self), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes lhaLayer1Hooks 30
          LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
          (lhaInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes lhaLayer2Hooks 80
          LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
          (lhaInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes lhaLayer1Hooks 30 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
          (lhaInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmResWithHandlers lhaLayer2Hooks
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 200
          LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
          (lhaInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => lhaBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeNextGeneration$2$1" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/algorithm/Equivalence$Wrapper;", self :: rest =>
      match Jvm.runJvmRes lhaLayer2Hooks 20 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
          (lhaInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaBaseStepInvokeVirtual st cls method desc
  | _ => lhaBaseStepInvokeVirtual st cls method desc

private def lhaLayer5Hooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaLayer4Hooks with stepInvokeVirtual := lhaLayer5StepInvokeVirtual }

private def lhaDispatchStepInvokeVirtual (st : LhaState) (cls method desc : String) :
    Sum (Option LhaState) (Option LhaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes lhaLayer5Hooks 20
          LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
          (lhaInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaLayer5StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes lhaLayer5Hooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
          (lhaInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => lhaLayer5StepInvokeVirtual st cls method desc
  | _ => lhaLayer5StepInvokeVirtual st cls method desc

private def lhaDispatchHooks : Jvm.JvmHooks LhaExt LhaHeap :=
  { lhaLayer5Hooks with stepInvokeVirtual := lhaDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero lhaBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaLayer4Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaLayer5Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero lhaDispatchHooks := ⟨rfl⟩

/-! ### 1. `LeanHashLifeAlgorithm` Core Methods & Lean Delegation Theorems (13 methods) -/

theorem leanHashLifeAlgorithm_init_equiv
    (dId tId : Nat) (macroKeep leafKeep : UInt32) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLeanHl [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 180 LeanHashLifeAlgorithm_init_prog
        (lhaInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 macroKeep), (4, .i32 leafKeep)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.dispatchers dId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.tracer tId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" = some (.i32 macroKeep) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" = some (.i32 leafKeep) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_init_default_equiv (dId tId : Nat) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLeanHl [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 30 LeanHashLifeAlgorithm_init_1_prog
        (lhaInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 0), (4, .i32 0), (5, .i32 12), (6, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_makeCanonical_equiv (dId tId : Nat) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (canon, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanCanonicalRes := some (.heapRef canon) }
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 25 LeanHashLifeAlgorithm_makeCanonical_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef mc), (2, .i32 1)] hp jh2) =
        some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_makeCanonical_default_equiv (dId tId : Nat) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (canon, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanCanonicalRes := some (.heapRef canon) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 20 LeanHashLifeAlgorithm_makeCanonical_default_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef mc), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh2) =
        some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

/-- `LeanHashLifeAlgorithm` delegates `Level4Node.computeNextGeneration` to `level4NodeMap` when
`useCache = true` and to `MacroCellLeanKt.f_Algorithm_stepLevel4Node` when `useCache = false`. -/
theorem leanHashLifeAlgorithm_computeNextGeneration_level4_cached_equiv (dId tId : Nat) (res : UInt64) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { cacheL4StepRes := res }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_handlers
        (fun _ _ => none) 120 LeanHashLifeAlgorithm_computeNextGeneration_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4), (2, .i32 1)] hp jh1) =
        some (.returned (.i64 res), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeNextGeneration_level4_uncached_equiv (dId tId : Nat) (res : UInt64) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanStepL4Res := res }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_handlers
        (fun _ _ => none) 120 LeanHashLifeAlgorithm_computeNextGeneration_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4), (2, .i32 0)] hp jh1) =
        some (.returned (.i64 res), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeNextGeneration_level4_default_equiv (dId tId : Nat) (res : UInt64) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { cacheL4StepRes := res }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer3Hooks 25 LeanHashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh1) =
        some (.i64 res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

/-- `LeanHashLifeAlgorithm` delegates `CellNode.computeNextGeneration` to `cellNodeMap.getWithQuery`
when `useCache = true` and to `MacroCellLeanKt.f_Algorithm_stepCellNodeWith` when `useCache = false`. -/
theorem leanHashLifeAlgorithm_computeNextGeneration_cellNode_cached_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (res, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { cacheCellStepRes := some (.heapRef res) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_1_handlers
        (fun _ _ => none) 150 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c), (2, .i32 1)] hp jh2) =
        some (.returned (.heapRef res), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeNextGeneration_cellNode_uncached_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (res, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanStepCellRes := some (.heapRef res) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeNextGeneration_1_handlers
        (fun _ _ => none) 150 LeanHashLifeAlgorithm_computeNextGeneration_1_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c), (2, .i32 0)] hp jh2) =
        some (.returned (.heapRef res), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeNextGeneration_cellNode_default_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (res, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { cacheCellStepRes := some (.heapRef res) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer3Hooks 25 LeanHashLifeAlgorithm_computeNextGeneration_default_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh2) =
        some (.heapRef res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeNextGenerationMemoized_equiv
    (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_computeNextGenerationMemoized_prog
        (lhaInitState [(0, .heapRef 6), (1, .i64 leaf)] { cacheLeafStepRes := res } (lhaMkAlgHeap dId tId)) =
        some (.i32 res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

/-- **Lean Batch Step & Cache Pruning Soundness**: `LeanHashLifeAlgorithm.computeGenerationWithStepImpl`
delegates the full batch step to `MacroCellLeanKt.f_Algorithm_computeGenerationStep`, prunes all 4
macro caches with `thresholds.oldestMacroToKeep` and `leafNodeMap` with `thresholds.oldestLeafToKeep`,
and packs the resulting `(offsetX, offsetY, macroCell)` back into `HashLifeCellState`. -/
theorem leanHashLifeAlgorithm_computeGenerationWithStepImpl_equiv
    (dId tId : Nat) (step : UInt32) (oldMacro oldLeaf : UInt64) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mcIn, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (mcOut, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let (csIn, jh3) := jh2.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef mcIn)])
    let hp : LhaHeap := {
      leanBatchFinalOffX := 12
      leanBatchFinalOffY := 34
      leanBatchFinalCell := some (.heapRef mcOut)
      leanBatchOldestMacro := oldMacro
      leanBatchOldestLeaf := oldLeaf
    }
    ∃ resAddr endSt,
      Jvm.runJvmRes lhaBaseHooks 120 LeanHashLifeAlgorithm_computeGenerationWithStepImpl_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef csIn), (2, .i32 step)] hp jh3) =
        some (.heapRef resAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "macroCell" = some (.heapRef mcOut) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "offset" =
        some (.i64 (((12 : UInt64) <<< 32) ||| 34)) ∧
      endSt.heap.prunedCaches =
        [("canonicalCellNodeMap", oldMacro),
         ("canonicalLevel4NodeMap", oldMacro),
         ("cellNodeMap", oldMacro),
         ("level4NodeMap", oldMacro),
         ("leafNodeMap", oldLeaf)] := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]
  refine ⟨14, ?_⟩
  jvm_prove

/-- **Coroutine Dispatch Soundness**: `LeanHashLifeAlgorithm.computeGenerationWithStep` checks tracing,
dispatches onto `dispatchers.Default` via `withContext`, and closes the trace section. -/
theorem leanHashLifeAlgorithm_computeGenerationWithStep_dispatch_equiv
    (dId tId csId contId : Nat) (step : UInt32) :
    let hp : LhaHeap := { tracingEnabled := false, withContextReturn := some (.ext (.genericCellState 99)) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks LeanHashLifeAlgorithm_computeGenerationWithStep_handlers
        (fun _ _ => none) 250 LeanHashLifeAlgorithm_computeGenerationWithStep_prog
        (lhaInitState
          [(0, .heapRef 6), (1, .ext (.genericCellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (lhaMkAlgHeap dId tId)) =
        some (.returned (.ext (.genericCellState 99)), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeGenerationsWithStep_equiv
    (dId tId csId : Nat) (step : UInt32) (hp : LhaHeap) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_computeGenerationsWithStep_prog
        (lhaInitState [(0, .heapRef 6), (1, .ext (.genericCellState csId)), (2, .i32 step)]
          hp (lhaMkAlgHeap dId tId)) = some (.ext (.flow csId step), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_clinit_equiv (hp : LhaHeap) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_clinit_prog
        (lhaInitState [] hp lhaBaseHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLeanHl "$stable" = some (.i32 8) := by
  dsimp only [lhaBaseHeap]; jvm_prove

/-! ### 2. All 20 Synthetic Lambdas -/

theorem leanHashLifeAlgorithm_canonicalCellNodeMap_lambda0_equiv :
    let (c, jh1) := lhaBaseHeap.allocFast (.instance clsCellNode [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
        (lhaInitState [(0, .ext (.wrapper c))] {} jh1) = some (.heapRef c, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_canonicalCellNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_canonicalCellNodeMap_lambda_1_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda0_equiv :
    let (l4, jh1) := lhaBaseHeap.allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (lhaInitState [(0, .heapRef l4)] {} jh1) = some (.heapRef l4, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_canonicalLevel4NodeMap_lambda_1_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_cellNodeMap_lambda0_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (res, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanStepCellRes := some (.heapRef res) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer3Hooks 30 LeanHashLifeAlgorithm_cellNodeMap_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .ext (.wrapper c))] hp jh2) = some (.heapRef res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_cellNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_cellNodeMap_lambda_1_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_internLevel4Lambda_lambda0_equiv (dId tId : Nat) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    let (canon, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 20 LeanHashLifeAlgorithm_internLevel4Lambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4)] { cacheL4CanonRes := some (.heapRef canon) } jh2) =
        some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_findExistingCellLambda_lambda0_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 25 LeanHashLifeAlgorithm_findExistingCellLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c)] { mapLookupRes := some (.heapRef c) } jh1) =
        some (.heapRef c, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda0_equiv (dId tId : Nat) :
    let (mc, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    let (canon, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer2Hooks 25 LeanHashLifeAlgorithm_canonicalizeSubnodeLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef mc)] { leanCanonicalRes := some (.heapRef canon) } jh2) =
        some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_internCellLambda_lambda00_equiv (dId tId : Nat) :
    let jh0 := lhaMkAlgHeap dId tId
    let (c, jh1) := jh0.allocFast (.instance clsCellNode [])
    let jh2 := jh1.writeField 5 "value" (.heapRef c)
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_internCellLambda_lambda_0_0_prog
        (lhaInitState [(0, .heapRef 6)] {} jh2) = some (.ext (.wrapper c), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_internCellLambda_lambda0_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (canon, jh2) := jh1.allocFast (.instance clsCellNode [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 30 LeanHashLifeAlgorithm_internCellLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c)] { cacheCellCanonRes := some (.heapRef canon) } jh2) =
        some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_stepLevel4Lambda_lambda0_equiv (dId tId : Nat) (res : UInt64) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer4Hooks 25 LeanHashLifeAlgorithm_stepLevel4Lambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4)] { cacheL4StepRes := res } jh1) =
        some (.boxedULong res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_stepCellLambda_lambda0_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (res, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer4Hooks 25 LeanHashLifeAlgorithm_stepCellLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c)] { cacheCellStepRes := some (.heapRef res) } jh2) =
        some (.heapRef res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda0_equiv
    (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 20 LeanHashLifeAlgorithm_computeLeafMemoizedLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .boxedULong leaf)] { cacheLeafStepRes := res }
          (lhaMkAlgHeap dId tId)) = some (.boxedUInt res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_level4NodeMap_lambda0_equiv (dId tId : Nat) (res : UInt64) :
    let (l4, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 20 LeanHashLifeAlgorithm_level4NodeMap_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef l4)] { leanStepL4Res := res } jh1) =
        some (.boxedULong res, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_level4NodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_level4NodeMap_lambda_1_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_leafNodeMap_lambda0_equiv (leaf : UInt64) (fn : UInt64 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (lhaInitState [(0, .boxedULong leaf)] { leafCompFn := fn } lhaBaseHeap) =
        some (.i32 (fn leaf), endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_leafNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_leafNodeMap_lambda_1_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_stepPreparedLambda_lambda0_equiv (dId tId : Nat) :
    let (c, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsCellNode [])
    let (stepped, jh2) := jh1.allocFast (.instance clsLevel4Node [])
    let (canon, jh3) := jh2.allocFast (.instance clsLevel4Node [])
    let hp : LhaHeap := { leanStepCellRes := some (.heapRef stepped), leanCanonicalRes := some (.heapRef canon) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer2Hooks 30 LeanHashLifeAlgorithm_stepPreparedLambda_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef c)] hp jh3) = some (.heapRef canon, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda0_equiv
    (dId tId : Nat) (g : UInt64) :
    let jh0 := lhaMkAlgHeap dId tId 256 1024 g
    let (sIn, jh1) := jh0.allocFast (.instance clsHlStepState [])
    let (sOut, jh2) := jh1.allocFast (.instance clsHlStepState [])
    let hp : LhaHeap := { leanStepStateRes := some (.heapRef sOut) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_handlers (fun _ _ => none) 120
        LeanHashLifeAlgorithm_computeGenerationWithStepImpl_lambda_0_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef sIn)] hp jh2) =
        some (.returned (.heapRef sOut), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "computedGenerations" = some (.i64 (g + 1)) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

/-! ### 3. All 12 `access$*` Bridge Helpers -/

theorem leanHashLifeAlgorithm_access_makeCanonical_equiv (dId tId : Nat) :
    let (mc, jh1) := (lhaMkAlgHeap dId tId).allocFast (.instance clsLevel4Node [])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 15 LeanHashLifeAlgorithm_access_makeCanonical_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef mc), (2, .i32 0)] {} jh1) = some (.heapRef mc, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getLevel4NodeMap_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getLevel4NodeMap_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) = some (.heapRef 3, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getCellNodeMap_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getCellNodeMap_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) = some (.heapRef 2, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getCellNodeQueryWrapper_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getCellNodeQueryWrapper_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) = some (.heapRef 5, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getStepLevel4Lambda_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepLevel4Lambda_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) =
        some (.ext (.lambda "stepLevel4"), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getStepCellLambda_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepCellLambda_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) =
        some (.ext (.lambda "stepCell"), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getDispatchers_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getDispatchers_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) =
        some (.ext (.dispatchers dId), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getMutex_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getMutex_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) = some (.ext (.mutex 0), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_computeGenerationWithStepImpl_equiv (dId tId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef mc)])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 20 LeanHashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (lhaInitState [(0, .heapRef 6), (1, .heapRef cs), (2, .i32 step)] {} jh2) =
        some (.heapRef 13, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getStepPreparedLambda_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getStepPreparedLambda_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId)) =
        some (.ext (.lambda "stepPrepared"), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_getComputedGenerations_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_getComputedGenerations_p_prog
        (lhaInitState [(0, .heapRef 6)] {} (lhaMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_access_setComputedGenerations_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 10 LeanHashLifeAlgorithm_access_setComputedGenerations_p_prog
        (lhaInitState [(0, .heapRef 6), (1, .i64 g)] {} (lhaMkAlgHeap dId tId)) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "computedGenerations" = some (.i64 g) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

/-! ### 4. All 4 Inner Classes (15 methods) -/

theorem leanHashLifeAlgorithm_trace1_init_equiv (csId contId : Nat) (step : UInt32) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLhaTrace1 [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 25
        LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
        (lhaInitState [(0, .heapRef 0), (1, .ext (.continuation contId)), (2, .heapRef 6),
          (3, .ext (.genericCellState csId)), (4, .i32 step)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step$inlined" = some (.i32 step) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_trace1_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast
      (.instance clsLhaTrace1
        [("this$0", .heapRef 6), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 30
        LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
        (lhaInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_trace1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsLhaTrace1
        [("this$0", .heapRef 6), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step), ("label", .i32 0)])
    let hp : LhaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer2Hooks 80
        LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.ext (.genericCellState 77), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_trace1_invoke_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsLhaTrace1
        [("this$0", .heapRef 6), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : LhaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes lhaLayer5Hooks 25
        LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_trace1_invoke_bridge_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsLhaTrace1
        [("this$0", .heapRef 6), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : LhaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes lhaDispatchHooks 20
        LeanHashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_1_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_step1_init_equiv (contId : Nat) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLhaStep1 [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_1_init_prog
        (lhaInitState [(0, .heapRef 0), (1, .heapRef 6), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_step1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (contAddr, jh1) := jh0.allocFast
      (.instance clsLhaStep1
        [("this$0", .heapRef 6), ("label", .i32 3), ("I$0", .i32 step), ("I$1", .i32 0),
         ("L$0", .ext (.genericCellState csId)), ("L$1", .ext (.tracer tId)),
         ("L$2", .str "LeanHashLifeAlgorithm"), ("L$3", .str "computeGenerationWithStep"),
         ("L$4", .ext (.autoCloseable 0)), ("L$5", .null), ("L$6", .null), ("L$7", .null)])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer5Hooks 30 LeanHashLifeAlgorithm_computeGenerationWithStep_1_invokeSuspend_prog
        (lhaInitState [(0, .heapRef contAddr), (1, .ext (.genericCellState 88))] {} jh1) =
        some (.ext (.genericCellState 88), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_step21_init_equiv (csId contId : Nat) (step : UInt32) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLhaStep21 [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 25 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
        (lhaInitState [(0, .heapRef 0), (1, .heapRef 6), (2, .ext (.genericCellState csId)),
          (3, .i32 step), (4, .ext (.continuation contId))] hp jh0) = some (.unit, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_step21_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast
      (.instance clsLhaStep21
        [("this$0", .heapRef 6), ("$cellState", .ext (.genericCellState csId)),
         ("$step", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes lhaLayer1Hooks 30 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
        (lhaInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [lhaBaseHeap]; jvm_prove

/-- **Mutex & Lean Step Delegation Soundness**: `LeanHashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`
acquires `mutex.lock`, converts the input via `toHashLifeCellState`, executes `computeGenerationWithStepImpl`,
and releases `mutex.unlock`. -/
theorem leanHashLifeAlgorithm_step21_invokeSuspend_equiv (dId tId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef mc)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsLhaStep21 [("this$0", .heapRef 6), ("$cellState", .heapRef cs),
        ("$step", .i32 step), ("label", .i32 0)])
    ∃ resAddr endSt,
      Jvm.runJvmResWithHandlers lhaLayer2Hooks
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 200
        LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] {} jh3) =
        some (.returned (.heapRef resAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "macroCell" = some (.heapRef mc) ∧
      endSt.heap.mutexLocks = 1 ∧
      endSt.heap.mutexUnlocks = 1 := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]
  refine ⟨14, ?_⟩
  jvm_prove

theorem leanHashLifeAlgorithm_step21_invoke_equiv (dId tId scopeId contId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef mc)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsLhaStep21 [("this$0", .heapRef 6), ("$cellState", .heapRef cs), ("$step", .i32 step)])
    ∃ resAddr endSt,
      Jvm.runJvmRes lhaLayer5Hooks 25 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh3) = some (.heapRef resAddr, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]
  refine ⟨15, ?_⟩
  jvm_prove

theorem leanHashLifeAlgorithm_step21_invoke_bridge_equiv (dId tId scopeId contId : Nat) (step : UInt32) :
    let jh0 := lhaMkAlgHeap dId tId
    let (mc, jh1) := jh0.allocFast (.instance clsLevel4Node [])
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef mc)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsLhaStep21 [("this$0", .heapRef 6), ("$cellState", .heapRef cs), ("$step", .i32 step)])
    ∃ resAddr endSt,
      Jvm.runJvmRes lhaDispatchHooks 20 LeanHashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_1_prog
        (lhaInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh3) = some (.heapRef resAddr, endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]
  refine ⟨15, ?_⟩
  jvm_prove

theorem leanHashLifeAlgorithm_next21_init_equiv (hp : LhaHeap) :
    let jh0 := (lhaBaseHeap.allocFast (.instance clsLhaNext21 [])).2
    ∃ endSt,
      Jvm.runJvmRes lhaBaseHooks 15 LeanHashLifeAlgorithm_computeNextGeneration_2_1_init_prog
        (lhaInitState [(0, .heapRef 0), (1, .heapRef 6)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 6) := by
  dsimp only [lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_next21_invoke_equiv (dId tId : Nat) :
    let jh0 := lhaMkAlgHeap dId tId
    let (c, jh1) := jh0.allocFast (.instance clsCellNode [])
    let jh2 := jh1.writeField 5 "value" (.heapRef c)
    let (fnAddr, jh3) := jh2.allocFast (.instance clsLhaNext21 [("this$0", .heapRef 6)])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer2Hooks 20 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_prog
        (lhaInitState [(0, .heapRef fnAddr)] {} jh3) = some (.ext (.wrapper c), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

theorem leanHashLifeAlgorithm_next21_invoke_bridge_equiv (dId tId : Nat) :
    let jh0 := lhaMkAlgHeap dId tId
    let (c, jh1) := jh0.allocFast (.instance clsCellNode [])
    let jh2 := jh1.writeField 5 "value" (.heapRef c)
    let (fnAddr, jh3) := jh2.allocFast (.instance clsLhaNext21 [("this$0", .heapRef 6)])
    ∃ endSt,
      Jvm.runJvmRes lhaLayer5Hooks 20 LeanHashLifeAlgorithm_computeNextGeneration_2_1_invoke_1_prog
        (lhaInitState [(0, .heapRef fnAddr)] {} jh3) = some (.ext (.wrapper c), endSt) := by
  dsimp only [lhaMkAlgHeap, lhaBaseHeap]; jvm_prove

end Algorithm.KotlinJvmVerification

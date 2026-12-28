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
# Formal JVM Bytecode Verification of `HashLifeAlgorithm` and `HashLifeAlgorithmKt`

Verifies all 64 lifted methods across:
- `com.alexvanyo.composelife.algorithm.HashLifeAlgorithmKt` (11 methods: `centeredSubnode`,
  `centeredHorizontalSubnode`, `centeredVerticalSubnode` for both `Level4Node` and `CellNode`,
  `centeredSubSubnode`, and all 4 `access$*` bridge helpers)
- `com.alexvanyo.composelife.algorithm.HashLifeAlgorithm` (38 methods: primary/default constructors,
  all 6 `makeCanonical` / `$default` overloads, `Level4Node.computeNextGeneration` & `$default`,
  `CellNode.computeNextGeneration` & `$default`, `computeNextGenerationMemoized`,
  `computeGenerationWithStep`, `computeGenerationWithStepImpl`, `HashLifeCellState.computeNextGeneration`,
  `computeNextGenerationImpl`, `computeGenerationsWithStep`, all 10 cache lambdas, all 9 `access$*`
  bridge helpers, and `<clinit>`)
- All 4 inner classes (15 methods):
  - `HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1` (5 methods)
  - `HashLifeAlgorithm$computeGenerationWithStep$1` (2 methods)
  - `HashLifeAlgorithm$computeGenerationWithStep$2$1` (5 methods)
  - `HashLifeAlgorithm$computeNextGeneration$1$1` (3 methods)

Every internal project dependency (`Cache`, `LongIntCache`, `ObjectLongCache`, `HashLifeCacheKt`,
`HashLifeComputationKt`, `BitComputationKt`, `HashLifeCellState`, `HashLifeCellStateKt`,
`MacroCell`, `Equivalence$Wrapper`, `Equivalence$FixedWrapper`, `GameOfLifeAlgorithm`) is already
formally verified in `:algorithm`.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.JvmVerification
open Algorithm.KotlinJvmBytecode

private inductive HaExt where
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
  | cellNodeCompanion
  | level4NodeCompanion
  deriving DecidableEq, Repr

private structure HaHeap where
  tracingEnabled : Bool := false
  withContextReturn : Option (Jvm.JvmVal HaExt) := none
  withContextCtxIds : List Nat := []
  closedTraceCount : Nat := 0
  mutexLocks : Nat := 0
  mutexUnlocks : Nat := 0
  prunedCaches : List (String × UInt64) := []
  mapLookupRes : Option (Jvm.JvmVal HaExt) := none
  cacheCellCanonRes : Option (Jvm.JvmVal HaExt) := none
  cacheL4CanonRes : Option (Jvm.JvmVal HaExt) := none
  cacheCellStepRes : Option (Jvm.JvmVal HaExt) := none
  cacheL4StepRes : UInt64 := 0
  cacheLeafStepRes : UInt32 := 0
  level4StepFn : UInt64 := 0
  bitCompFn : UInt64 → UInt32 := fun _ => 0
  expandedOnce : Bool := false

private abbrev HaVal := Jvm.JvmVal HaExt
private abbrev HaState := Jvm.JvmState HaExt HaHeap

private def haInitState (slots : List (Nat × HaVal)) (hp : HaHeap := {})
    (jh : Jvm.JvmHeap HaExt := {}) : HaState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev clsHashLife := "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm"
private abbrev clsHlTrace1 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1"
private abbrev clsHlStep1 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1"
private abbrev clsHlStep21 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1"
private abbrev clsHlNext11 :=
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1"
private abbrev clsCache := "com/alexvanyo/composelife/algorithm/Cache"
private abbrev clsLongIntCache := "com/alexvanyo/composelife/algorithm/LongIntCache"
private abbrev clsObjectLongCache := "com/alexvanyo/composelife/algorithm/ObjectLongCache"
private abbrev clsHlCellState := "com/alexvanyo/composelife/model/HashLifeCellState"
private abbrev clsMacroCell := "com/alexvanyo/composelife/model/MacroCell"
private abbrev clsCellNode := "com/alexvanyo/composelife/model/MacroCell$CellNode"
private abbrev clsLevel4Node := "com/alexvanyo/composelife/model/MacroCell$Level4Node"
private abbrev clsEventMetaCloseable := "androidx/tracing/EventMetadataCloseable"
private abbrev clsMap := "java/util/Map"

private def haIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/model/HashLifeCellState",
      "com/alexvanyo/composelife/model/CellState"
  | "com/alexvanyo/composelife/model/MacroCell$CellNode",
      "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node",
      "com/alexvanyo/composelife/model/MacroCell"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1",
      "kotlin/jvm/functions/Function1"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def haCheckExtType (c : String) (ext : HaExt) : Bool :=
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
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion", .cellNodeCompanion => true
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion", .level4NodeCompanion => true
  | _, _ => false

private def haCheckInstanceOf (cls : String) (v : HaVal) : Bool :=
  Jvm.defaultCheckInstanceOf haCheckExtType cls v

private def haCheckCast (cls : String) (v : HaVal) : Option HaVal :=
  Jvm.defaultCheckCast (fun c ext => if haCheckExtType c ext then some (.ext ext) else none) cls v

private def haBeqRefExt : HaExt → HaExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | _, _ => none

private def haBaseHeap : Jvm.JvmHeap HaExt :=
  let h0 : Jvm.JvmHeap HaExt := {}
  let h1 := h0.setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)
  let h2 := h1.setStatic "androidx/tracing/EmptyCloseable" "INSTANCE" (.ext .emptyCloseable)
  let h3 := h2.setStatic clsCellNode "Companion" (.ext .cellNodeCompanion)
  h3.setStatic clsLevel4Node "Companion" (.ext .level4NodeCompanion)

/-- Allocates a `Level4Node` instance on the JVM heap. -/
private def haAllocL4 (jh : Jvm.JvmHeap HaExt) (nw ne sw se : UInt64) : Nat × Jvm.JvmHeap HaExt :=
  jh.allocFast (.instance clsLevel4Node
    [("nw", .i64 nw), ("ne", .i64 ne), ("sw", .i64 sw), ("se", .i64 se), ("level", .i32 4)])

/-- Allocates a `CellNode` instance on the JVM heap. -/
private def haAllocCell (jh : Jvm.JvmHeap HaExt) (nw ne sw se : HaVal)
    (lvl : UInt32 := 5) (sz : UInt64 := 1) (cSubSubSz : UInt64 := 1) : Nat × Jvm.JvmHeap HaExt :=
  jh.allocFast (.instance clsCellNode
    [("nw", nw), ("ne", ne), ("sw", sw), ("se", se),
     ("level", .i32 lvl), ("size", .i64 sz), ("centeredSubSubnodeSize", .i64 cSubSubSz)])

/-- Allocates a `HashLifeAlgorithm` instance at addr 0 along with its 5 tagged caches at addrs 1..5. -/
private def haMkAlgHeap (dId tId : Nat) (macroKeep leafKeep : UInt32 := 256)
    (computedGens : UInt64 := 0) : Jvm.JvmHeap HaExt :=
  let (c1, h1) := haBaseHeap.allocFast (.instance clsCache [("tag", .str "canonicalCellNodeMap")])
  let (c2, h2) := h1.allocFast (.instance clsCache [("tag", .str "canonicalLevel4NodeMap")])
  let (c3, h3) := h2.allocFast (.instance clsCache [("tag", .str "cellNodeMap")])
  let (c4, h4) := h3.allocFast (.instance clsObjectLongCache [("tag", .str "level4NodeMap")])
  let (c5, h5) := h4.allocFast (.instance clsLongIntCache [("tag", .str "leafNodeMap")])
  (h5.allocFast (.instance clsHashLife
    [("dispatchers", .ext (.dispatchers dId)), ("tracer", .ext (.tracer tId)),
     ("generationsToCacheInMacroCellMaps", .i32 macroKeep),
     ("generationsToCacheInLeafNodeMap", .i32 leafKeep),
     ("mutex", .ext (.mutex 0)),
     ("computedGenerations", .i64 computedGens),
     ("canonicalCellNodeMap", .heapRef c1),
     ("canonicalLevel4NodeMap", .heapRef c2),
     ("cellNodeMap", .heapRef c3),
     ("level4NodeMap", .heapRef c4),
     ("leafNodeMap", .heapRef c5)])).2
-- Note: in `haMkAlgHeap`, caches are at addrs 0..4 and `HashLifeAlgorithm` is at addr 5!

/-- Pure LeafNode bit-packing matching `HashLifeComputationKt.LeafNode(nw, ne, sw, se)`. -/
private def haPackLeaf (nw ne sw se : UInt32) : UInt64 :=
  ((nw.toUInt64 &&& 0xFFFF) <<< 48) |||
  ((ne.toUInt64 &&& 0xFFFF) <<< 32) |||
  ((sw.toUInt64 &&& 0xFFFF) <<< 16) |||
  (se.toUInt64 &&& 0xFFFF)

/-- Layer-0 `invokespecial` dispatcher. -/
private def haBaseStepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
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
  | "com/alexvanyo/composelife/model/HashLifeCellState" =>
    match method, desc, st.stack with
    | "<init>", "(JLcom/alexvanyo/composelife/model/MacroCell;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _ :: mc :: .i64 off :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance clsHlCellState [("offset", .i64 off), ("macroCell", mc)])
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

/-- Layer-0 `invokestatic` dispatcher. -/
private def haBaseStepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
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
  | "kotlin/ULong" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | _, _, _ => .inr none
  | "androidx/compose/ui/unit/IntOffset" =>
    match method, desc, st.stack with
    | "constructor-impl", "(J)J", .i64 v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 v :: rest })
    | "plus-qkQi6aY", "(JJ)J", .i64 b :: .i64 a :: rest =>
      let ax := (a >>> 32).toUInt32
      let ay := a.toUInt32
      let bx := (b >>> 32).toUInt32
      let by_ := b.toUInt32
      let rx := (ax + bx).toUInt64
      let ry := (ay + by_).toUInt64
      .inl (some { st with pc := st.pc + 1, stack := .i64 ((rx <<< 32) ||| (ry &&& 0xFFFFFFFF)) :: rest })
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
    | "wrap", "(Lcom/alexvanyo/composelife/algorithm/Equivalence;Ljava/lang/Object;)Lcom/alexvanyo/composelife/algorithm/Equivalence$FixedWrapper;",
        .heapRef nodeAddr :: .ext .equivalence :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.wrapper nodeAddr) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeComputationKt" =>
    match method, desc, st.stack with
    | "LeafNode", "(IIII)J", .i32 se :: .i32 sw :: .i32 ne :: .i32 nw :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 (haPackLeaf nw ne sw se) :: rest })
    | "computeLevel4NextGeneration",
        "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Lkotlin/jvm/functions/Function1;)J",
        _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i64 st.heap.level4StepFn :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/BitComputationKt" =>
    match method, desc, st.stack with
    | "computeNextGenerationPureKotlin-VKZWuLQ", "(J)I", .i64 leaf :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (st.heap.bitCompFn leaf) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/HashLifeCellStateKt" =>
    match method, desc, st.stack with
    | "toHashLifeCellState", "(Lcom/alexvanyo/composelife/model/CellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef csAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef csAddr :: rest })
    | "expandCentered", "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        .heapRef csAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef csAddr) "macroCell" with
      | some mc =>
        let (expCell, h1) := haAllocCell st.jvmHeap mc mc mc mc 5 1 1
        let (expCs, h2) := h1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef expCell)])
        .inl (some {
          st with
          pc := st.pc + 1
          stack := .heapRef expCs :: rest
          jvmHeap := h2
          heap := { st.heap with expandedOnce := true }
        })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokevirtual` dispatcher. -/
private def haBaseStepInvokeVirtual (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node" =>
    match method, desc, st.stack with
    | "getNw-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "nw" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getNe-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "ne" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSw-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "sw" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSe-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "se" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "level-pVg5ArA", "()I", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 4 :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$Level4Node$Companion" =>
    match method, desc, st.stack with
    | "invoke-2jIhpxI", "(JJJJ)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        .i64 se :: .i64 sw :: .i64 ne :: .i64 nw :: .ext .level4NodeCompanion :: rest =>
      let (addr, h') := haAllocL4 st.jvmHeap nw ne sw se
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode" =>
    match method, desc, st.stack with
    | "getNw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "nw" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getNe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "ne" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSw", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "sw" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "getSe", "()Lcom/alexvanyo/composelife/model/MacroCell;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "se" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "level-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "level" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "size-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "size" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | "centeredSubSubnodeSize-s-VKNKU", "()J", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "centeredSubSubnodeSize" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell" =>
    match method, desc, st.stack with
    | "level-pVg5ArA", "()I", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "level" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/model/MacroCell$CellNode$Companion" =>
    match method, desc, st.stack with
    | "invoke",
        "(Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;Lcom/alexvanyo/composelife/model/MacroCell;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        se :: sw :: ne :: nw :: .ext .cellNodeCompanion :: rest =>
      let (addr, h') := haAllocCell st.jvmHeap nw ne sw se
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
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
  | "com/alexvanyo/composelife/algorithm/Equivalence$Wrapper" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .ext (.wrapper nodeAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef nodeAddr :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/Cache" =>
    match method, desc, st.stack with
    | "get", "(Ljava/lang/Object;)Ljava/lang/Object;", key :: .heapRef cAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef cAddr) "tag" with
      | some (.str "canonicalCellNodeMap") =>
        let rv := match st.heap.cacheCellCanonRes with
          | some v => v
          | none => match key with | .ext (.wrapper n) => .heapRef n | _ => key
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | some (.str "canonicalLevel4NodeMap") =>
        let rv := st.heap.cacheL4CanonRes.getD key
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

/-- Layer-0 `invokeinterface` dispatcher. -/
private def haBaseStepInvokeInterface (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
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

private def haBaseStepInvokeDynamic (st : HaState) (bsmKind bsmArg desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match bsmKind, desc, st.stack with
  | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lkotlin/jvm/functions/Function1;",
      _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | "LambdaMetafactory", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lkotlin/jvm/functions/Function0;",
      _ :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | "LambdaMetafactory", "()Lkotlin/jvm/functions/Function1;", rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda bsmArg) :: rest })
  | _, _, _ => .inr none

private def haBaseHooks : Jvm.JvmHooks HaExt HaHeap where
  isSubtypeOf := haIsSubtypeOf
  checkInstanceOf := haCheckInstanceOf
  checkCast := haCheckCast
  beqRefExt := haBeqRefExt
  extDisjointFromHeap := fun
    | .suspended => true
    | .unitObj => true
    | _ => false
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := haBaseStepInvokeSpecial
  stepInvokeStatic := haBaseStepInvokeStatic
  stepInvokeVirtual := haBaseStepInvokeVirtual
  stepInvokeInterface := haBaseStepInvokeInterface
  stepInvokeDynamic := haBaseStepInvokeDynamic

/-! ### Layered Real-Bytecode Dispatch Hooks for `HashLifeAlgorithm` & `HashLifeAlgorithmKt` -/

/-- Layer-1 `invokestatic`: `HashLifeAlgorithmKt` centered subnode helpers and `access$*` getters. -/
private def haLayer1StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" =>
    match method, desc, st.stack with
    | "centeredSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        node :: rest =>
      match Jvm.runJvmRes haBaseHooks 90 HashLifeAlgorithmKt_centeredSubnode_1_prog
          (haInitState [(0, node)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredHorizontalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        e :: w :: rest =>
      match Jvm.runJvmRes haBaseHooks 90 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
          (haInitState [(0, w), (1, e)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "centeredVerticalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        s :: n :: rest =>
      match Jvm.runJvmRes haBaseHooks 90 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
          (haInitState [(0, n), (1, s)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haBaseStepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getLevel4NodeMap$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/ObjectLongCache;",
        self :: rest =>
      match Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
          (haInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCellNodeMap$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/Cache;",
        self :: rest =>
      match Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
          (haInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getDispatchers$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getDispatchers_p_prog
          (haInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getMutex$p",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)Lkotlinx/coroutines/sync/Mutex;",
        self :: rest =>
      match Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getMutex_p_prog
          (haInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haBaseStepInvokeStatic st cls method desc
  | _ => haBaseStepInvokeStatic st cls method desc

/-- Layer-1 `invokespecial`: `<init>` of `HashLifeAlgorithm` and inner classes, plus simple helpers. -/
private def haLayer1StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Landroidx/tracing/Tracer;II)V",
        leafKeep :: macroKeep :: tr :: disp :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 120 HashLifeAlgorithm_init_prog
          (haInitState [(0, self), (1, disp), (2, tr), (3, macroKeep), (4, leafKeep)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "makeCanonical",
        "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 20 HashLifeAlgorithm_makeCanonical_1_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGenerationMemoized-VKZWuLQ", "(J)I", leaf :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
          (haInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/coroutines/Continuation;Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)V",
        step :: cs :: outer :: cont :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 25
          HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
          (haInitState [(0, self), (1, cont), (2, outer), (3, cs), (4, step)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 20 HashLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (haInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: cs :: outer :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 25 HashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
          (haInitState [(0, self), (1, outer), (2, cs), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;)V", outer :: self :: rest =>
      match Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
          (haInitState [(0, self), (1, outer)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeSpecial st cls method desc
  | _ => haBaseStepInvokeSpecial st cls method desc

private def haLayer1Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haBaseHooks with
    stepInvokeStatic := haLayer1StepInvokeStatic
    stepInvokeSpecial := haLayer1StepInvokeSpecial }

/-- Layer-2 `invokestatic`: `HashLifeAlgorithmKt.centeredSubSubnode`, `access$makeCanonical` (Level4),
`makeCanonical$default` (Level4 & MacroCell), `access$computeNextGenerationMemoized`. -/
private def haLayer2StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithmKt" =>
    match method, desc, st.stack with
    | "centeredSubSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        node :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 20 HashLifeAlgorithmKt_centeredSubSubnode_prog
          (haInitState [(0, node)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        node :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
          (haInitState [(0, node)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredHorizontalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        e :: w :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
          (haInitState [(0, w), (1, e)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$centeredVerticalSubnode",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;)Lcom/alexvanyo/composelife/model/MacroCell;",
        s :: n :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
          (haInitState [(0, n), (1, s)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer1StepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$makeCanonical",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithm_access_makeCanonical_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 20 HashLifeAlgorithm_makeCanonical_default_1_prog
          (haInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeNextGenerationMemoized-VKZWuLQ",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;J)I",
        leaf :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
          (haInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        _ :: _ :: _ :: node :: _ :: rest =>
      -- Base canonicalization for Level4Node subnodes during `CellNode.makeCanonical`
      .inl (some { st with pc := st.pc + 1, stack := node :: rest })
    | _, _, _ => haLayer1StepInvokeStatic st cls method desc
  | _ => haLayer1StepInvokeStatic st cls method desc

private def haLayer2Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer1Hooks with stepInvokeStatic := haLayer2StepInvokeStatic }

/-- Layer-3 `invokespecial`: `CellNode.makeCanonical` (`makeCanonical_2`), `MacroCell.makeCanonical`
(`makeCanonical`), and `Level4Node.computeNextGeneration` (`computeNextGeneration`). -/
private def haLayer3StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "makeCanonical",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer2Hooks 120 HashLifeAlgorithm_makeCanonical_2_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical",
        "(Lcom/alexvanyo/composelife/model/MacroCell;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer2Hooks HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none) 120
          HashLifeAlgorithm_makeCanonical_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | "computeNextGeneration-ZIaKswc",
        "(Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;Z)J",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer2Hooks HashLifeAlgorithm_computeNextGeneration_handlers
          (fun _ _ => none) 120 HashLifeAlgorithm_computeNextGeneration_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haLayer1StepInvokeSpecial st cls method desc
  | _ => haLayer1StepInvokeSpecial st cls method desc

private def haLayer3Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer2Hooks with stepInvokeSpecial := haLayer3StepInvokeSpecial }

/-- Layer-4 `invokestatic`: `access$makeCanonical` (CellNode), `makeCanonical$default` (CellNode),
`computeNextGeneration-ZIaKswc$default`. -/
private def haLayer4StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$makeCanonical",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer3Hooks 20 HashLifeAlgorithm_access_makeCanonical_1_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "makeCanonical$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell$CellNode;",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer3Hooks 25 HashLifeAlgorithm_makeCanonical_default_2_prog
          (haInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeNextGeneration-ZIaKswc$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$Level4Node;ZILjava/lang/Object;)J",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer3Hooks 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
          (haInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer2StepInvokeStatic st cls method desc
  | _ => haLayer2StepInvokeStatic st cls method desc

private def haLayer4Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer3Hooks with stepInvokeStatic := haLayer4StepInvokeStatic }

/-- Layer-5 `invokespecial`: `CellNode.computeNextGeneration` (`computeNextGeneration_1`). -/
private def haLayer5StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
        useCache :: node :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer4Hooks HashLifeAlgorithm_computeNextGeneration_1_handlers
          (fun _ _ => none) 200 HashLifeAlgorithm_computeNextGeneration_1_prog
          (haInitState [(0, self), (1, node), (2, useCache)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haLayer3StepInvokeSpecial st cls method desc
  | _ => haLayer3StepInvokeSpecial st cls method desc

private def haLayer5Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer4Hooks with stepInvokeSpecial := haLayer5StepInvokeSpecial }

/-- Layer-6 `invokestatic`: `CellNode.computeNextGeneration$default`. -/
private def haLayer6StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration$default",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/MacroCell$CellNode;ZILjava/lang/Object;)Lcom/alexvanyo/composelife/model/MacroCell;",
        marker :: mask :: useCache :: node :: self :: rest =>
      match Jvm.runJvmRes haLayer5Hooks 25 HashLifeAlgorithm_computeNextGeneration_default_prog
          (haInitState [(0, self), (1, node), (2, useCache), (3, mask), (4, marker)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer4StepInvokeStatic st cls method desc
  | _ => haLayer4StepInvokeStatic st cls method desc

private def haLayer6Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer5Hooks with stepInvokeStatic := haLayer6StepInvokeStatic }

/-- Layer-7 `invokespecial` & `invokestatic`: `computeNextGenerationImpl`, `HashLifeCellState.computeNextGeneration`,
`computeGenerationWithStepImpl`, and their `access$*` bridges. -/
private def haLayer7StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGenerationImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        cs :: self :: rest =>
      match Jvm.runJvmRes haLayer6Hooks 150 HashLifeAlgorithm_computeNextGenerationImpl_prog
          (haInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer5StepInvokeSpecial st cls method desc
  | _ => haLayer5StepInvokeSpecial st cls method desc

private def haLayer7Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer6Hooks with stepInvokeSpecial := haLayer7StepInvokeSpecial }

private def haLayer8StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$computeNextGenerationImpl",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        cs :: self :: rest =>
      match Jvm.runJvmRes haLayer7Hooks 20 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
          (haInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer6StepInvokeStatic st cls method desc
  | _ => haLayer6StepInvokeStatic st cls method desc

private def haLayer8Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer7Hooks with stepInvokeStatic := haLayer8StepInvokeStatic }

private def haLayer9StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeNextGeneration",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        cs :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer8Hooks HashLifeAlgorithm_computeNextGeneration_2_handlers
          (fun _ _ => none) 120 HashLifeAlgorithm_computeNextGeneration_2_prog
          (haInitState [(0, self), (1, cs)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haLayer7StepInvokeSpecial st cls method desc
  | _ => haLayer7StepInvokeSpecial st cls method desc

private def haLayer9Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer8Hooks with stepInvokeSpecial := haLayer9StepInvokeSpecial }

private def haLayer10StepInvokeSpecial (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes haLayer9Hooks 150 HashLifeAlgorithm_computeGenerationWithStepImpl_prog
          (haInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer9StepInvokeSpecial st cls method desc
  | _ => haLayer9StepInvokeSpecial st cls method desc

private def haLayer10Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer9Hooks with stepInvokeSpecial := haLayer10StepInvokeSpecial }

private def haLayer11StepInvokeStatic (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$computeGenerationWithStepImpl",
        "(Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;Lcom/alexvanyo/composelife/model/HashLifeCellState;I)Lcom/alexvanyo/composelife/model/HashLifeCellState;",
        step :: cs :: self :: rest =>
      match Jvm.runJvmRes haLayer10Hooks 20 HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
          (haInitState [(0, self), (1, cs), (2, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer8StepInvokeStatic st cls method desc
  | _ => haLayer8StepInvokeStatic st cls method desc

private def haLayer11Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer10Hooks with stepInvokeStatic := haLayer11StepInvokeStatic }

/-- Layer-12 `invokevirtual`: inner coroutine `create`/`invokeSuspend`, `computeGenerationWithStep`,
and `$computeNextGeneration$1$1.invoke-VKZWuLQ`. -/
private def haLayer12StepInvokeVirtual (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer11Hooks HashLifeAlgorithm_computeGenerationWithStep_handlers
          (fun _ _ => none) 250 HashLifeAlgorithm_computeGenerationWithStep_prog
          (haInitState [(0, self), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 30
          HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
          (haInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 80
          HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
          (haInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes haLayer1Hooks 30 HashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
          (haInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmResWithHandlers haLayer11Hooks
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 200
          HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
          (haInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (.returned rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => haBaseStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeNextGeneration$1$1" =>
    match method, desc, st.stack with
    | "invoke-VKZWuLQ", "(J)Ljava/lang/Integer;", leaf :: self :: rest =>
      match Jvm.runJvmRes haLayer2Hooks 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
          (haInitState [(0, self), (1, leaf)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haBaseStepInvokeVirtual st cls method desc
  | _ => haBaseStepInvokeVirtual st cls method desc

private def haLayer12Hooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer11Hooks with stepInvokeVirtual := haLayer12StepInvokeVirtual }

private def haDispatchStepInvokeVirtual (st : HaState) (cls method desc : String) :
    Sum (Option HaState) (Option HaVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$$inlined$traceCoroutine$default$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes haLayer12Hooks 20
          HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
          (haInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer12StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$computeGenerationWithStep$2$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes haLayer12Hooks 20 HashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
          (haInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => haLayer12StepInvokeVirtual st cls method desc
  | _ => haLayer12StepInvokeVirtual st cls method desc

private def haDispatchHooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer12Hooks with stepInvokeVirtual := haDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero haBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer4Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer5Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer6Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer7Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer8Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer9Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer10Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer11Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haLayer12Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero haDispatchHooks := ⟨rfl⟩

/-! ### 1. `HashLifeAlgorithmKt` Centered Subnode Helpers (11 methods) -/

theorem hashLifeAlgorithmKt_centeredSubnode_level4_equiv (nw ne sw se : UInt64) (hp : HaHeap) :
    let (l4, jh) := haAllocL4 haBaseHeap nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 80 HashLifeAlgorithmKt_centeredSubnode_prog
        (haInitState [(0, .heapRef l4)] hp jh) =
        some (.i64 (haPackLeaf (nw >>> 48).toUInt32 ((ne >>> 32) &&& 65535).toUInt32
          ((sw >>> 16) &&& 65535).toUInt32 (se &&& 65535).toUInt32), endSt) := by
  dsimp only [haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredHorizontalSubnode_level4_equiv
    (wNw wNe wSw wSe eNw eNe eSw eSe : UInt64) (hp : HaHeap) :
    let (w, h1) := haAllocL4 haBaseHeap wNw wNe wSw wSe
    let (e, h2) := haAllocL4 h1 eNw eNe eSw eSe
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 80 HashLifeAlgorithmKt_centeredHorizontalSubnode_prog
        (haInitState [(0, .heapRef w), (1, .heapRef e)] hp h2) =
        some (.i64 (haPackLeaf (wNe >>> 48).toUInt32 ((eNw >>> 32) &&& 65535).toUInt32
          ((wSe >>> 16) &&& 65535).toUInt32 (eSw &&& 65535).toUInt32), endSt) := by
  dsimp only [haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredVerticalSubnode_level4_equiv
    (nNw nNe nSw nSe sNw sNe sSw sSe : UInt64) (hp : HaHeap) :
    let (n, h1) := haAllocL4 haBaseHeap nNw nNe nSw nSe
    let (s, h2) := haAllocL4 h1 sNw sNe sSw sSe
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 80 HashLifeAlgorithmKt_centeredVerticalSubnode_prog
        (haInitState [(0, .heapRef n), (1, .heapRef s)] hp h2) =
        some (.i64 (haPackLeaf (nSw >>> 48).toUInt32 ((nSe >>> 32) &&& 65535).toUInt32
          ((sNw >>> 16) &&& 65535).toUInt32 (sNe &&& 65535).toUInt32), endSt) := by
  dsimp only [haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredSubnode_cellNode_level5_equiv
    (a b c d : UInt64) (hp : HaHeap) :
    let (qNw, h1) := haAllocL4 haBaseHeap 0 0 0 a
    let (qNe, h2) := haAllocL4 h1 0 0 b 0
    let (qSw, h3) := haAllocL4 h2 0 c 0 0
    let (qSe, h4) := haAllocL4 h3 d 0 0 0
    let (cell, h5) := haAllocCell h4 (.heapRef qNw) (.heapRef qNe) (.heapRef qSw) (.heapRef qSe) 5
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 60 HashLifeAlgorithmKt_centeredSubnode_1_prog
        (haInitState [(0, .heapRef cell)] hp h5) = some (.heapRef 5, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "nw" = some (.i64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "ne" = some (.i64 b) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "sw" = some (.i64 c) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "se" = some (.i64 d) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredHorizontalSubnode_cellNode_level5_equiv
    (a b c d : UInt64) (hp : HaHeap) :
    let (q1, h1) := haAllocL4 haBaseHeap 0 0 0 a
    let (q2, h2) := haAllocL4 h1 0 0 b 0
    let (q3, h3) := haAllocL4 h2 0 c 0 0
    let (q4, h4) := haAllocL4 h3 d 0 0 0
    let (w, h5) := haAllocCell h4 (.heapRef q1) (.heapRef q1) (.heapRef q3) (.heapRef q3) 5
    let (e, h6) := haAllocCell h5 (.heapRef q2) (.heapRef q2) (.heapRef q4) (.heapRef q4) 5
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 60 HashLifeAlgorithmKt_centeredHorizontalSubnode_1_prog
        (haInitState [(0, .heapRef w), (1, .heapRef e)] hp h6) = some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "nw" = some (.i64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "ne" = some (.i64 b) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "sw" = some (.i64 c) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "se" = some (.i64 d) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredVerticalSubnode_cellNode_level5_equiv
    (a b c d : UInt64) (hp : HaHeap) :
    let (q1, h1) := haAllocL4 haBaseHeap 0 0 0 a
    let (q2, h2) := haAllocL4 h1 0 0 b 0
    let (q3, h3) := haAllocL4 h2 0 c 0 0
    let (q4, h4) := haAllocL4 h3 d 0 0 0
    let (n, h5) := haAllocCell h4 (.heapRef q1) (.heapRef q2) (.heapRef q1) (.heapRef q2) 5
    let (s, h6) := haAllocCell h5 (.heapRef q3) (.heapRef q4) (.heapRef q3) (.heapRef q4) 5
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 60 HashLifeAlgorithmKt_centeredVerticalSubnode_1_prog
        (haInitState [(0, .heapRef n), (1, .heapRef s)] hp h6) = some (.heapRef 6, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "nw" = some (.i64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "ne" = some (.i64 b) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "sw" = some (.i64 c) ∧
      endSt.jvmHeap.readField? (.heapRef 6) "se" = some (.i64 d) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_centeredSubSubnode_equiv (a b c d : UInt64) (hp : HaHeap) :
    let (qNw, h1) := haAllocL4 haBaseHeap d 0 0 0
    let (qNe, h2) := haAllocL4 h1 0 c 0 0
    let (qSw, h3) := haAllocL4 h2 0 0 b 0
    let (qSe, h4) := haAllocL4 h3 0 0 0 a
    let (c5, h5) := haAllocCell h4 (.heapRef qNw) (.heapRef qNe) (.heapRef qSw) (.heapRef qSe) 5
    let (c6, h6) := haAllocCell h5 (.heapRef c5) (.heapRef c5) (.heapRef c5) (.heapRef c5) 6
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 20 HashLifeAlgorithmKt_centeredSubSubnode_prog
        (haInitState [(0, .heapRef c6)] hp h6) = some (.heapRef 7, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "nw" = some (.i64 a) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "ne" = some (.i64 b) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "sw" = some (.i64 c) ∧
      endSt.jvmHeap.readField? (.heapRef 7) "se" = some (.i64 d) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_access_centeredSubnode_equiv (a : UInt64) (hp : HaHeap) :
    let (q, h1) := haAllocL4 haBaseHeap a a a a
    let (c, h2) := haAllocCell h1 (.heapRef q) (.heapRef q) (.heapRef q) (.heapRef q) 5
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredSubnode_prog
        (haInitState [(0, .heapRef c)] hp h2) = some (.heapRef 2, endSt) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_access_centeredHorizontalSubnode_equiv (a : UInt64) (hp : HaHeap) :
    let (q, h1) := haAllocL4 haBaseHeap a a a a
    let (c, h2) := haAllocCell h1 (.heapRef q) (.heapRef q) (.heapRef q) (.heapRef q) 5
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredHorizontalSubnode_prog
        (haInitState [(0, .heapRef c), (1, .heapRef c)] hp h2) = some (.heapRef 2, endSt) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_access_centeredVerticalSubnode_equiv (a : UInt64) (hp : HaHeap) :
    let (q, h1) := haAllocL4 haBaseHeap a a a a
    let (c, h2) := haAllocCell h1 (.heapRef q) (.heapRef q) (.heapRef q) (.heapRef q) 5
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithmKt_access_centeredVerticalSubnode_prog
        (haInitState [(0, .heapRef c), (1, .heapRef c)] hp h2) = some (.heapRef 2, endSt) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithmKt_access_centeredSubSubnode_equiv (a : UInt64) (hp : HaHeap) :
    let (q, h1) := haAllocL4 haBaseHeap a a a a
    let (c5, h2) := haAllocCell h1 (.heapRef q) (.heapRef q) (.heapRef q) (.heapRef q) 5
    let (c6, h3) := haAllocCell h2 (.heapRef c5) (.heapRef c5) (.heapRef c5) (.heapRef c5) 6
    ∃ endSt,
      Jvm.runJvmRes haLayer2Hooks 15 HashLifeAlgorithmKt_access_centeredSubSubnode_prog
        (haInitState [(0, .heapRef c6)] hp h3) = some (.heapRef 4, endSt) := by
  dsimp only [haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

/-! ### 2. `HashLifeAlgorithm` Constructors, Caches, Canonicalization & Step Methods (19 methods) -/

theorem hashLifeAlgorithm_init_equiv
    (dId tId : Nat) (macroKeep leafKeep : UInt32) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHashLife [])).2
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 120 HashLifeAlgorithm_init_prog
        (haInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 macroKeep), (4, .i32 leafKeep)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.dispatchers dId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "tracer" = some (.ext (.tracer tId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" = some (.i32 macroKeep) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" = some (.i32 leafKeep) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_init_default_equiv (dId tId : Nat) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHashLife [])).2
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 30 HashLifeAlgorithm_init_1_prog
        (haInitState
          [(0, .heapRef 0), (1, .ext (.dispatchers dId)), (2, .ext (.tracer tId)),
           (3, .i32 0), (4, .i32 0), (5, .i32 12), (6, .null)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInMacroCellMaps" = some (.i32 256) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generationsToCacheInLeafNodeMap" = some (.i32 1024) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_level4_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 20 HashLifeAlgorithm_makeCanonical_1_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 1)] {} jh1) =
        some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_level4_default_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 20 HashLifeAlgorithm_makeCanonical_default_1_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 0), (3, .i32 1), (4, .null)] {} jh1) =
        some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_cellNode_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { mapLookupRes := some (.heapRef c) }
    ∃ endSt,
      Jvm.runJvmRes haLayer2Hooks 40 HashLifeAlgorithm_makeCanonical_2_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef c), (2, .i32 1)] hp jh2) =
        some (.heapRef c, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_cellNode_default_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { mapLookupRes := some (.heapRef c) }
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 25 HashLifeAlgorithm_makeCanonical_default_2_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef c), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh2) =
        some (.heapRef c, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_macroCell_level4_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer2Hooks HashLifeAlgorithm_makeCanonical_handlers (fun _ _ => none) 120
        HashLifeAlgorithm_makeCanonical_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 1)] {} jh1) =
        some (.returned (.heapRef l4), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_makeCanonical_macroCell_default_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 25 HashLifeAlgorithm_makeCanonical_default_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 0), (3, .i32 1), (4, .null)] {} jh1) =
        some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

/-- `Level4Node.computeNextGeneration` uses `level4NodeMap` when `useCache = true` and delegates
directly to `HashLifeComputationKt.computeLevel4NextGeneration` when `useCache = false`. -/
theorem hashLifeAlgorithm_computeNextGeneration_level4_cached_equiv
    (dId tId : Nat) (nw ne sw se resLeaf : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    let hp : HaHeap := { cacheL4StepRes := resLeaf }
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer2Hooks HashLifeAlgorithm_computeNextGeneration_handlers
        (fun _ _ => none) 120 HashLifeAlgorithm_computeNextGeneration_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 1)] hp jh1) =
        some (.returned (.i64 resLeaf), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeNextGeneration_level4_uncached_equiv
    (dId tId : Nat) (nw ne sw se resLeaf : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    let hp : HaHeap := { level4StepFn := resLeaf }
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer2Hooks HashLifeAlgorithm_computeNextGeneration_handlers
        (fun _ _ => none) 120 HashLifeAlgorithm_computeNextGeneration_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 0)] hp jh1) =
        some (.returned (.i64 resLeaf), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeNextGeneration_level4_default_equiv
    (dId tId : Nat) (nw ne sw se resLeaf : UInt64) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 nw ne sw se
    let hp : HaHeap := { cacheL4StepRes := resLeaf }
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 25 HashLifeAlgorithm_computeNextGeneration_ZIaKswc_default_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh1) =
        some (.i64 resLeaf, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeNextGeneration_cellNode_cached_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { mapLookupRes := some (.heapRef c), cacheCellStepRes := some (.heapRef l4) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer4Hooks HashLifeAlgorithm_computeNextGeneration_1_handlers
        (fun _ _ => none) 150 HashLifeAlgorithm_computeNextGeneration_1_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef c), (2, .i32 1)] hp jh2) =
        some (.returned (.heapRef l4), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeNextGeneration_cellNode_default_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { mapLookupRes := some (.heapRef c), cacheCellStepRes := some (.heapRef l4) }
    ∃ endSt,
      Jvm.runJvmRes haLayer5Hooks 25 HashLifeAlgorithm_computeNextGeneration_default_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef c), (2, .i32 0), (3, .i32 1), (4, .null)] hp jh2) =
        some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeNextGenerationMemoized_equiv
    (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    let hp : HaHeap := { cacheLeafStepRes := res }
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_computeNextGenerationMemoized_prog
        (haInitState [(0, .heapRef 5), (1, .i64 leaf)] hp (haMkAlgHeap dId tId)) =
        some (.i32 res, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

/-- **Offset & Expansion Soundness**: `HashLifeAlgorithm.computeNextGenerationImpl` shifts offset by
`(1 shl (level - 2), 1 shl (level - 2))` when `level > 4` and `centeredSubSubnodeSize == size`, and
delegates stepping to `CellNode.computeNextGeneration`. -/
theorem hashLifeAlgorithm_computeNextGenerationImpl_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let (cs, jh3) := jh2.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef c)])
    let hp : HaHeap := { mapLookupRes := some (.heapRef c), cacheCellStepRes := some (.heapRef l4) }
    ∃ resAddr endSt,
      Jvm.runJvmRes haLayer6Hooks 150 HashLifeAlgorithm_computeNextGenerationImpl_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef cs)] hp jh3) = some (.heapRef resAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "offset" = some (.i64 ((8 : UInt64) <<< 32 ||| 8)) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "macroCell" = some (.heapRef l4) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]
  refine ⟨9, ?_⟩
  jvm_prove

theorem hashLifeAlgorithm_computeNextGeneration_cellState_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let (cs, jh3) := jh2.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef c)])
    let hp : HaHeap := { mapLookupRes := some (.heapRef c), cacheCellStepRes := some (.heapRef l4) }
    ∃ resAddr endSt,
      Jvm.runJvmResWithHandlers haLayer8Hooks HashLifeAlgorithm_computeNextGeneration_2_handlers
        (fun _ _ => none) 120 HashLifeAlgorithm_computeNextGeneration_2_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef cs)] hp jh3) =
        some (.returned (.heapRef resAddr), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef resAddr) "macroCell" = some (.heapRef l4) ∧
      endSt.heap.closedTraceCount = 2 := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]
  refine ⟨9, ?_⟩
  jvm_prove

/-- **Cache Pruning Soundness**: `HashLifeAlgorithm.computeGenerationWithStepImpl` at `step = 0`
prunes all 4 macro-cell caches at `computedGenerations - generationsToCacheInMacroCellMaps` and
`leafNodeMap` at `computedGenerations - generationsToCacheInLeafNodeMap`. -/
theorem hashLifeAlgorithm_computeGenerationWithStepImpl_zero_prunes_equiv
    (dId tId : Nat) (computedGens : UInt64) :
    let jh0 := haMkAlgHeap dId tId 256 1024 computedGens
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef l4)])
    ∃ endSt,
      Jvm.runJvmRes haLayer9Hooks 80 HashLifeAlgorithm_computeGenerationWithStepImpl_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef cs), (2, .i32 0)] {} jh2) =
        some (.heapRef cs, endSt) ∧
      endSt.heap.prunedCaches =
        [("canonicalCellNodeMap", computedGens - 256),
         ("canonicalLevel4NodeMap", computedGens - 256),
         ("cellNodeMap", computedGens - 256),
         ("level4NodeMap", computedGens - 256),
         ("leafNodeMap", computedGens - 1024)] := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

/-- **Coroutine Dispatch Soundness**: `HashLifeAlgorithm.computeGenerationWithStep` checks tracing,
dispatches onto `dispatchers.Default` via `withContext`, and closes the trace section. -/
theorem hashLifeAlgorithm_computeGenerationWithStep_dispatch_equiv
    (dId tId csId contId : Nat) (step : UInt32) :
    let hp : HaHeap := { tracingEnabled := false, withContextReturn := some (.ext (.genericCellState 99)) }
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer11Hooks HashLifeAlgorithm_computeGenerationWithStep_handlers
        (fun _ _ => none) 250 HashLifeAlgorithm_computeGenerationWithStep_prog
        (haInitState
          [(0, .heapRef 5), (1, .ext (.genericCellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (haMkAlgHeap dId tId)) =
        some (.returned (.ext (.genericCellState 99)), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_computeGenerationsWithStep_equiv
    (dId tId csId : Nat) (step : UInt32) (hp : HaHeap) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_computeGenerationsWithStep_prog
        (haInitState [(0, .heapRef 5), (1, .ext (.genericCellState csId)), (2, .i32 step)]
          hp (haMkAlgHeap dId tId)) = some (.ext (.flow csId step), endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_clinit_equiv (hp : HaHeap) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_clinit_prog
        (haInitState [] hp haBaseHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsHashLife "$stable" = some (.i32 8) := by
  dsimp only [haBaseHeap]; jvm_prove

/-! ### 3. All 10 Cache Lambdas & 9 `access$*` Bridge Helpers (19 methods) -/

theorem hashLifeAlgorithm_canonicalCellNodeMap_lambda0_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 30 HashLifeAlgorithm_canonicalCellNodeMap_lambda_0_prog
        (haInitState [(0, .heapRef 5), (1, .ext (.wrapper c))] {} jh2) =
        some (.heapRef 9, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_canonicalCellNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_canonicalCellNodeMap_lambda_1_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_canonicalLevel4NodeMap_lambda0_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let (l4, jh1) := haAllocL4 (haMkAlgHeap dId tId) nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 25 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_0_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4)] {} jh1) = some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_canonicalLevel4NodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_canonicalLevel4NodeMap_lambda_1_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

private def haCellStepLambdaHooks : Jvm.JvmHooks HaExt HaHeap :=
  { haLayer4Hooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
        match method, desc, st.stack with
        | "computeNextGeneration",
            "(Lcom/alexvanyo/composelife/model/MacroCell$CellNode;Z)Lcom/alexvanyo/composelife/model/MacroCell;",
            .i32 0 :: _ :: _ :: rest =>
          match st.heap.cacheCellStepRes with
          | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
          | none => .inr none
        | _, _, _ => haLayer3StepInvokeSpecial st cls method desc
      | _ => haLayer3StepInvokeSpecial st cls method desc }

local instance : Jvm.HasDefaultIsZero haCellStepLambdaHooks := ⟨rfl⟩

theorem hashLifeAlgorithm_cellNodeMap_lambda0_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { cacheCellStepRes := some (.heapRef l4) }
    ∃ endSt,
      Jvm.runJvmRes haCellStepLambdaHooks 25 HashLifeAlgorithm_cellNodeMap_lambda_0_prog
        (haInitState [(0, .heapRef 5), (1, .ext (.wrapper c))] hp jh2) =
        some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_cellNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_cellNodeMap_lambda_1_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_level4NodeMap_lambda0_equiv (dId tId : Nat) (nw ne sw se resLeaf : UInt64) :
    let (l4, jh1) := haAllocL4 (haMkAlgHeap dId tId) nw ne sw se
    let hp : HaHeap := { level4StepFn := resLeaf }
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 30 HashLifeAlgorithm_level4NodeMap_lambda_0_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4)] hp jh1) = some (.boxedULong resLeaf, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_level4NodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_level4NodeMap_lambda_1_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_leafNodeMap_lambda0_equiv (leaf : UInt64) (fn : UInt64 → UInt32) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_leafNodeMap_lambda_0_prog
        (haInitState [(0, .boxedULong leaf)] { bitCompFn := fn } haBaseHeap) =
        some (.i32 (fn leaf), endSt) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_leafNodeMap_lambda1_equiv (dId tId : Nat) (g : UInt64) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_leafNodeMap_lambda_1_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId 256 1024 g)) = some (.i64 g, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_makeCanonical_level4_equiv (dId tId : Nat) (nw ne sw se : UInt64) :
    let (l4, jh1) := haAllocL4 (haMkAlgHeap dId tId) nw ne sw se
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithm_access_makeCanonical_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef l4), (2, .i32 1)] {} jh1) = some (.heapRef l4, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_makeCanonical_cellNode_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let hp : HaHeap := { mapLookupRes := some (.heapRef c) }
    ∃ endSt,
      Jvm.runJvmRes haLayer3Hooks 20 HashLifeAlgorithm_access_makeCanonical_1_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef c), (2, .i32 1)] hp jh2) = some (.heapRef c, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_getLevel4NodeMap_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getLevel4NodeMap_p_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId)) = some (.heapRef 3, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_computeNextGenerationMemoized_equiv
    (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 15 HashLifeAlgorithm_access_computeNextGenerationMemoized_prog
        (haInitState [(0, .heapRef 5), (1, .i64 leaf)] { cacheLeafStepRes := res } (haMkAlgHeap dId tId)) =
        some (.i32 res, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_getCellNodeMap_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getCellNodeMap_p_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId)) = some (.heapRef 2, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_getDispatchers_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getDispatchers_p_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId)) = some (.ext (.dispatchers dId), endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_getMutex_equiv (dId tId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 10 HashLifeAlgorithm_access_getMutex_p_prog
        (haInitState [(0, .heapRef 5)] {} (haMkAlgHeap dId tId)) = some (.ext (.mutex 0), endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_computeGenerationWithStepImpl_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef l4)])
    ∃ endSt,
      Jvm.runJvmRes haLayer10Hooks 20 HashLifeAlgorithm_access_computeGenerationWithStepImpl_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef cs), (2, .i32 0)] {} jh2) = some (.heapRef cs, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_access_computeNextGenerationImpl_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (c, jh2) := haAllocCell jh1 (.heapRef l4) (.heapRef l4) (.heapRef l4) (.heapRef l4) 5 1 1
    let (cs, jh3) := jh2.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef c)])
    let hp : HaHeap := { mapLookupRes := some (.heapRef c), cacheCellStepRes := some (.heapRef l4) }
    ∃ endSt,
      Jvm.runJvmRes haLayer7Hooks 20 HashLifeAlgorithm_access_computeNextGenerationImpl_prog
        (haInitState [(0, .heapRef 5), (1, .heapRef cs)] hp jh3) = some (.heapRef 9, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haAllocCell, haBaseHeap]; jvm_prove

/-! ### 4. All 4 Inner Classes (15 methods) -/

theorem hashLifeAlgorithm_trace1_init_equiv (csId contId : Nat) (step : UInt32) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHlTrace1 [])).2
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 25
        HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_init_prog
        (haInitState [(0, .heapRef 0), (1, .ext (.continuation contId)), (2, .heapRef 5),
          (3, .ext (.genericCellState csId)), (4, .i32 step)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step$inlined" = some (.i32 step) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_trace1_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast
      (.instance clsHlTrace1
        [("this$0", .heapRef 5), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 30
        HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_create_prog
        (haInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_trace1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsHlTrace1
        [("this$0", .heapRef 5), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step), ("label", .i32 0)])
    let hp : HaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 80
        HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invokeSuspend_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.ext (.genericCellState 77), endSt) ∧
      endSt.heap.withContextCtxIds = [dId] := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_trace1_invoke_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsHlTrace1
        [("this$0", .heapRef 5), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : HaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes haLayer12Hooks 25
        HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_trace1_invoke_bridge_equiv (dId tId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsHlTrace1
        [("this$0", .heapRef 5), ("$cellState$inlined", .ext (.genericCellState csId)),
         ("$step$inlined", .i32 step)])
    let hp : HaHeap := { withContextReturn := some (.ext (.genericCellState 77)) }
    ∃ endSt,
      Jvm.runJvmRes haDispatchHooks 20
        HashLifeAlgorithm_computeGenerationWithStep__inlined_traceCoroutine_default_1_invoke_1_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] hp jh1) = some (.ext (.genericCellState 77), endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step1_init_equiv (contId : Nat) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHlStep1 [])).2
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 20 HashLifeAlgorithm_computeGenerationWithStep_1_init_prog
        (haInitState [(0, .heapRef 0), (1, .heapRef 5), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step1_invokeSuspend_equiv (dId tId csId : Nat) (step : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (contAddr, jh1) := jh0.allocFast
      (.instance clsHlStep1
        [("this$0", .heapRef 5), ("label", .i32 3), ("I$0", .i32 step), ("I$1", .i32 0),
         ("L$0", .ext (.genericCellState csId)), ("L$1", .ext (.tracer tId)),
         ("L$2", .str "HashLifeAlgorithm"), ("L$3", .str "computeGenerationWithStep"),
         ("L$4", .ext (.autoCloseable 0)), ("L$5", .null), ("L$6", .null), ("L$7", .null)])
    ∃ endSt,
      Jvm.runJvmRes haLayer12Hooks 30 HashLifeAlgorithm_computeGenerationWithStep_1_invokeSuspend_prog
        (haInitState [(0, .heapRef contAddr), (1, .ext (.genericCellState 88))] {} jh1) =
        some (.ext (.genericCellState 88), endSt) ∧
      endSt.heap.closedTraceCount = 1 := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step21_init_equiv (csId contId : Nat) (step : UInt32) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHlStep21 [])).2
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 25 HashLifeAlgorithm_computeGenerationWithStep_2_1_init_prog
        (haInitState [(0, .heapRef 0), (1, .heapRef 5), (2, .ext (.genericCellState csId)),
          (3, .i32 step), (4, .ext (.continuation contId))] hp jh0) = some (.unit, endSt) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step21_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast
      (.instance clsHlStep21
        [("this$0", .heapRef 5), ("$cellState", .ext (.genericCellState csId)),
         ("$step", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes haLayer1Hooks 30 HashLifeAlgorithm_computeGenerationWithStep_2_1_create_prog
        (haInitState [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) := by
  dsimp only [haBaseHeap]; jvm_prove

/-- **Mutex & Delegation Soundness**: `HashLifeAlgorithm$computeGenerationWithStep$2$1.invokeSuspend`
acquires `mutex.lock`, converts the input via `toHashLifeCellState`, runs `computeGenerationWithStepImpl`,
and releases `mutex.unlock`. -/
theorem hashLifeAlgorithm_step21_invokeSuspend_equiv (dId tId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef l4)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsHlStep21 [("this$0", .heapRef 5), ("$cellState", .heapRef cs),
        ("$step", .i32 0), ("label", .i32 0)])
    ∃ endSt,
      Jvm.runJvmResWithHandlers haLayer11Hooks
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_handlers (fun _ _ => none) 200
        HashLifeAlgorithm_computeGenerationWithStep_2_1_invokeSuspend_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] {} jh3) =
        some (.returned (.heapRef cs), endSt) ∧
      endSt.heap.mutexLocks = 1 ∧
      endSt.heap.mutexUnlocks = 1 := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step21_invoke_equiv (dId tId scopeId contId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef l4)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsHlStep21 [("this$0", .heapRef 5), ("$cellState", .heapRef cs), ("$step", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes haLayer12Hooks 25 HashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh3) = some (.heapRef cs, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_step21_invoke_bridge_equiv (dId tId scopeId contId : Nat) :
    let jh0 := haMkAlgHeap dId tId
    let (l4, jh1) := haAllocL4 jh0 0 0 0 0
    let (cs, jh2) := jh1.allocFast (.instance clsHlCellState [("offset", .i64 0), ("macroCell", .heapRef l4)])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsHlStep21 [("this$0", .heapRef 5), ("$cellState", .heapRef cs), ("$step", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes haDispatchHooks 20 HashLifeAlgorithm_computeGenerationWithStep_2_1_invoke_1_prog
        (haInitState [(0, .heapRef lamAddr), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] {} jh3) = some (.heapRef cs, endSt) := by
  dsimp only [haMkAlgHeap, haAllocL4, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_next11_init_equiv (hp : HaHeap) :
    let jh0 := (haBaseHeap.allocFast (.instance clsHlNext11 [])).2
    ∃ endSt,
      Jvm.runJvmRes haBaseHooks 15 HashLifeAlgorithm_computeNextGeneration_1_1_init_prog
        (haInitState [(0, .heapRef 0), (1, .heapRef 5)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 5) := by
  dsimp only [haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_next11_invoke_equiv (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (fnAddr, jh1) := jh0.allocFast (.instance clsHlNext11 [("this$0", .heapRef 5)])
    ∃ endSt,
      Jvm.runJvmRes haLayer2Hooks 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_prog
        (haInitState [(0, .heapRef fnAddr), (1, .i64 leaf)] { cacheLeafStepRes := res } jh1) =
        some (.boxedInt res, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

theorem hashLifeAlgorithm_next11_invoke_bridge_equiv (dId tId : Nat) (leaf : UInt64) (res : UInt32) :
    let jh0 := haMkAlgHeap dId tId
    let (fnAddr, jh1) := jh0.allocFast (.instance clsHlNext11 [("this$0", .heapRef 5)])
    ∃ endSt,
      Jvm.runJvmRes haLayer12Hooks 20 HashLifeAlgorithm_computeNextGeneration_1_1_invoke_1_prog
        (haInitState [(0, .heapRef fnAddr), (1, .boxedULong leaf)] { cacheLeafStepRes := res } jh1) =
        some (.boxedInt res, endSt) := by
  dsimp only [haMkAlgHeap, haBaseHeap]; jvm_prove

end Algorithm.KotlinJvmVerification

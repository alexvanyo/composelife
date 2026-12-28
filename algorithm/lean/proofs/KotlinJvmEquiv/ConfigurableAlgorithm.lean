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

import ComposeLife.Algorithm.Contract
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Semantics
import Jvm.Tactics
import KotlinJvmBytecode

/-!
# JVM Bytecode Equivalence Proofs for `ConfigurableGameOfLifeAlgorithm` & All 10 Inner Classes

Formally verifies all 44 lifted methods across `ConfigurableGameOfLifeAlgorithm` and its 10
coroutine/flow inner classes, proving:
1. **Exact Algorithm Dispatch (`getCurrentAlgorithm`)**:
   Maps `ResourceState.Success(AlgorithmType.*)` to the exact backing `GameOfLifeAlgorithm`:
   - `NaiveAlgorithm` → `naiveGameOfLifeAlgorithm`
   - `HashLifeAlgorithm` → `hashLifeAlgorithm`
   - `LeanHashLifeAlgorithm` → `leanHashLifeAlgorithm`
   - `FlatLeanHashLifeAlgorithm` → `flatLeanHashLifeAlgorithm`
   and preserves `ResourceState.Loading` and `ResourceState.Failure(throwable)`.
2. **Exact Single-Step Dispatch & Fallback (`computeGenerationWithStep`)**:
   Delegates to the selected algorithm; catches `FlatHashLifeArenaException` and falls back to
   `hashLifeAlgorithm` iff `algorithm === flatLeanHashLifeAlgorithm` (otherwise rethrows).
3. **Exact Stream Fallback & Live Algorithm Switching (`computeGenerationsWithStep`)**:
   Wraps `flatLeanHashLifeAlgorithm` in `computeGenerationsWithStepWithFallback$1` (tracking
   `lastState` and calling `emitAll(hashLifeAlgorithm.computeGenerationsWithStep(lastState, step))`
   on `FlatHashLifeArenaException`), and cancels/replaces `cellStateChannel` inside `select` on
   each algorithm update while forwarding emitted cell states.
4. **Cross-Module Contract Discharge**:
   Discharges `ComposeLife.Algorithm.Contract.ConfigurableGameOfLifeAlgorithmContract` directly
   against the lifted JVM bytecode.
-/

namespace Algorithm.KotlinJvmVerification

open Algorithm.KotlinJvmBytecode
open ComposeLife.Algorithm.Contract

set_option maxRecDepth 6000

/-! ### Domain Model & 2-Level Hook Dispatchers -/

/-- Mathematical model of `ResourceState<AlgorithmType>`. -/
private inductive CfgPrefState where
  | loading
  | success (choice : AlgorithmChoice)
  | failure (errId : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Extension values for `ConfigurableGameOfLifeAlgorithm` verification. -/
private inductive CfgExt where
  | unitObj
  | suspended
  | preferences (id : Nat)
  | naiveAlg
  | hashLifeAlg
  | leanHashLifeAlg
  | flatLeanHashLifeAlg
  | algType (ch : AlgorithmChoice)
  | resourceLoading
  | throwable (id : Nat)
  | cellState (id : Nat)
  | continuation (id : Nat)
  | coroutineCtx (active : Bool)
  | producerScope (id : Nat)
  | flowCollector (id : Nat)
  | flow (tag : String) (csId : Nat) (step : UInt32)
  | flowWrapped (innerAddr : Nat)
  | channel (tag : String) (csId : Nat) (step : UInt32)
  | selectClause (tag : String)
  | fn0Snapshot (cfgAddr : Nat)
  deriving Repr, Inhabited

/-- Auxiliary heap state for `ConfigurableGameOfLifeAlgorithm` proofs. -/
private structure CfgHeap where
  prefState : CfgPrefState := .loading
  /-- Step function per algorithm choice: `(choice, cellStateId, step) ↦ nextCellStateId`. -/
  stepFn : AlgorithmChoice → Nat → UInt32 → Nat := fun _ cs _ => cs
  /-- Whether `computeGenerationWithStep` suspends on first call. -/
  suspendOnFirstSuccess : Bool := false
  suspendOnStep : Bool := false
  suspendOnSend : Bool := false
  suspendOnCollect : Bool := false
  suspendOnEmit : Bool := false
  suspendOnSelect : Bool := false
  /-- Whether `flatLeanHashLifeAlgorithm` throws `FlatHashLifeArenaException`. -/
  throwFlatArenaEx : Bool := false
  /-- Whether `select` loop runs one iteration then becomes inactive. -/
  activeStepsRemaining : Nat := 0
  /-- Recorded side effects for behavioral assertions. -/
  cancelledChannels : List String := []
  emittedCellStates : List Nat := []
  emittedAlgs : List AlgorithmChoice := []
  sentCellStates : List Nat := []
  emittedAllFlows : List (String × Nat × UInt32) := []
  collectedFlows : List (String × Nat × UInt32) := []
  registeredSelectClauses : List String := []
  deriving Inhabited

private abbrev CfgVal := Jvm.JvmVal CfgExt
private abbrev CfgState := Jvm.JvmState CfgExt CfgHeap

private def cfgInitState (slots : List (Nat × CfgVal))
    (hp : CfgHeap := {}) (jh : Jvm.JvmHeap CfgExt := {}) : CfgState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private abbrev clsCfg := "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm"
private abbrev clsCfgStep1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1"
private abbrev clsCfgSteps1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1"
private abbrev clsCfgSteps111 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1"
private abbrev clsCfgSteps112 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2"
private abbrev clsCfgMap1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1"
private abbrev clsCfgMap11 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$1"
private abbrev clsCfgMap12 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2"
private abbrev clsCfgMap121 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2$1"
private abbrev clsCfgFallback1 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1"
private abbrev clsCfgFallback11 :=
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1$1"
private abbrev clsFlatEx := "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException"
private abbrev clsResSuccess := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private abbrev clsResFailure := "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private abbrev clsResLoading := "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"

private def cfgIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm",
      "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading",
      "com/alexvanyo/composelife/resourcestate/ResourceState"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/RuntimeException"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Exception"
  | "com/alexvanyo/composelife/algorithm/FlatHashLifeArenaException", "java/lang/Throwable"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable"
  | "kotlinx/coroutines/selects/SelectImplementation", "kotlinx/coroutines/selects/SelectBuilder"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1",
      "kotlinx/coroutines/flow/Flow"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2",
      "kotlinx/coroutines/flow/FlowCollector"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1",
      "kotlin/jvm/functions/Function2"
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1$1",
      "kotlinx/coroutines/flow/FlowCollector" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

private def cfgCheckExtType (c : String) (ext : CfgExt) : Bool :=
  match c, ext with
  | "java/lang/Object", _ => true
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferences", .preferences _ => true
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm", .naiveAlg => true
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm", .hashLifeAlg => true
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm", .leanHashLifeAlg => true
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm", .flatLeanHashLifeAlg => true
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .naiveAlg => true
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .hashLifeAlg => true
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .leanHashLifeAlg => true
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm", .flatLeanHashLifeAlg => true
  | "com/alexvanyo/composelife/preferences/AlgorithmType", .algType _ => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState", .resourceLoading => true
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", .resourceLoading => true
  | "java/lang/Throwable", .throwable _ => true
  | "com/alexvanyo/composelife/model/CellState", .cellState _ => true
  | "kotlin/coroutines/Continuation", .continuation _ => true
  | "kotlin/coroutines/CoroutineContext", .coroutineCtx _ => true
  | "kotlinx/coroutines/channels/ProducerScope", .producerScope _ => true
  | "kotlinx/coroutines/CoroutineScope", .producerScope _ => true
  | "kotlinx/coroutines/flow/FlowCollector", .flowCollector _ => true
  | "kotlinx/coroutines/flow/Flow", .flow _ _ _ => true
  | "kotlinx/coroutines/flow/Flow", .flowWrapped _ => true
  | "kotlinx/coroutines/channels/ReceiveChannel", .channel _ _ _ => true
  | "kotlinx/coroutines/selects/SelectClause1", .selectClause _ => true
  | "kotlin/jvm/functions/Function0", .fn0Snapshot _ => true
  | _, _ => false

private def cfgCheckInstanceOf (cls : String) (v : CfgVal) : Bool :=
  Jvm.defaultCheckInstanceOf cfgCheckExtType cls v

private def cfgCheckCast (cls : String) (v : CfgVal) : Option CfgVal :=
  Jvm.defaultCheckCast (fun c ext => if cfgCheckExtType c ext then some (.ext ext) else none) cls v

private def cfgBeqRefExt : CfgExt → CfgExt → Option Bool
  | .suspended, .suspended => some true
  | .suspended, _ => some false
  | _, .suspended => some false
  | .unitObj, .unitObj => some true
  | .resourceLoading, .resourceLoading => some true
  | .resourceLoading, _ => some false
  | _, .resourceLoading => some false
  | .algType a, .algType b => some (a == b)
  | .naiveAlg, .naiveAlg => some true
  | .hashLifeAlg, .hashLifeAlg => some true
  | .leanHashLifeAlg, .leanHashLifeAlg => some true
  | .flatLeanHashLifeAlg, .flatLeanHashLifeAlg => some true
  | .naiveAlg, .flatLeanHashLifeAlg => some false
  | .hashLifeAlg, .flatLeanHashLifeAlg => some false
  | .leanHashLifeAlg, .flatLeanHashLifeAlg => some false
  | .flatLeanHashLifeAlg, .naiveAlg => some false
  | .flatLeanHashLifeAlg, .hashLifeAlg => some false
  | .flatLeanHashLifeAlg, .leanHashLifeAlg => some false
  | .cellState a, .cellState b => some (a == b)
  | _, _ => none

private def cfgChoiceOfAlg : CfgExt → Option AlgorithmChoice
  | .naiveAlg => some .naive
  | .hashLifeAlg => some .hashLife
  | .leanHashLifeAlg => some .leanHashLife
  | .flatLeanHashLifeAlg => some .flatLeanHashLife
  | _ => none

/-- Canonical static fields needed by `ConfigurableGameOfLifeAlgorithm` and its inner classes. -/
private def cfgBaseHeap : Jvm.JvmHeap CfgExt :=
  let h0 : Jvm.JvmHeap CfgExt := {}
  let h1 := h0.setStatic "kotlin/Unit" "INSTANCE" (.ext .unitObj)
  let h2 := h1.setStatic clsResLoading "INSTANCE" (.ext .resourceLoading)
  let h3 := h2.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$NaiveAlgorithm"
    "INSTANCE" (.ext (.algType .naive))
  let h4 := h3.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$HashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .hashLife))
  let h5 := h4.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$LeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .leanHashLife))
  let h6 := h5.setStatic "com/alexvanyo/composelife/preferences/AlgorithmType$FlatLeanHashLifeAlgorithm"
    "INSTANCE" (.ext (.algType .flatLeanHashLife))
  let h7 := h6.setStatic "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm" "$stable" (.i32 8)
  let h8 := h7.setStatic "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm" "$stable" (.i32 8)
  let h9 := h8.setStatic "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" "$stable" (.i32 8)
  h9.setStatic "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm" "$stable" (.i32 8)

/-- Allocates a `ConfigurableGameOfLifeAlgorithm` instance at addr 0 in `cfgBaseHeap`. -/
private def cfgMkAlgHeap (pId : Nat) : Jvm.JvmHeap CfgExt :=
  (cfgBaseHeap.allocFast
    (.instance clsCfg
      [("preferences", .ext (.preferences pId)),
       ("naiveGameOfLifeAlgorithm", .ext .naiveAlg),
       ("hashLifeAlgorithm", .ext .hashLifeAlg),
       ("leanHashLifeAlgorithm", .ext .leanHashLifeAlg),
       ("flatLeanHashLifeAlgorithm", .ext .flatLeanHashLifeAlg)])).2

/-- Layer-0 `invokespecial` dispatcher. -/
private def cfgBaseStepInvokeSpecial (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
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
      let h' := st.jvmHeap.writeField addr "completion" cont
      let h'' := h'.writeField addr "label" (.i32 0)
      let h''' := h''.writeField addr "result" (.ext .unitObj)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h''' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "arity" arity
      let h'' := h'.writeField addr "completion" cont
      let h''' := h''.writeField addr "label" (.i32 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h''' })
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Ref$ObjectRef" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "element" .null
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/selects/SelectImplementation" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/CoroutineContext;)V", ctx :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "context" ctx
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Object;)V", val :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "value" val
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/Throwable;)V", thr :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "throwable" thr
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.setFast addr (.instance "java/lang/IllegalStateException" [("message", .str msg)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokestatic` dispatcher. -/
private def cfgBaseStepInvokeStatic (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z", b :: a :: rest =>
      let eq := match a, b with
        | .ext ea, .ext eb =>
          match cfgBeqRefExt ea eb with
          | some r => r
          | none => false
        | _, _ => false
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if eq then 1 else 0) :: rest })
    | _, _, _ => .inr none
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
  | "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" =>
    match method, desc, st.stack with
    | "wrapContinuation",
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := cont :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
    match method, desc, st.stack with
    | "getAlgorithmChoiceState",
        "(Lcom/alexvanyo/composelife/preferences/ComposeLifePreferences;)Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        _ :: rest =>
      match st.heap.prefState with
      | .loading =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .resourceLoading :: rest })
      | .success ch =>
        let (addr, h') := st.jvmHeap.allocFast (.instance clsResSuccess [("value", .ext (.algType ch))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
      | .failure errId =>
        let (addr, h') := st.jvmHeap.allocFast (.instance clsResFailure [("throwable", .ext (.throwable errId))])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
    | _, _, _ => .inr none
  | "androidx/compose/runtime/SnapshotStateKt" =>
    match method, desc, st.stack with
    | "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.fn0Snapshot cfgAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "snapshot" cfgAddr 0) :: rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceStateKt" =>
    match method, desc, st.stack with
    | "successes", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;",
        .ext (.flow _ cfgAddr _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "successes" cfgAddr 0) :: rest })
    | "firstSuccess", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.flow "snapshot" cfgAddr _) :: rest =>
      if st.heap.suspendOnFirstSuccess then
        .inl (some { st with pc := st.pc + 1, stack := .ext .suspended :: rest })
      else
        match st.heap.prefState with
        | .success ch =>
          let fieldName := match ch with
            | .naive => "naiveGameOfLifeAlgorithm"
            | .hashLife => "hashLifeAlgorithm"
            | .leanHashLife => "leanHashLifeAlgorithm"
            | .flatLeanHashLife => "flatLeanHashLifeAlgorithm"
          match st.jvmHeap.readField? (.heapRef cfgAddr) fieldName with
          | some algVal =>
            let (addr, h') := st.jvmHeap.allocFast (.instance clsResSuccess [("value", algVal)])
            .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := h' })
          | none => .inr none
        | _ => .inr none
    | _, _, _ => .inr none
  | "kotlinx/coroutines/flow/FlowKt" =>
    match method, desc, st.stack with
    | "flow", "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
        .heapRef fnAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flowWrapped fnAddr) :: rest })
    | "channelFlow", "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;",
        .heapRef fnAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flowWrapped fnAddr) :: rest })
    | "buffer$default",
        "(Lkotlinx/coroutines/flow/Flow;ILkotlinx/coroutines/channels/BufferOverflow;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
        _ :: _ :: _ :: _ :: flowVal :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := flowVal :: rest })
    | "produceIn",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/CoroutineScope;)Lkotlinx/coroutines/channels/ReceiveChannel;",
        _ :: .ext (.flow tag csId step) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.channel tag csId step) :: rest })
    | "produceIn",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/CoroutineScope;)Lkotlinx/coroutines/channels/ReceiveChannel;",
        _ :: .ext (.flowWrapped fnAddr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.channel "wrapped" fnAddr 0) :: rest })
    | "produceIn",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlinx/coroutines/CoroutineScope;)Lkotlinx/coroutines/channels/ReceiveChannel;",
        _ :: .heapRef mapAddr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.channel "algMap" mapAddr 0) :: rest })
    | "emitAll",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.flow tag csId step) :: _ :: rest =>
      let hp' := { st.heap with emittedAllFlows := st.heap.emittedAllFlows ++ [(tag, csId, step)] }
      let rv := if st.heap.suspendOnEmit then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/channels/ReceiveChannel" =>
    match method, desc, st.stack with
    | "cancel$default",
        "(Lkotlinx/coroutines/channels/ReceiveChannel;Ljava/util/concurrent/CancellationException;ILjava/lang/Object;)V",
        _ :: _ :: _ :: .ext (.channel tag _ _) :: rest =>
      let hp' := { st.heap with cancelledChannels := st.heap.cancelledChannels ++ [tag] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/JobKt" =>
    match method, desc, st.stack with
    | "isActive", "(Lkotlin/coroutines/CoroutineContext;)Z", .ext (.coroutineCtx active) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if active then 1 else 0) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokevirtual` dispatcher. -/
private def cfgBaseStepInvokeVirtual (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Success" =>
    match method, desc, st.stack with
    | "getValue", "()Ljava/lang/Object;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" =>
    match method, desc, st.stack with
    | "getThrowable", "()Ljava/lang/Throwable;", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "throwable" with
      | some v => .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .i32 step :: .ext (.cellState csId) :: .ext .hashLifeAlg :: rest =>
      let rv := if st.heap.suspendOnStep then .ext .suspended
        else .ext (.cellState (st.heap.stepFn .hashLife csId step))
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 step :: .ext (.cellState csId) :: .ext .hashLifeAlg :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow "hashLife" csId step) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/selects/SelectImplementation" =>
    match method, desc, st.stack with
    | "doSelect", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", _ :: _ :: rest =>
      let rem := st.heap.activeStepsRemaining
      let hp' := { st.heap with activeStepsRemaining := rem - 1 }
      let rv := if st.heap.suspendOnSelect then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Layer-0 `invokeinterface` dispatcher. -/
private def cfgBaseStepInvokeInterface (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .i32 step :: .ext (.cellState csId) :: .ext algExt :: rest =>
      match cfgChoiceOfAlg algExt with
      | some ch =>
        let rv := if st.heap.suspendOnStep then .ext .suspended
          else .ext (.cellState (st.heap.stepFn ch csId step))
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
      | none => .inr none
    | "computeGenerationsWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        .i32 step :: .ext (.cellState csId) :: .ext algExt :: rest =>
      let tag := match algExt with
        | .naiveAlg => "naive"
        | .hashLifeAlg => "hashLife"
        | .leanHashLifeAlg => "leanHashLife"
        | .flatLeanHashLifeAlg => "flatLeanHashLife"
        | _ => "other"
      .inl (some { st with pc := st.pc + 1, stack := .ext (.flow tag csId step) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/flow/Flow" =>
    match method, desc, st.stack with
    | "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: _ :: .ext (.flow tag csId step) :: rest =>
      let hp' := { st.heap with collectedFlows := st.heap.collectedFlows ++ [(tag, csId, step)] }
      let rv := if st.heap.suspendOnCollect then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/flow/FlowCollector" =>
    match method, desc, st.stack with
    | "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.cellState csId) :: _ :: rest =>
      let hp' := { st.heap with emittedCellStates := st.heap.emittedCellStates ++ [csId] }
      let rv := if st.heap.suspendOnEmit then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
    | "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext algExt :: _ :: rest =>
      match cfgChoiceOfAlg algExt with
      | some ch =>
        let hp' := { st.heap with emittedAlgs := st.heap.emittedAlgs ++ [ch] }
        let rv := if st.heap.suspendOnEmit then .ext .suspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
      | none => .inr none
    | _, _, _ => .inr none
  | "kotlinx/coroutines/channels/ProducerScope" =>
    match method, desc, st.stack with
    | "send", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _ :: .ext (.cellState csId) :: _ :: rest =>
      let hp' := { st.heap with sentCellStates := st.heap.sentCellStates ++ [csId] }
      let rv := if st.heap.suspendOnSend then .ext .suspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/channels/ReceiveChannel" =>
    match method, desc, st.stack with
    | "getOnReceive", "()Lkotlinx/coroutines/selects/SelectClause1;",
        .ext (.channel tag _ _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.selectClause tag) :: rest })
    | _, _, _ => .inr none
  | "kotlinx/coroutines/selects/SelectBuilder" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/selects/SelectClause1;Lkotlin/jvm/functions/Function2;)V",
        _ :: .ext (.selectClause tag) :: _ :: rest =>
      let hp' := { st.heap with registeredSelectClauses := st.heap.registeredSelectClauses ++ [tag] }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _ :: rest =>
      let act := st.heap.activeStepsRemaining > 0
      .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineCtx act) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def cfgBaseStepInvokeDynamic (st : CfgState) (bsmKind _bsmArg desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match bsmKind, desc, st.stack with
  | "LambdaMetafactory",
      "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lkotlin/jvm/functions/Function0;",
      .heapRef cfgAddr :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.fn0Snapshot cfgAddr) :: rest })
  | _, _, _ => .inr none

private def cfgBaseHooks : Jvm.JvmHooks CfgExt CfgHeap where
  isSubtypeOf := cfgIsSubtypeOf
  checkInstanceOf := cfgCheckInstanceOf
  checkCast := cfgCheckCast
  beqRefExt := cfgBeqRefExt
  extDisjointFromHeap := fun
    | .suspended => true
    | .unitObj => true
    | .resourceLoading => true
    | _ => false
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := cfgBaseStepInvokeSpecial
  stepInvokeStatic := cfgBaseStepInvokeStatic
  stepInvokeVirtual := cfgBaseStepInvokeVirtual
  stepInvokeInterface := cfgBaseStepInvokeInterface
  stepInvokeDynamic := cfgBaseStepInvokeDynamic

/-- Layer-1 `invokespecial` delegating inner-class `<init>` and private helper calls on
`ConfigurableGameOfLifeAlgorithm` to their real lifted bytecode. -/
private def cfgLayer1StepInvokeSpecial (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "getCurrentAlgorithm", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
          (cfgInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "computeGenerationsWithStepWithFallback",
        "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        step :: cs :: alg :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 40
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_prog
          (cfgInitState [(0, self), (1, alg), (2, cs), (3, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_1_init_prog
          (cfgInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;ILkotlin/coroutines/Continuation;)V",
        cont :: step :: outer :: cs :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_init_prog
          (cfgInitState [(0, self), (1, cs), (2, outer), (3, step), (4, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/jvm/internal/Ref$ObjectRef;Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lkotlin/jvm/internal/Ref$ObjectRef;ILkotlinx/coroutines/channels/ProducerScope;Lkotlin/coroutines/Continuation;)V",
        cont :: scope :: step :: csRef :: outer :: chRef :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_init_prog
          (cfgInitState [(0, self), (1, chRef), (2, outer), (3, csRef), (4, step), (5, scope), (6, cont)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/jvm/internal/Ref$ObjectRef;Lkotlinx/coroutines/channels/ProducerScope;Lkotlin/coroutines/Continuation;)V",
        cont :: scope :: csRef :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_init_prog
          (cfgInitState [(0, self), (1, csRef), (2, scope), (3, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlinx/coroutines/flow/Flow;)V", flow :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 15
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_init_prog
          (cfgInitState [(0, self), (1, flow)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_1_init_prog
          (cfgInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlinx/coroutines/flow/FlowCollector;)V", coll :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 15
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_init_prog
          (cfgInitState [(0, self), (1, coll)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_1_init_prog
          (cfgInitState [(0, self), (1, outer), (2, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;ILcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: step :: alg :: cs :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 30
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_init_prog
          (cfgInitState [(0, self), (1, cs), (2, alg), (3, step), (4, outer), (5, cont)]
            st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1$1" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lkotlin/jvm/internal/Ref$ObjectRef;Lkotlinx/coroutines/flow/FlowCollector;)V",
        coll :: lastRef :: self :: rest =>
      match Jvm.runJvmRes cfgBaseHooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_1_init_prog
          (cfgInitState [(0, self), (1, lastRef), (2, coll)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => cfgBaseStepInvokeSpecial st cls method desc

private def cfgLayer1Hooks : Jvm.JvmHooks CfgExt CfgHeap :=
  { cfgBaseHooks with stepInvokeSpecial := cfgLayer1StepInvokeSpecial }

/-- Layer-2 `invokestatic` delegating synthetic `access$*` methods on
`ConfigurableGameOfLifeAlgorithm` to their real lifted bytecode. -/
private def cfgLayer2StepInvokeStatic (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "access$getHashLifeAlgorithm$p",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/algorithm/HashLifeAlgorithm;",
        self :: rest =>
      match Jvm.runJvmRes cfgLayer1Hooks 10
          ConfigurableGameOfLifeAlgorithm_access_getHashLifeAlgorithm_p_prog
          (cfgInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getCurrentAlgorithm",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;)Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        self :: rest =>
      match Jvm.runJvmRes cfgLayer1Hooks 15
          ConfigurableGameOfLifeAlgorithm_access_getCurrentAlgorithm_prog
          (cfgInitState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$computeGenerationsWithStepWithFallback",
        "(Lcom/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm;Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lcom/alexvanyo/composelife/model/CellState;I)Lkotlinx/coroutines/flow/Flow;",
        step :: cs :: alg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer1Hooks 20
          ConfigurableGameOfLifeAlgorithm_access_computeGenerationsWithStepWithFallback_prog
          (cfgInitState [(0, self), (1, alg), (2, cs), (3, step)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => cfgBaseStepInvokeStatic st cls method desc

private def cfgLayer2Hooks : Jvm.JvmHooks CfgExt CfgHeap :=
  { cfgLayer1Hooks with stepInvokeStatic := cfgLayer2StepInvokeStatic }

/-- Layer-3 `invokevirtual` delegating inner-class `create`, `invokeSuspend`, `collect`, `emit`,
and `computeGenerationWithStep` to their real lifted bytecode. -/
private def cfgLayer3StepInvokeVirtual (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm" =>
    match method, desc, st.stack with
    | "computeGenerationWithStep",
        "(Lcom/alexvanyo/composelife/model/CellState;ILkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: step :: cs :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 160 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
          (cfgInitState [(0, self), (1, cs), (2, step), (3, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_create_prog
          (cfgInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 160 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
          (cfgInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_create_prog
          (cfgInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 80 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_invokeSuspend_prog
          (cfgInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_create_prog
          (cfgInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 60 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_invokeSuspend_prog
          (cfgInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1" =>
    match method, desc, st.stack with
    | "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: coll :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 120
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_collect_prog
          (cfgInitState [(0, self), (1, coll), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$invokeSuspend$$inlined$map$1$2" =>
    match method, desc, st.stack with
    | "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: val :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 120
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_emit_prog
          (cfgInitState [(0, self), (1, val), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: arg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 30
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_create_prog
          (cfgInitState [(0, self), (1, arg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 120
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invokeSuspend_prog
          (cfgInitState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1$1" =>
    match method, desc, st.stack with
    | "emit", "(Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: cs :: self :: rest =>
      match Jvm.runJvmRes cfgLayer2Hooks 50
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_1_emit_prog
          (cfgInitState [(0, self), (1, cs), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => cfgBaseStepInvokeVirtual st cls method desc

private def cfgLayer3Hooks : Jvm.JvmHooks CfgExt CfgHeap :=
  { cfgLayer2Hooks with stepInvokeVirtual := cfgLayer3StepInvokeVirtual }

/-- Layer-4 `invokevirtual` delegating bridge `invoke(Object, Object)` methods to typed `invoke`. -/
private def cfgDispatchStepInvokeVirtual (st : CfgState) (cls method desc : String) :
    Sum (Option CfgState) (Option CfgVal) :=
  match cls with
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/channels/ProducerScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmRes cfgLayer3Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_prog
          (cfgInitState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => cfgLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lcom/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: alg :: self :: rest =>
      match Jvm.runJvmRes cfgLayer3Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_invoke_prog
          (cfgInitState [(0, self), (1, alg), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => cfgLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStep$1$1$2" =>
    match method, desc, st.stack with
    | "invoke", "(Lcom/alexvanyo/composelife/model/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: cs :: self :: rest =>
      match Jvm.runJvmRes cfgLayer3Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_invoke_prog
          (cfgInitState [(0, self), (1, cs), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => cfgLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$computeGenerationsWithStepWithFallback$1" =>
    match method, desc, st.stack with
    | "invoke", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: coll :: self :: rest =>
      match Jvm.runJvmRes cfgLayer3Hooks 20
          ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invoke_prog
          (cfgInitState [(0, self), (1, coll), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => cfgLayer3StepInvokeVirtual st cls method desc
  | _ => cfgLayer3StepInvokeVirtual st cls method desc

private def cfgDispatchHooks : Jvm.JvmHooks CfgExt CfgHeap :=
  { cfgLayer3Hooks with stepInvokeVirtual := cfgDispatchStepInvokeVirtual }

/-- Throw hook simulating `FlatHashLifeArenaException` during `computeGenerationWithStep` or
`Flow.collect` when `hp.throwFlatArenaEx = true`. -/
private def cfgFlatArenaThrowHook : Jvm.JvmThrowHook CfgExt CfgHeap := fun st instr =>
  if !st.heap.throwFlatArenaEx then none
  else
    match instr with
    | .invokeinterface "com/alexvanyo/composelife/algorithm/GameOfLifeAlgorithm"
        "computeGenerationWithStep" _ =>
      let (exAddr, jh') := st.jvmHeap.allocFast (.instance clsFlatEx [])
      some (.heapRef exAddr, jh', st.heap)
    | .invokeinterface "kotlinx/coroutines/flow/Flow" "collect" _ =>
      let (exAddr, jh') := st.jvmHeap.allocFast (.instance clsFlatEx [])
      some (.heapRef exAddr, jh', st.heap)
    | _ => none

local instance : Jvm.HasDefaultIsZero cfgBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cfgLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cfgLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cfgLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero cfgDispatchHooks := ⟨rfl⟩

/-! ### 1. `ConfigurableGameOfLifeAlgorithm` Core Methods & Dispatch Theorems (10 methods) -/

theorem configurableAlgorithm_init_equiv (pId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfg [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 35 ConfigurableGameOfLifeAlgorithm_init_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.preferences pId)), (2, .ext .naiveAlg),
           (3, .ext .hashLifeAlg), (4, .ext .leanHashLifeAlg),
           (5, .ext .flatLeanHashLifeAlg)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "preferences" = some (.ext (.preferences pId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "naiveGameOfLifeAlgorithm" = some (.ext .naiveAlg) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "hashLifeAlgorithm" = some (.ext .hashLifeAlg) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "leanHashLifeAlgorithm" = some (.ext .leanHashLifeAlg) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "flatLeanHashLifeAlgorithm" = some (.ext .flatLeanHashLifeAlg) := by
  dsimp only [cfgBaseHeap]; jvm_prove

/-- **Exact Dispatch Theorem**: `ConfigurableGameOfLifeAlgorithm.getCurrentAlgorithm` maps every
`AlgorithmChoice` in `ResourceState.Success` to the exact matching concrete `GameOfLifeAlgorithm`
field (`naiveGameOfLifeAlgorithm`, `hashLifeAlgorithm`, `leanHashLifeAlgorithm`, or
`flatLeanHashLifeAlgorithm`). -/
theorem configurableAlgorithm_getCurrentAlgorithm_dispatch
    (pId : Nat) (choice : AlgorithmChoice) :
    let expected : CfgVal := match choice with
      | .naive => .ext .naiveAlg
      | .hashLife => .ext .hashLifeAlg
      | .leanHashLife => .ext .leanHashLifeAlg
      | .flatLeanHashLife => .ext .flatLeanHashLifeAlg
    ∃ resVal endSt,
      Jvm.runJvmRes cfgBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .success choice }
          (cfgMkAlgHeap pId)) = some (resVal, endSt) ∧
      endSt.jvmHeap.readField? resVal "value" = some expected := by
  cases choice <;> (dsimp only [cfgMkAlgHeap, cfgBaseHeap]; refine ⟨.heapRef 2, ?_⟩; jvm_prove)

theorem configurableAlgorithm_getCurrentAlgorithm_loading (pId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 40 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .loading }
          (cfgMkAlgHeap pId)) = some (.ext .resourceLoading, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_getCurrentAlgorithm_failure (pId errId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 80 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .failure errId }
          (cfgMkAlgHeap pId)) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "throwable" = some (.ext (.throwable errId)) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

/-- **Exact Single-Step Dispatch Theorem**: `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep`
dispatches to the concrete algorithm selected by `choice : AlgorithmChoice` and returns its exact
result `stepFn choice csId step`. -/
theorem configurableAlgorithm_computeGenerationWithStep_dispatch_equiv
    (pId csId contId : Nat) (step : UInt32)
    (choice : AlgorithmChoice) (stepFn : AlgorithmChoice → Nat → UInt32 → Nat) :
    let hp : CfgHeap := { prefState := .success choice, stepFn := stepFn }
    ∃ endSt,
      Jvm.runJvmResWithHandlers cfgLayer2Hooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        cfgFlatArenaThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (cfgMkAlgHeap pId)) =
        some (.returned (.ext (.cellState (stepFn choice csId step))), endSt) := by
  cases choice <;> (dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove)

/-- **FlatLean Fallback Theorem**: When `choice = .flatLeanHashLife` and
`flatLeanHashLifeAlgorithm.computeGenerationWithStep` throws `FlatHashLifeArenaException`, the
compiled exception handler catches it, confirms `algorithm === flatLeanHashLifeAlgorithm`, and
falls back to `hashLifeAlgorithm.computeGenerationWithStep(cellState, step)`. -/
theorem configurableAlgorithm_computeGenerationWithStep_flatLean_fallback_equiv
    (pId csId contId : Nat) (step : UInt32)
    (stepFn : AlgorithmChoice → Nat → UInt32 → Nat) :
    let hp : CfgHeap :=
      { prefState := .success .flatLeanHashLife, stepFn := stepFn, throwFlatArenaEx := true }
    ∃ endSt,
      Jvm.runJvmResWithHandlers cfgLayer2Hooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        cfgFlatArenaThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (cfgMkAlgHeap pId)) =
        some (.returned (.ext (.cellState (stepFn .hashLife csId step))), endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

/-- **Non-FlatLean Rethrow Theorem**: When `choice ≠ .flatLeanHashLife` throws
`FlatHashLifeArenaException`, `ConfigurableGameOfLifeAlgorithm.computeGenerationWithStep` does NOT
swallow it and rethrows the exact `FlatHashLifeArenaException`. -/
theorem configurableAlgorithm_computeGenerationWithStep_nonFlat_rethrows_equiv
    (pId csId contId : Nat) (step : UInt32)
    (choice : AlgorithmChoice) (hne : choice ≠ .flatLeanHashLife) :
    let hp : CfgHeap := { prefState := .success choice, throwFlatArenaEx := true }
    ∃ exAddr endSt,
      Jvm.runJvmResWithHandlers cfgLayer2Hooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
        cfgFlatArenaThrowHook 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .i32 step),
           (3, .ext (.continuation contId))] hp (cfgMkAlgHeap pId)) =
        some (.thrown (.heapRef exAddr), endSt) ∧
      endSt.jvmHeap.get? exAddr = some (.instance clsFlatEx []) := by
  cases choice
  · dsimp only [cfgMkAlgHeap, cfgBaseHeap]; refine ⟨3, ?_⟩; jvm_prove
  · dsimp only [cfgMkAlgHeap, cfgBaseHeap]; refine ⟨3, ?_⟩; jvm_prove
  · dsimp only [cfgMkAlgHeap, cfgBaseHeap]; refine ⟨3, ?_⟩; jvm_prove
  · exact absurd rfl hne

/-- **Cross-Module Contract Discharge**: The compiled JVM bytecode of
`ConfigurableGameOfLifeAlgorithm` (`getCurrentAlgorithm` and `computeGenerationWithStep` with its
real exception handler table) satisfies `ComposeLife.Algorithm.Contract.ConfigurableGameOfLifeAlgorithmContract`. -/
theorem configurableAlgorithm_satisfies_contract
    (pId contId : Nat)
    (stepFn : AlgorithmChoice → Nat → UInt32 → Nat) :
    ConfigurableGameOfLifeAlgorithmContract
      (Ext := CfgExt) (Heap := CfgHeap)
      (selectAlg := fun ch _ _ =>
        match Jvm.runJvmRes cfgBaseHooks 120 ConfigurableGameOfLifeAlgorithm_getCurrentAlgorithm_prog
            (cfgInitState [(0, .heapRef 0)] { prefState := .success ch }
              (cfgMkAlgHeap pId)) with
        | some (resVal, endSt) => endSt.jvmHeap.readField? resVal "value"
        | none => none)
      (invokeStep := fun ch flatThrow cs n jh hp =>
        match cs with
        | .ext (.cellState csId) =>
          match Jvm.runJvmResWithHandlers cfgLayer2Hooks
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_handlers
              cfgFlatArenaThrowHook 220
              ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_prog
              (cfgInitState [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .i32 (UInt32.ofNat n)),
                (3, .ext (.continuation contId))]
                { prefState := .success ch, stepFn := stepFn, throwFlatArenaEx := flatThrow }
                (cfgMkAlgHeap pId)) with
          | some (.returned rv, _) => some (rv, jh, hp)
          | _ => none
        | _ => none)
      (.ext .naiveAlg) (.ext .hashLifeAlg) (.ext .leanHashLifeAlg) (.ext .flatLeanHashLifeAlg)
      (stepWith := fun ch cs n jh hp =>
        match cs with
        | .ext (.cellState csId) =>
          some (.ext (.cellState (stepFn ch csId (UInt32.ofNat n))), jh, hp)
        | _ => none) := by
  refine
    { select_naive := fun _ _ => ?_
      select_hashLife := fun _ _ => ?_
      select_leanHashLife := fun _ _ => ?_
      select_flatLeanHashLife := fun _ _ => ?_
      step_normal := fun choice cs n jh hp => ?_
      step_flat_fallback := fun cs n jh hp => ?_ }
  · obtain ⟨rv, endSt, hrun, hval⟩ :=
      configurableAlgorithm_getCurrentAlgorithm_dispatch pId .naive
    rw [hrun]; exact hval
  · obtain ⟨rv, endSt, hrun, hval⟩ :=
      configurableAlgorithm_getCurrentAlgorithm_dispatch pId .hashLife
    rw [hrun]; exact hval
  · obtain ⟨rv, endSt, hrun, hval⟩ :=
      configurableAlgorithm_getCurrentAlgorithm_dispatch pId .leanHashLife
    rw [hrun]; exact hval
  · obtain ⟨rv, endSt, hrun, hval⟩ :=
      configurableAlgorithm_getCurrentAlgorithm_dispatch pId .flatLeanHashLife
    rw [hrun]; exact hval
  · cases cs with
    | ext ev =>
      cases ev with
      | cellState csId =>
        obtain ⟨endSt, hrun⟩ :=
          configurableAlgorithm_computeGenerationWithStep_dispatch_equiv
            pId csId contId (UInt32.ofNat n) choice stepFn
        simp only [hrun]
      | _ => rfl
    | _ => rfl
  · cases cs with
    | ext ev =>
      cases ev with
      | cellState csId =>
        obtain ⟨endSt, hrun⟩ :=
          configurableAlgorithm_computeGenerationWithStep_flatLean_fallback_equiv
            pId csId contId (UInt32.ofNat n) stepFn
        simp only [hrun]
      | _ => rfl
    | _ => rfl

theorem configurableAlgorithm_computeGenerationsWithStepWithFallback_flat_equiv
    (pId csId : Nat) (step : UInt32) (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 40
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext .flatLeanHashLifeAlg),
           (2, .ext (.cellState csId)), (3, .i32 step)]
          hp (cfgMkAlgHeap pId)) =
        some (.ext (.flowWrapped 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$originalCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$step" = some (.i32 step) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_computeGenerationsWithStepWithFallback_direct_equiv
    (pId csId : Nat) (step : UInt32) (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 40
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext .hashLifeAlg),
           (2, .ext (.cellState csId)), (3, .i32 step)]
          hp (cfgMkAlgHeap pId)) =
        some (.ext (.flow "hashLife" csId step), endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_computeGenerationsWithStep_equiv
    (pId csId : Nat) (step : UInt32) (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 40 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .i32 step)]
          hp (cfgMkAlgHeap pId)) =
        some (.ext (.flowWrapped 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$originalCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$step" = some (.i32 step) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_computeGenerationWithStep_lambda_0_equiv (pId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_lambda_0_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .loading }
          (cfgMkAlgHeap pId)) = some (.ext .resourceLoading, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_access_getHashLifeAlgorithm_p_equiv (pId : Nat) (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 10 ConfigurableGameOfLifeAlgorithm_access_getHashLifeAlgorithm_p_prog
        (cfgInitState [(0, .heapRef 0)] hp (cfgMkAlgHeap pId)) =
        some (.ext .hashLifeAlg, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_access_computeGenerationsWithStepWithFallback_equiv
    (pId csId : Nat) (step : UInt32) (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 20
        ConfigurableGameOfLifeAlgorithm_access_computeGenerationsWithStepWithFallback_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext .naiveAlg),
           (2, .ext (.cellState csId)), (3, .i32 step)]
          hp (cfgMkAlgHeap pId)) =
        some (.ext (.flow "naive" csId step), endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_access_getCurrentAlgorithm_equiv (pId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 20 ConfigurableGameOfLifeAlgorithm_access_getCurrentAlgorithm_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .loading }
          (cfgMkAlgHeap pId)) = some (.ext .resourceLoading, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_clinit_equiv (hp : CfgHeap) :
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 20 ConfigurableGameOfLifeAlgorithm_clinit_prog
        (cfgInitState [] hp cfgBaseHeap) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCfg "$stable" = some (.i32 8) := by
  dsimp only [cfgBaseHeap]; jvm_prove

/-! ### 2. `computeGenerationWithStep$1` Continuation (2 methods) -/

theorem configurableAlgorithm_step1_init_equiv (contId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgStep1 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_1_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_step1_invokeSuspend_equiv
    (pId csId : Nat) (step : UInt32)
    (choice : AlgorithmChoice) (stepFn : AlgorithmChoice → Nat → UInt32 → Nat) :
    let jh0 := cfgMkAlgHeap pId
    let (contAddr, jh1) := jh0.allocFast
      (.instance clsCfgStep1
        [("this$0", .heapRef 0), ("label", .i32 2),
         ("L$0", .ext (.cellState csId)), ("I$0", .i32 step),
         ("L$1", .ext .hashLifeAlg)])
    let hp : CfgHeap := { prefState := .success choice, stepFn := stepFn }
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 30
        ConfigurableGameOfLifeAlgorithm_computeGenerationWithStep_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef contAddr), (1, .ext (.cellState (stepFn .hashLife csId step)))] hp jh1) =
        some (.ext (.cellState (stepFn .hashLife csId step)), endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

/-! ### 3. `computeGenerationsWithStep$1` & Select Clauses `$1$1$1`, `$1$1$2` (16 methods) -/

theorem configurableAlgorithm_steps1_init_equiv (csId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgSteps1 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_init_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .heapRef 9),
           (3, .i32 step), (4, .ext (.continuation contId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$originalCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step" = some (.i32 step) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps1_create_equiv (csId scopeId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast
      (.instance clsCfgSteps1
        [("$originalCellState", .ext (.cellState csId)), ("this$0", .heapRef 9),
         ("$step", .i32 step)])).2
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_create_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.producerScope scopeId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.producerScope scopeId)) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps1_invokeSuspend_loop_equiv
    (pId csId scopeId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgSteps1
        [("L$0", .ext (.producerScope scopeId)), ("label", .i32 0),
         ("$originalCellState", .ext (.cellState csId)), ("this$0", .heapRef 0),
         ("$step", .i32 step)])
    let hp : CfgHeap := { activeStepsRemaining := 1 }
    ∃ endSt,
      Jvm.runJvmRes cfgLayer2Hooks 220
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] hp jh1) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.registeredSelectClauses = ["algMap"] := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps1_invoke_equiv
    (pId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgSteps1
        [("$originalCellState", .ext (.cellState csId)), ("this$0", .heapRef 0),
         ("$step", .i32 step)])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.producerScope scopeId)),
          (2, .ext (.continuation contId))] { activeStepsRemaining := 0 } jh1) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps1_invoke_bridge_equiv
    (pId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgSteps1
        [("$originalCellState", .ext (.cellState csId)), ("this$0", .heapRef 0),
         ("$step", .i32 step)])
    ∃ endSt,
      Jvm.runJvmRes cfgDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invoke_1_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.producerScope scopeId)),
          (2, .ext (.continuation contId))] { activeStepsRemaining := 0 } jh1) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps1_invokeSuspend_lambda_0_equiv (pId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes cfgLayer2Hooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend_lambda_0_prog
        (cfgInitState [(0, .heapRef 0)] { prefState := .loading }
          (cfgMkAlgHeap pId)) = some (.ext .resourceLoading, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

/-- `computeGenerationsWithStep$1$1$1`: on receiving a new algorithm, cancels the prior
`cellStateChannel` (when non-null), starts the new algorithm's `computeGenerationsWithStepWithFallback`
from the latest `cellState`, and stores the replacement `ReceiveChannel`. -/
theorem configurableAlgorithm_steps111_init_equiv (scopeId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgSteps111 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_init_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .heapRef 7), (2, .heapRef 8), (3, .heapRef 9),
           (4, .i32 step), (5, .ext (.producerScope scopeId)), (6, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step" = some (.i32 step) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps111_create_equiv (scopeId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast
      (.instance clsCfgSteps111
        [("$cellStateChannel", .heapRef 7), ("this$0", .heapRef 8),
         ("$cellState", .heapRef 9), ("$step", .i32 step),
         ("$$this$channelFlow", .ext (.producerScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 30 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_create_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext .naiveAlg), (2, .ext (.continuation contId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext .naiveAlg) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps111_invokeSuspend_switch_equiv
    (pId csId scopeId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (chRef, jh1) := jh0.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.channel "oldAlg" csId step))])
    let (csRef, jh2) := jh1.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState csId))])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsCfgSteps111
        [("L$0", .ext .hashLifeAlg), ("label", .i32 0),
         ("$cellStateChannel", .heapRef chRef), ("this$0", .heapRef 0),
         ("$cellState", .heapRef csRef), ("$step", .i32 step),
         ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer2Hooks 80
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] {} jh3) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.cancelledChannels = ["oldAlg"] ∧
      endSt.jvmHeap.readField? (.heapRef chRef) "element" =
        some (.ext (.channel "hashLife" csId step)) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps111_invoke_equiv
    (pId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (chRef, jh1) := jh0.allocFast (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .null)])
    let (csRef, jh2) := jh1.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState csId))])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsCfgSteps111
        [("$cellStateChannel", .heapRef chRef), ("this$0", .heapRef 0),
         ("$cellState", .heapRef csRef), ("$step", .i32 step),
         ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 25
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_invoke_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .naiveAlg), (2, .ext (.continuation contId))] {} jh3) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef chRef) "element" =
        some (.ext (.channel "naive" csId step)) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps111_invoke_bridge_equiv
    (pId csId scopeId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (chRef, jh1) := jh0.allocFast (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .null)])
    let (csRef, jh2) := jh1.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState csId))])
    let (lamAddr, jh3) := jh2.allocFast
      (.instance clsCfgSteps111
        [("$cellStateChannel", .heapRef chRef), ("this$0", .heapRef 0),
         ("$cellState", .heapRef csRef), ("$step", .i32 step),
         ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgDispatchHooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_1_invoke_1_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .naiveAlg), (2, .ext (.continuation contId))] {} jh3) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps112_init_equiv (scopeId contId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgSteps112 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.producerScope scopeId)),
          (3, .ext (.continuation contId))] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$cellState" = some (.heapRef 9) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps112_create_equiv (csId scopeId contId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast
      (.instance clsCfgSteps112 [("$cellState", .heapRef 9), ("$$this$channelFlow", .ext (.producerScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_create_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .ext (.continuation contId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.cellState csId)) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps112_invokeSuspend_equiv (oldCs newCs scopeId : Nat) :
    let (csRef, jh1) := cfgBaseHeap.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState oldCs))])
    let (lamAddr, jh2) := jh1.allocFast
      (.instance clsCfgSteps112
        [("L$0", .ext (.cellState newCs)), ("label", .i32 0),
         ("$cellState", .heapRef csRef), ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 60
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_invokeSuspend_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] {} jh2) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef csRef) "element" = some (.ext (.cellState newCs)) ∧
      endSt.heap.sentCellStates = [newCs] := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps112_invoke_equiv (oldCs newCs scopeId contId : Nat) :
    let (csRef, jh1) := cfgBaseHeap.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState oldCs))])
    let (lamAddr, jh2) := jh1.allocFast
      (.instance clsCfgSteps112 [("$cellState", .heapRef csRef), ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 25 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_invoke_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.cellState newCs)), (2, .ext (.continuation contId))] {} jh2) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.sentCellStates = [newCs] := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_steps112_invoke_bridge_equiv (oldCs newCs scopeId contId : Nat) :
    let (csRef, jh1) := cfgBaseHeap.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState oldCs))])
    let (lamAddr, jh2) := jh1.allocFast
      (.instance clsCfgSteps112 [("$cellState", .heapRef csRef), ("$$this$channelFlow", .ext (.producerScope scopeId))])
    ∃ endSt,
      Jvm.runJvmRes cfgDispatchHooks 20 ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_1_2_invoke_1_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.cellState newCs)), (2, .ext (.continuation contId))] {} jh2) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgBaseHeap]; jvm_prove

/-! ### 4. Inlined `map` Flow & Collector (`$inlined$map$1*`, 8 methods) -/

theorem configurableAlgorithm_map1_init_equiv (csId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgMap1 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 15
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.flow "src" csId step))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_unsafeTransform$inlined" =
        some (.ext (.flow "src" csId step)) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map1_collect_equiv (csId collId contId : Nat) (step : UInt32) :
    let jh0 := (cfgBaseHeap.allocFast
      (.instance clsCfgMap1 [("$this_unsafeTransform$inlined", .ext (.flow "src" csId step))])).2
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 120
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_collect_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.flowCollector collId)), (2, .ext (.continuation contId))]
          {} jh0) = some (.ext .unitObj, endSt) ∧
      endSt.heap.collectedFlows = [("src", csId, step)] := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map11_init_equiv (contId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgMap11 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_1_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map11_invokeSuspend_equiv (csId collId : Nat) (step : UInt32) :
    let (mapAddr, jh1) := cfgBaseHeap.allocFast
      (.instance clsCfgMap1 [("$this_unsafeTransform$inlined", .ext (.flow "src" csId step))])
    let (contAddr, jh2) := jh1.allocFast
      (.instance clsCfgMap11
        [("this$0", .heapRef mapAddr), ("label", .i32 1),
         ("L$0", .ext (.flowCollector collId)), ("L$1", .heapRef 1),
         ("L$2", .ext (.flowCollector collId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 30
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef contAddr), (1, .ext .unitObj)] {} jh2) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map12_init_equiv (collId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgMap12 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 15
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.flowCollector collId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_unsafeFlow" = some (.ext (.flowCollector collId)) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map12_emit_equiv (collId contId : Nat) :
    let (succAddr, jh1) := cfgBaseHeap.allocFast
      (.instance clsResSuccess [("value", .ext .naiveAlg)])
    let (map2Addr, jh2) := jh1.allocFast
      (.instance clsCfgMap12 [("$this_unsafeFlow", .ext (.flowCollector collId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 120
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_emit_prog
        (cfgInitState [(0, .heapRef map2Addr), (1, .heapRef succAddr), (2, .ext (.continuation contId))]
          {} jh2) = some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedAlgs = [.naive] := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map121_init_equiv (contId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgMap121 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_1_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "this$0" = some (.heapRef 9) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_map121_invokeSuspend_equiv (collId : Nat) :
    let (map2Addr, jh1) := cfgBaseHeap.allocFast
      (.instance clsCfgMap12 [("$this_unsafeFlow", .ext (.flowCollector collId))])
    let (contAddr, jh2) := jh1.allocFast
      (.instance clsCfgMap121
        [("this$0", .heapRef map2Addr), ("label", .i32 1),
         ("L$0", .null), ("L$1", .heapRef 1), ("L$2", .null),
         ("L$3", .ext (.flowCollector collId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 30
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStep_1_invokeSuspend__inlined_map_1_2_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef contAddr), (1, .ext .unitObj)] {} jh2) =
        some (.ext .unitObj, endSt) := by
  dsimp only [cfgBaseHeap]; jvm_prove

/-! ### 5. `computeGenerationsWithStepWithFallback$1` & `$1$1` (8 methods) -/

theorem configurableAlgorithm_fallback1_init_equiv (csId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgFallback1 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 30
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_init_prog
        (cfgInitState
          [(0, .heapRef 0), (1, .ext (.cellState csId)), (2, .ext .flatLeanHashLifeAlg),
           (3, .i32 step), (4, .heapRef 9), (5, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$originalCellState" = some (.ext (.cellState csId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$step" = some (.i32 step) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback1_create_equiv (csId collId contId : Nat) (step : UInt32) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast
      (.instance clsCfgFallback1
        [("$originalCellState", .ext (.cellState csId)),
         ("$this_computeGenerationsWithStepWithFallback", .ext .flatLeanHashLifeAlg),
         ("$step", .i32 step), ("this$0", .heapRef 9)])).2
    ∃ endSt,
      Jvm.runJvmRes cfgLayer1Hooks 30
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_create_prog
        (cfgInitState [(0, .heapRef 0), (1, .ext (.flowCollector collId)), (2, .ext (.continuation contId))]
          hp jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.flowCollector collId)) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback1_invokeSuspend_normal_equiv
    (pId csId collId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgFallback1
        [("L$0", .ext (.flowCollector collId)), ("label", .i32 0),
         ("$originalCellState", .ext (.cellState csId)),
         ("$this_computeGenerationsWithStepWithFallback", .ext .flatLeanHashLifeAlg),
         ("$step", .i32 step), ("this$0", .heapRef 0)])
    ∃ endSt,
      Jvm.runJvmResWithHandlers cfgLayer2Hooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invokeSuspend_handlers
        cfgFlatArenaThrowHook 120
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] {} jh1) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.collectedFlows = [("flatLeanHashLife", csId, step)] ∧
      endSt.heap.emittedAllFlows = [] := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

/-- **Stream Fallback Theorem**: When `flatLeanHashLifeAlgorithm`'s stream throws
`FlatHashLifeArenaException` during `collect`, `computeGenerationsWithStepWithFallback$1` catches
it and invokes `emitAll(hashLifeAlgorithm.computeGenerationsWithStep(lastState, step))`. -/
theorem configurableAlgorithm_fallback1_invokeSuspend_catch_equiv
    (pId csId collId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgFallback1
        [("L$0", .ext (.flowCollector collId)), ("label", .i32 0),
         ("$originalCellState", .ext (.cellState csId)),
         ("$this_computeGenerationsWithStepWithFallback", .ext .flatLeanHashLifeAlg),
         ("$step", .i32 step), ("this$0", .heapRef 0)])
    ∃ endSt,
      Jvm.runJvmResWithHandlers cfgLayer2Hooks
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invokeSuspend_handlers
        cfgFlatArenaThrowHook 150
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invokeSuspend_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext .unitObj)] { throwFlatArenaEx := true } jh1) =
        some (.returned (.ext .unitObj), endSt) ∧
      endSt.heap.emittedAllFlows = [("hashLife", csId, step)] := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback1_invoke_equiv
    (pId csId collId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgFallback1
        [("$originalCellState", .ext (.cellState csId)),
         ("$this_computeGenerationsWithStepWithFallback", .ext .flatLeanHashLifeAlg),
         ("$step", .i32 step), ("this$0", .heapRef 0)])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 25
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invoke_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.flowCollector collId)),
          (2, .ext (.continuation contId))] {} jh1) = some (.ext .unitObj, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback1_invoke_bridge_equiv
    (pId csId collId contId : Nat) (step : UInt32) :
    let jh0 := cfgMkAlgHeap pId
    let (lamAddr, jh1) := jh0.allocFast
      (.instance clsCfgFallback1
        [("$originalCellState", .ext (.cellState csId)),
         ("$this_computeGenerationsWithStepWithFallback", .ext .flatLeanHashLifeAlg),
         ("$step", .i32 step), ("this$0", .heapRef 0)])
    ∃ endSt,
      Jvm.runJvmRes cfgDispatchHooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_invoke_1_prog
        (cfgInitState [(0, .heapRef lamAddr), (1, .ext (.flowCollector collId)),
          (2, .ext (.continuation contId))] {} jh1) = some (.ext .unitObj, endSt) := by
  dsimp only [cfgMkAlgHeap, cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback11_init_equiv (collId : Nat) (hp : CfgHeap) :
    let jh0 := (cfgBaseHeap.allocFast (.instance clsCfgFallback11 [])).2
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_1_init_prog
        (cfgInitState [(0, .heapRef 0), (1, .heapRef 9), (2, .ext (.flowCollector collId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$lastState" = some (.heapRef 9) := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback11_emit_equiv (oldCs newCs collId contId : Nat) :
    let (lastRef, jh1) := cfgBaseHeap.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState oldCs))])
    let (emAddr, jh2) := jh1.allocFast
      (.instance clsCfgFallback11
        [("$lastState", .heapRef lastRef), ("$$this$flow", .ext (.flowCollector collId))])
    ∃ endSt,
      Jvm.runJvmRes cfgBaseHooks 50
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_1_emit_prog
        (cfgInitState [(0, .heapRef emAddr), (1, .ext (.cellState newCs)),
          (2, .ext (.continuation contId))] {} jh2) =
        some (.ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef lastRef) "element" = some (.ext (.cellState newCs)) ∧
      endSt.heap.emittedCellStates = [newCs] := by
  dsimp only [cfgBaseHeap]; jvm_prove

theorem configurableAlgorithm_fallback11_emit_bridge_equiv (oldCs newCs collId contId : Nat) :
    let (lastRef, jh1) := cfgBaseHeap.allocFast
      (.instance "kotlin/jvm/internal/Ref$ObjectRef" [("element", .ext (.cellState oldCs))])
    let (emAddr, jh2) := jh1.allocFast
      (.instance clsCfgFallback11
        [("$lastState", .heapRef lastRef), ("$$this$flow", .ext (.flowCollector collId))])
    ∃ endSt,
      Jvm.runJvmRes cfgLayer3Hooks 20
        ConfigurableGameOfLifeAlgorithm_computeGenerationsWithStepWithFallback_1_1_emit_1_prog
        (cfgInitState [(0, .heapRef emAddr), (1, .ext (.cellState newCs)),
          (2, .ext (.continuation contId))] {} jh2) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.emittedCellStates = [newCs] := by
  dsimp only [cfgBaseHeap]; jvm_prove

end Algorithm.KotlinJvmVerification

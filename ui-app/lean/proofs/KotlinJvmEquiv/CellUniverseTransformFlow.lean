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
import Jvm.Tactics
import Jvm.Coroutines
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification

open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-!
# JVM Bytecode & Cooperative Coroutine Verification for `CellUniversePaneStateKt` `transform` Flow

Directly verifies all 9 lifted JVM bytecode methods of the 3-class Kotlin coroutine closure
generated for `.transform { emit(it); delay(5.seconds) }` inside `rememberCellUniversePaneState`:

1. `CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1`:
   - `<init>`, `invokeSuspend`, `create`, `invoke(FlowCollector, Continuation)`, `invoke(Object, Object)`
2. `CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1`:
   - `<init>`, `emit(Object, Continuation)`
3. `CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1$1`:
   - `<init>`, `invokeSuspend(Object)`

Includes `Jvm.Coroutines.runSchedule` cooperative resume and cancellation theorems (both direct
`Result.Failure(CancellationException)` delivery and structured parent-job `ScheduleAction.cancelTree`)
at every `COROUTINE_SUSPENDED` suspension point of `$transform$1.invokeSuspend` and `$transform$1$1.emit`.
-/

/-! ### Self-Contained Domain, Heap, and Layered Hooks (`TransformFlow*` / `transformFlow*`) -/

private abbrev transformFlowCls1 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1"

private abbrev transformFlowCls11 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1"

private abbrev transformFlowCls111 : String :=
  "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1$1"

/-- Domain extension values for the `$inlined$transform$1` Flow coroutine closure. -/
private inductive TransformFlowExt where
  | unitObj
  | coroutineSuspended
  | cancelEx
  | resultFailure (ex : TransformFlowExt)
  | durationCompanion
  | durationUnitSeconds
  | flow (id : Nat)
  | collector (id : Nat)
  | continuation (id : Nat)
  | cellState (id : Nat)
  deriving DecidableEq, Repr, Inhabited

private abbrev TransformFlowVal := Jvm.JvmVal TransformFlowExt

/-- Auxiliary heap state recording `Flow.collect`, `FlowCollector.emit`, and `delay` interactions. -/
private structure TransformFlowHeap where
  suspendOnCollect : Bool := false
  suspendOnEmit : Bool := false
  suspendOnDelay : Bool := false
  collectCalls : List (TransformFlowVal × TransformFlowVal) := []
  emitCalls : List (TransformFlowVal × TransformFlowVal) := []
  delayCallsMs : List UInt64 := []
  deriving Inhabited

private abbrev TransformFlowState := Jvm.JvmState TransformFlowExt TransformFlowHeap

private def transformFlowInitState (slots : List (Nat × TransformFlowVal))
    (hp : TransformFlowHeap := {}) (jh : Jvm.JvmHeap TransformFlowExt := {}) : TransformFlowState :=
  Jvm.initJvmState slots (.i32 0) hp jh

/-- Extracts the wrapped `Throwable` from `kotlin.Result$Failure` for `ResultKt.throwOnFailure`. -/
private def transformFlowExtractFailure? : TransformFlowVal → Option TransformFlowVal
  | .ext (.resultFailure ex) => some (.ext ex)
  | _ => none

/-- Lightweight sentinel-first reference equality so symbolic `Nat` payloads never block `if_acmpne`. -/
private def transformFlowBeqRefExt : TransformFlowExt → TransformFlowExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .unitObj, .unitObj => some true
  | .unitObj, _ => some false
  | _, .unitObj => some false
  | _, _ => none

private def transformFlowIsSubtype (sub sup : String) : Bool :=
  Jvm.defaultClassIsSubtypeOf sub sup ||
  match sub, sup with
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
    "kotlin/coroutines/Continuation" => true
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
    "kotlin/jvm/functions/Function2" => true
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1",
    "kotlinx/coroutines/flow/FlowCollector" => true
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1$1",
    "kotlin/coroutines/Continuation" => true
  | "java/lang/IllegalStateException", "java/lang/RuntimeException" => true
  | "java/lang/IllegalStateException", "java/lang/Exception" => true
  | "java/lang/IllegalStateException", "java/lang/Throwable" => true
  | "java/util/concurrent/CancellationException", "java/lang/RuntimeException" => true
  | "java/util/concurrent/CancellationException", "java/lang/Exception" => true
  | "java/util/concurrent/CancellationException", "java/lang/Throwable" => true
  | _, _ => false

private def transformFlowNewClassFields (cls : String) : List (String × TransformFlowVal) :=
  match cls with
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1" =>
    [("$this_transform", .null), ("L$0", .null), ("label", .i32 0),
     ("arity", .i32 0), ("completion", .null)]
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1" =>
    [("$$this$flow", .null)]
  | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1$1" =>
    [("this$0", .null), ("completion", .null), ("result", .null), ("label", .i32 0),
     ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null)]
  | "java/lang/IllegalStateException" =>
    [("message", .null)]
  | _ => []

/-- Level 0 hooks: Kotlin stdlib, Duration, Delay, Flow, FlowCollector, and coroutine intrinsics. -/
private def transformFlowHooks0 : Jvm.JvmHooks TransformFlowExt TransformFlowHeap where
  beqExt := fun a b => a == b
  beqRefExt := transformFlowBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := transformFlowIsSubtype
  checkCast cls v :=
    match cls, v with
    | "kotlinx/coroutines/flow/Flow", .ext (.flow _) => some v
    | "kotlinx/coroutines/flow/FlowCollector", .ext (.collector _) => some v
    | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
    | "com/alexvanyo/composelife/model/CellState", .ext (.cellState _) => some v
    | "kotlin/time/Duration$Companion", .ext .durationCompanion => some v
    | "kotlin/time/DurationUnit", .ext .durationUnitSeconds => some v
    | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "kotlin/time/Duration", "Companion" => some (.ext .durationCompanion)
    | "kotlin/time/DurationUnit", "SECONDS" => some (.ext .durationUnitSeconds)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (transformFlowNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", recv :: rest =>
      if recv.isRef && !recv.isNull then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
        .str msg :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>",
        "(ILkotlin/coroutines/Continuation;)V", cont :: arity :: .heapRef addr :: rest =>
      let h1 := st.jvmHeap.writeField addr "arity" arity
      let h2 := h1.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>",
        "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      let h' := st.jvmHeap.writeField addr "completion" cont
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "kotlin/time/DurationKt", "toDuration", "(ILkotlin/time/DurationUnit;)J",
          .ext .durationUnitSeconds :: .i32 n :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i64 (n.toUInt64 * 1000) :: rest })
      | "kotlinx/coroutines/DelayKt", "delay-VtjQ1oo",
          "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: .i64 durMs :: rest =>
        let hp' := { st.heap with delayCallsMs := st.heap.delayCallsMs ++ [durMs] }
        let ret := if st.heap.suspendOnDelay then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlinx/coroutines/flow/Flow", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: collector :: flow :: rest =>
      let hp' := { st.heap with collectCalls := st.heap.collectCalls ++ [(flow, collector)] }
      let ret := if st.heap.suspendOnCollect then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | "kotlinx/coroutines/flow/FlowCollector", "emit",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: val :: collector :: rest =>
      let hp' := { st.heap with emitCalls := st.heap.emitCalls ++ [(collector, val)] }
      let ret := if st.heap.suspendOnEmit then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _, _ => .inr none

private def transformFlowCallVoid (hooks : Jvm.JvmHooks TransformFlowExt TransformFlowHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × TransformFlowVal))
    (st : TransformFlowState) (rest : List TransformFlowVal) :
    Option TransformFlowState ⊕ Option TransformFlowVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (transformFlowInitState slots st.heap st.jvmHeap) with
  | some (_, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := rest,
                         jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

private def transformFlowCallVal (hooks : Jvm.JvmHooks TransformFlowExt TransformFlowHeap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (slots : List (Nat × TransformFlowVal))
    (st : TransformFlowState) (rest : List TransformFlowVal) :
    Option TransformFlowState ⊕ Option TransformFlowVal :=
  match Jvm.runJvmResFast hooks fuel prog 0 prog
      (transformFlowInitState slots st.heap st.jvmHeap) with
  | some (res, endSt) =>
    .inl (some { st with pc := st.pc + 1, stack := res :: rest,
                         jvmHeap := endSt.jvmHeap, heap := endSt.heap })
  | none => .inr none

/-- Level 1 hooks: dispatch all 3 lifted `<init>` constructors directly to their lifted bytecode. -/
private def transformFlowHooks1 : Jvm.JvmHooks TransformFlowExt TransformFlowHeap :=
  { transformFlowHooks0 with
    stepInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
        "<init>", "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V",
        cont :: flow :: recv :: rest =>
        transformFlowCallVoid transformFlowHooks0 15
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_init_prog
          [(0, recv), (1, flow), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1",
        "<init>", "(Lkotlinx/coroutines/flow/FlowCollector;)V",
        collector :: recv :: rest =>
        transformFlowCallVoid transformFlowHooks0 15
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_init_prog
          [(0, recv), (1, collector)] st rest
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1$1",
        "<init>",
        "(Lcom/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1;Lkotlin/coroutines/Continuation;)V",
        cont :: outer :: recv :: rest =>
        transformFlowCallVoid transformFlowHooks0 15
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_1_init_prog
          [(0, recv), (1, outer), (2, cont)] st rest
      | _, _, _, _ => transformFlowHooks0.stepInvokeSpecial st cls method desc }

/-- Level 2 hooks: dispatch `$transform$1.{create,invokeSuspend}` and `$transform$1$1.emit`. -/
private def transformFlowHooks2 : Jvm.JvmHooks TransformFlowExt TransformFlowHeap :=
  { transformFlowHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
        "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: collector :: recv :: rest =>
        transformFlowCallVal transformFlowHooks1 25
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_create_prog
          [(0, recv), (1, collector), (2, cont)] st rest
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
        "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
        arg :: recv :: rest =>
        let stCall := transformFlowInitState [(0, recv), (1, arg)] st.heap st.jvmHeap
        match Jvm.runJvmResWithHandlersFast transformFlowHooks1 []
            (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
            60
            CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
            0
            CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
            stCall with
        | some (.returned retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1",
        "emit", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: val :: recv :: rest =>
        let stCall := transformFlowInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResWithHandlersFast transformFlowHooks1 []
            (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
            130
            CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
            0
            CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
            stCall with
        | some (.returned retVal, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := retVal :: rest,
                               jvmHeap := endSt.jvmHeap, heap := endSt.heap })
        | _ => .inr none
      | _, _, _, _ => transformFlowHooks1.stepInvokeVirtual st cls method desc }

/-- Level 3 hooks: dispatch typed `$transform$1.invoke(FlowCollector, Continuation)` for the bridge. -/
private def transformFlowHooks3 : Jvm.JvmHooks TransformFlowExt TransformFlowHeap :=
  { transformFlowHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1",
        "invoke", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: collector :: recv :: rest =>
        transformFlowCallVal transformFlowHooks2 20
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invoke_prog
          [(0, recv), (1, collector), (2, cont)] st rest
      | _, _, _, _ => transformFlowHooks2.stepInvokeVirtual st cls method desc }

/-- Throw delegation hook for `$transform$1$1$1.invokeSuspend`: propagates `.thrown` exceptions
(such as `CancellationException` from `ResultKt.throwOnFailure` inside `$transform$1$1.emit`)
directly back out to `Jvm.Coroutines.stepScheduler`. -/
private def transformFlowDelegateThrowHook : Jvm.JvmThrowHook TransformFlowExt TransformFlowHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokevirtual
        "com/alexvanyo/composelife/ui/app/CellUniversePaneStateKt$rememberCellUniversePaneState$3$1$invokeSuspend$$inlined$transform$1$1"
        "emit" "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: val :: recv :: _ =>
      let stCall := transformFlowInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap
      match Jvm.runJvmResWithHandlersFast transformFlowHooks1 []
          (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
          130
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
          0
          CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
          stCall with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-- Cooperative coroutine scheduler configuration for `$transform$1.invokeSuspend` and
`$transform$1$1$1.invokeSuspend` (which drives `$transform$1$1.emit`). -/
private def transformFlowSchedCfg :
    Jvm.Coroutines.SchedulerConfig TransformFlowExt TransformFlowHeap := {
  hooks := transformFlowHooks2
  lookupProgram := fun
    | "transform1_invokeSuspend" =>
      some {
        prog := CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
        handlers := []
        fuel := 60
      }
    | "transform1_1_1_invokeSuspend" =>
      some {
        prog := CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_1_invokeSuspend_prog
        handlers := []
        fuel := 30
      }
    | _ => none
  encodePayload := fun
    | .ok v => v
    | .failure (.ext ex) => .ext (.resultFailure ex)
    | .failure _ => .ext (.resultFailure .cancelEx)
  extractFailure? := transformFlowExtractFailure?
  isSuspendedVal := fun a b =>
    match a, b with
    | .ext .coroutineSuspended, .ext .coroutineSuspended => true
    | _, _ => false
  baseThrowHook := transformFlowDelegateThrowHook
}

/-! ### Heap Constructors & Single-Pass Existential Helpers -/

private def transformFlowMkC1Heap (flowId collectorId contId : Nat) (lbl : UInt32 := 0) :
    Jvm.JvmHeap TransformFlowExt :=
  { objects := #[
      .instance transformFlowCls1
        [("$this_transform", .ext (.flow flowId)),
         ("L$0", .ext (.collector collectorId)),
         ("label", .i32 lbl),
         ("arity", .i32 2),
         ("completion", .ext (.continuation contId))]
    ] }

private def transformFlowMkC11Heap (collectorId : Nat) : Jvm.JvmHeap TransformFlowExt :=
  { objects := #[
      .instance transformFlowCls11 [("$$this$flow", .ext (.collector collectorId))]
    ] }

private def transformFlowMkC111Heap (collectorId contId : Nat) (lbl : UInt32)
    (res : TransformFlowVal := .null) : Jvm.JvmHeap TransformFlowExt :=
  { objects := #[
      .instance transformFlowCls11 [("$$this$flow", .ext (.collector collectorId))],
      .instance transformFlowCls111
        [("this$0", .heapRef 0),
         ("completion", .ext (.continuation contId)),
         ("result", res),
         ("label", .i32 lbl),
         ("L$0", .null), ("L$1", .null), ("L$2", .null), ("L$3", .null)]
    ] }

private theorem transformFlow_exists_of_map {α β : Type} (x : Option α) (proj : α → β)
    (expected : β) (h : x.map proj = some expected) :
    ∃ a, x = some a ∧ proj a = expected := by
  cases hx : x with
  | none => simp [hx] at h
  | some a =>
    simp only [hx, Option.map_some, Option.some.injEq] at h
    exact ⟨a, rfl, h⟩

private theorem transformFlow_exists_start_and_run {α β γ : Type}
    (startOpt : Option α) (runFn : α → Option β) (proj : α → β → γ) (expected : γ)
    (h : (startOpt.bind fun s0 => (runFn s0).map fun sEnd => proj s0 sEnd) = some expected) :
    ∃ s0 sEnd, startOpt = some s0 ∧ runFn s0 = some sEnd ∧ proj s0 sEnd = expected := by
  cases hs0 : startOpt with
  | none => simp [hs0] at h
  | some s0 =>
    simp only [hs0, Option.bind_some] at h
    cases hrun : runFn s0 with
    | none => simp [hrun] at h
    | some sEnd =>
      simp only [hrun, Option.map_some, Option.some.injEq] at h
      exact ⟨s0, sEnd, rfl, hrun, h⟩

/-! ### Part 1: Direct JVM Equivalence Theorems for All 9 Lifted Bytecode Programs -/

/-- Method 1 (`$transform$1.<init>`): stores `$this_transform`, `arity = 2`, and `completion`. -/
theorem transformFlow_1_init_storesFlowAndSuspendLambdaMetadata (flowId contId : Nat) :
    let jh0 : Jvm.JvmHeap TransformFlowExt :=
      { objects := #[.instance transformFlowCls1 (transformFlowNewClassFields transformFlowCls1)] }
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.flow flowId)), (2, .ext (.continuation contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks0 15
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_init_prog
        st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$this_transform" = some (.ext (.flow flowId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

/-- Method 3 (`$transform$1.create`): allocates a fresh `$transform$1` continuation copying
`$this_transform` from `this`, invoking `$transform$1.<init>`, and spilling the `FlowCollector`
argument into `L$0`. -/
theorem transformFlow_1_create_allocatesAndSpillsCollector
    (flowId collectorId origContId newContId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.collector collectorId)), (2, .ext (.continuation newContId))]
      {} (transformFlowMkC1Heap flowId 0 origContId 0)
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks1 25
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_create_prog
        st0 = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$this_transform" = some (.ext (.flow flowId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.collector collectorId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation newContId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

/-- Method 2 (`$transform$1.invokeSuspend`, synchronous `Flow.collect`): constructs `$transform$1$1`
wrapping the downstream collector, nulls spilled `L$0`, advances `label` to `1`, invokes
`$this_transform.collect`, and returns `Unit.INSTANCE`. -/
theorem transformFlow_1_invokeSuspend_syncCollect_completesUnit
    (flowId collectorId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext .unitObj)]
      { suspendOnCollect := false }
      (transformFlowMkC1Heap flowId collectorId contId 0)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        60
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
        st0 = some (.returned (.ext .unitObj), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$this$flow" = some (.ext (.collector collectorId)) ∧
      endSt.heap.collectCalls = [(.ext (.flow flowId), .heapRef 1)] := by
  jvm_prove

/-- Method 2 (`$transform$1.invokeSuspend`, suspending `Flow.collect`): returns `COROUTINE_SUSPENDED`
with `label = 1`, spilled `L$0 = null`, and the newly allocated `$transform$1$1` collector passed to
`Flow.collect`. -/
theorem transformFlow_1_invokeSuspend_suspendsOnCollect
    (flowId collectorId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext .unitObj)]
      { suspendOnCollect := true }
      (transformFlowMkC1Heap flowId collectorId contId 0)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        60
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
        st0 = some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$$this$flow" = some (.ext (.collector collectorId)) ∧
      endSt.heap.collectCalls = [(.ext (.flow flowId), .heapRef 1)] := by
  jvm_prove

/-- Method 2 (`$transform$1.invokeSuspend`, invalid `label = 2`): throws
`IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem transformFlow_1_invokeSuspend_invalidLabel_throwsIllegalState
    (flowId collectorId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext .unitObj)]
      {} (transformFlowMkC1Heap flowId collectorId contId 2)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        60
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invokeSuspend_prog
        st0 = some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

/-- Method 4 (`$transform$1.invoke(FlowCollector, Continuation)`): chains `create` -> `invokeSuspend`
and returns `COROUTINE_SUSPENDED` iff `suspendOnCollect = true`, else `Unit.INSTANCE`. -/
theorem transformFlow_1_invoke_createsAndRunsInvokeSuspend
    (flowId collectorId origContId callContId : Nat) (suspendOnCollect : Bool) :
    let expectedRet : TransformFlowVal :=
      if suspendOnCollect then .ext .coroutineSuspended else .ext .unitObj
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.collector collectorId)), (2, .ext (.continuation callContId))]
      { suspendOnCollect := suspendOnCollect }
      (transformFlowMkC1Heap flowId 0 origContId 0)
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks2 20
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invoke_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$this$flow" = some (.ext (.collector collectorId)) ∧
      endSt.heap.collectCalls = [(.ext (.flow flowId), .heapRef 2)] := by
  cases suspendOnCollect <;> jvm_prove

/-- Method 5 (`$transform$1.invoke(Object, Object)` synthetic bridge): checks casts to
`FlowCollector` and `Continuation` and delegates to typed `$transform$1.invoke`. -/
theorem transformFlow_1_invoke_bridge_delegatesToTypedInvoke
    (flowId collectorId origContId callContId : Nat) (suspendOnCollect : Bool) :
    let expectedRet : TransformFlowVal :=
      if suspendOnCollect then .ext .coroutineSuspended else .ext .unitObj
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.collector collectorId)), (2, .ext (.continuation callContId))]
      { suspendOnCollect := suspendOnCollect }
      (transformFlowMkC1Heap flowId 0 origContId 0)
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks3 20
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_invoke_1_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "$$this$flow" = some (.ext (.collector collectorId)) ∧
      endSt.heap.collectCalls = [(.ext (.flow flowId), .heapRef 2)] := by
  cases suspendOnCollect <;> jvm_prove

/-- Method 6 (`$transform$1$1.<init>`): stores the downstream `$$this$flow` `FlowCollector`. -/
theorem transformFlow_1_1_init_storesDownstreamCollector (collectorId : Nat) :
    let jh0 : Jvm.JvmHeap TransformFlowExt :=
      { objects := #[.instance transformFlowCls11 (transformFlowNewClassFields transformFlowCls11)] }
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.collector collectorId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks0 15
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_init_prog
        st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$$this$flow" = some (.ext (.collector collectorId)) := by
  jvm_prove

/-- Method 7 (`$transform$1$1.emit`, synchronous fast path): allocates `$transform$1$1$1`, emits
the `CellState` to `$$this$flow`, delays by `5.seconds` (`5000` ms), advances `label` to `2`, and
returns `Unit.INSTANCE`. -/
theorem transformFlow_1_1_emit_sync_emitsAndDelays5Seconds
    (collectorId cellId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext (.continuation contId))]
      { suspendOnEmit := false, suspendOnDelay := false }
      (transformFlowMkC11Heap collectorId)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        130
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
        st0 = some (.returned (.ext .unitObj), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation contId)) ∧
      endSt.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      endSt.heap.delayCallsMs = [5000] := by
  jvm_prove

/-- Method 7 (`$transform$1$1.emit`, suspension point 1): when downstream `emit` returns
`COROUTINE_SUSPENDED`, suspends with `label = 1` and does NOT invoke `delay(5.seconds)`. -/
theorem transformFlow_1_1_emit_suspendsAtEmit_label1
    (collectorId cellId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext (.continuation contId))]
      { suspendOnEmit := true, suspendOnDelay := true }
      (transformFlowMkC11Heap collectorId)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        130
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
        st0 = some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      endSt.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      endSt.heap.delayCallsMs = [] := by
  jvm_prove

/-- Method 7 (`$transform$1$1.emit`, suspension point 2): when downstream `emit` completes
synchronously and `delay(5.seconds)` suspends, returns `COROUTINE_SUSPENDED` with `label = 2` and
`delayCallsMs = [5000]`. -/
theorem transformFlow_1_1_emit_suspendsAtDelay_label2
    (collectorId cellId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext (.continuation contId))]
      { suspendOnEmit := false, suspendOnDelay := true }
      (transformFlowMkC11Heap collectorId)
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        130
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
        st0 = some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      endSt.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      endSt.heap.delayCallsMs = [5000] := by
  jvm_prove

/-- Method 7 (`$transform$1$1.emit`, invalid resumed `label = 3`): clears the `Int.MIN_VALUE` high
bit (`2147483651 -> 3`) and throws `IllegalStateException("call to 'resume' before 'invoke' with coroutine")`. -/
theorem transformFlow_1_1_emit_invalidLabel_throwsIllegalState
    (collectorId contId : Nat) :
    let st0 := transformFlowInitState
      [(0, .heapRef 0), (1, .null), (2, .heapRef 1)]
      {} (transformFlowMkC111Heap collectorId contId 2147483651 (.ext .unitObj))
    ∃ endSt,
      Jvm.runJvmResWithHandlers transformFlowHooks1 []
        (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
        130
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
        st0 = some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

/-- Method 8 (`$transform$1$1$1.<init>`): stores enclosing `this$0` (`$transform$1$1`) and
`ContinuationImpl.completion`. -/
theorem transformFlow_1_1_1_init_storesOuterAndCompletion (collectorId contId : Nat) :
    let jh0 : Jvm.JvmHeap TransformFlowExt :=
      { objects := #[
          .instance transformFlowCls11 [("$$this$flow", .ext (.collector collectorId))],
          .instance transformFlowCls111 (transformFlowNewClassFields transformFlowCls111)
        ] }
    let st0 := transformFlowInitState
      [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks0 15
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_1_init_prog
        st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "this$0" = some (.heapRef 0) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.continuation contId)) := by
  jvm_prove

/-- Method 9 (`$transform$1$1$1.invokeSuspend`): stores `result`, ORs `Int.MIN_VALUE` into `label`,
and re-enters `this$0.emit(null, this)`, advancing from `label = 1` through `delay(5.seconds)` to
`label = 2` and returning `COROUTINE_SUSPENDED` iff `suspendOnDelay = true`, else `Unit.INSTANCE`. -/
theorem transformFlow_1_1_1_invokeSuspend_resumesEmitFromLabel1ToDelay
    (collectorId contId : Nat) (suspendOnDelay : Bool) :
    let expectedRet : TransformFlowVal :=
      if suspendOnDelay then .ext .coroutineSuspended else .ext .unitObj
    let st0 := transformFlowInitState
      [(0, .heapRef 1), (1, .ext .unitObj)]
      { suspendOnDelay := suspendOnDelay }
      (transformFlowMkC111Heap collectorId contId 1)
    ∃ endSt,
      Jvm.runJvmRes transformFlowHooks2 30
        CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_1_invokeSuspend_prog
        st0 = some (expectedRet, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "result" = some (.ext .unitObj) ∧
      endSt.heap.delayCallsMs = [5000] := by
  cases suspendOnDelay <;> jvm_prove

/-! ### Part 2: `Jvm.Coroutines` Cooperative Scheduling, Resume & Cancellation Theorems -/

/-! #### Part 2A: `$transform$1.invokeSuspend` under `Jvm.Coroutines.runSchedule` -/

/-- Initial cooperative `SchedulerState` with parent `LaunchedEffect` job `0` and ready child
`$transform$1.invokeSuspend` task `1` (`label = 0`) configured to suspend at `Flow.collect`. -/
private def transformFlowMkC1SchedState (flowId collectorId contId : Nat) :
    Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap := {
  tasks := [
    { id := 1
      parent? := some 0
      contRef := 0
      programKey := "transform1_invokeSuspend"
      status := .ready
      pendingResume := .ok (.ext .unitObj) },
    { id := 0
      parent? := none
      contRef := 99
      programKey := "parentLaunchedEffectJob"
      status := .suspended }
  ]
  jvmHeap := transformFlowMkC1Heap flowId collectorId contId 0
  heap := { suspendOnCollect := true }
  suspendedSentinel := .ext .coroutineSuspended
  cancelExVal := .ext .cancelEx
}

private def transformFlowC1NormalSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .stepTask 1,
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def transformFlowC1DirectCancelSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .stepTask 1,
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

private def transformFlowC1CancelTreeSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .stepTask 1,
  .cancelTree 0,
  .stepTask 1,
]

/-- `$transform$1.invokeSuspend` under `Jvm.Coroutines.runSchedule` (normal completion):
initial `stepTask 1` suspends on `COROUTINE_SUSPENDED` at `label = 1`, then normal resume
completes with `Unit.INSTANCE`, having invoked `Flow.collect` exactly once with `$transform$1$1`. -/
theorem transformFlow_1_coro_normalResume_completesUnit
    (flowId collectorId contId : Nat) :
    let s0 := transformFlowMkC1SchedState flowId collectorId contId
    ∃ sEnd,
      Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1NormalSchedule s0 =
        some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "L$0" = some .null ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "$$this$flow" = some (.ext (.collector collectorId)) ∧
      sEnd.heap.collectCalls = [(.ext (.flow flowId), .heapRef 1)] := by
  let s0 := transformFlowMkC1SchedState flowId collectorId contId
  let proj := fun sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap =>
    ((sEnd.findTask? 1).map (fun t => t.status),
     sEnd.jvmHeap.readField? (.heapRef 0) "label",
     sEnd.jvmHeap.readField? (.heapRef 0) "L$0",
     sEnd.jvmHeap.readField? (.heapRef 1) "$$this$flow",
     sEnd.heap.collectCalls)
  have ⟨sEnd, hrun, hp⟩ := transformFlow_exists_of_map
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1NormalSchedule s0)
    proj
    (some (.completed (.ext .unitObj)), some (.i32 1), some .null,
     some (.ext (.collector collectorId)), [(.ext (.flow flowId), .heapRef 1)])
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hst, h1⟩
  rcases Prod.mk.inj h1 with ⟨hlbl, h2⟩
  rcases Prod.mk.inj h2 with ⟨hl0, h3⟩
  rcases Prod.mk.inj h3 with ⟨hcol, hcalls⟩
  exact ⟨sEnd, hrun, hst, hlbl, hl0, hcol, hcalls⟩

/-- `$transform$1.invokeSuspend` under `Jvm.Coroutines.runSchedule` (direct cancellation on
`COROUTINE_SUSPENDED`): resuming `label = 1` with `.failure cancelEx` triggers
`ResultKt.throwOnFailure` and exits `.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_coro_cancelOnSuspended_directFailure
    (flowId collectorId contId : Nat) :
    let s0 := transformFlowMkC1SchedState flowId collectorId contId
    ∃ sEnd,
      Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1DirectCancelSchedule s0 =
        some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      sEnd.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      sEnd.heap.collectCalls = [(.ext (.flow flowId), .heapRef 1)] := by
  let s0 := transformFlowMkC1SchedState flowId collectorId contId
  let proj := fun sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap =>
    ((sEnd.findTask? 1).map (fun t => t.status),
     sEnd.jvmHeap.readField? (.heapRef 0) "label",
     sEnd.heap.collectCalls)
  have ⟨sEnd, hrun, hp⟩ := transformFlow_exists_of_map
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1DirectCancelSchedule s0)
    proj
    (some (.failed (.ext .cancelEx)), some (.i32 1), [(.ext (.flow flowId), .heapRef 1)])
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hst, h1⟩
  rcases Prod.mk.inj h1 with ⟨hlbl, hcalls⟩
  exact ⟨sEnd, hrun, hst, hlbl, hcalls⟩

/-- `$transform$1.invokeSuspend` under `Jvm.Coroutines.runSchedule` (structured parent-job
`cancelTree 0` while suspended on `COROUTINE_SUSPENDED`): wakes child task `1` with
`CancellationException`, sets `cancelRequested = true` on both parent and child, and fails task `1`
with `.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_coro_cancelOnSuspended_cancelTree
    (flowId collectorId contId : Nat) :
    let s0 := transformFlowMkC1SchedState flowId collectorId contId
    ∃ sEnd,
      Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1CancelTreeSchedule s0 =
        some sEnd ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 0).map (fun t => t.cancelRequested) = some true ∧
      sEnd.heap.collectCalls = [(.ext (.flow flowId), .heapRef 1)] := by
  let s0 := transformFlowMkC1SchedState flowId collectorId contId
  let proj := fun sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap =>
    ((sEnd.findTask? 1).map (fun t => t.status),
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 0).map (fun t => t.cancelRequested),
     sEnd.heap.collectCalls)
  have ⟨sEnd, hrun, hp⟩ := transformFlow_exists_of_map
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowC1CancelTreeSchedule s0)
    proj
    (some (.failed (.ext .cancelEx)), some true, some true, [(.ext (.flow flowId), .heapRef 1)])
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hst, h1⟩
  rcases Prod.mk.inj h1 with ⟨hc1, h2⟩
  rcases Prod.mk.inj h2 with ⟨hc0, hcalls⟩
  exact ⟨sEnd, hrun, hst, hc1, hc0, hcalls⟩

/-! #### Part 2B: `$transform$1$1.emit` (via `$transform$1$1$1.invokeSuspend`) under `Jvm.Coroutines.runSchedule` -/

/-- Starts `$transform$1$1.emit(cellState, outerCont)` via its real lifted bytecode. When it
suspends with `COROUTINE_SUSPENDED` (at `label = 1` on downstream `emit`, or at `label = 2` on
`delay(5.seconds)`), wraps the newly allocated `$transform$1$1$1` continuation (`heapRef 1`) in a
cooperative `SchedulerState` as child task `1` of parent `LaunchedEffect` job `0`. -/
private def transformFlowStartEmit? (collectorId cellId contId : Nat)
    (suspendOnEmit suspendOnDelay : Bool) :
    Option (Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) :=
  let st0 := transformFlowInitState
    [(0, .heapRef 0), (1, .ext (.cellState cellId)), (2, .ext (.continuation contId))]
    { suspendOnEmit := suspendOnEmit, suspendOnDelay := suspendOnDelay }
    (transformFlowMkC11Heap collectorId)
  match Jvm.runJvmResWithHandlersFast transformFlowHooks1 []
      (Jvm.Coroutines.coroThrowOnFailureHook transformFlowExtractFailure?)
      130
      CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
      0
      CellUniversePaneStateKt_rememberCellUniversePaneState_3_1_invokeSuspend__inlined_transform_1_1_emit_prog
      st0 with
  | some (.returned (.ext .coroutineSuspended), endSt) =>
    some {
      tasks := [
        { id := 1
          parent? := some 0
          contRef := 1
          programKey := "transform1_1_1_invokeSuspend"
          status := .suspended },
        { id := 0
          parent? := none
          contRef := 99
          programKey := "parentLaunchedEffectJob"
          status := .suspended }
      ]
      jvmHeap := endSt.jvmHeap
      heap := endSt.heap
      suspendedSentinel := .ext .coroutineSuspended
      cancelExVal := .ext .cancelEx
    }
  | _ => none

private def transformFlowEmitTwoStageNormalSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def transformFlowEmitSingleResumeSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
]

private def transformFlowEmitDirectCancelSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

private def transformFlowEmitCancelTreeSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .cancelTree 0,
  .stepTask 1,
]

private def transformFlowEmitCancelAtDelayDirectSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
  .deliverResume 1 (.failure (.ext .cancelEx)),
  .stepTask 1,
]

private def transformFlowEmitCancelAtDelayTreeSchedule :
    List (Jvm.Coroutines.ScheduleAction TransformFlowExt) := [
  .deliverResume 1 (.ok (.ext .unitObj)),
  .stepTask 1,
  .cancelTree 0,
  .stepTask 1,
]

/-- `$transform$1$1.emit` two-stage cooperative completion under `Jvm.Coroutines.runSchedule`:
suspends at `emit(it)` (`label = 1`), resumes into `delay(5.seconds)` (`label = 2`,
`COROUTINE_SUSPENDED`), and resumes a second time to complete with `Unit.INSTANCE`, emitting
`cellState` once and delaying exactly `5000` ms. -/
theorem transformFlow_1_1_emit_coro_twoStageNormalCompletion
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId true true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitTwoStageNormalSchedule s0 = some sEnd ∧
      s0.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
      s0.heap.delayCallsMs = [] ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [5000] ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) := by
  let proj := fun (s0 sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (s0.jvmHeap.readField? (.heapRef 1) "label",
     s0.heap.delayCallsMs,
     sEnd.jvmHeap.readField? (.heapRef 1) "label",
     sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId true true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitTwoStageNormalSchedule)
    proj
    (some (.i32 1), [], some (.i32 2),
     [(.ext (.collector collectorId), .ext (.cellState cellId))], [5000],
     some (.completed (.ext .unitObj)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hl0, h1⟩
  rcases Prod.mk.inj h1 with ⟨hd0, h2⟩
  rcases Prod.mk.inj h2 with ⟨hl1, h3⟩
  rcases Prod.mk.inj h3 with ⟨hemit, h4⟩
  rcases Prod.mk.inj h4 with ⟨hdel, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hl0, hd0, hl1, hemit, hdel, hst⟩

/-- `$transform$1$1.emit` direct cancellation at suspension point 1 (downstream `emit` returned
`COROUTINE_SUSPENDED`): resuming with `.failure cancelEx` throws inside `ResultKt.throwOnFailure`
before `delay(5.seconds)`, so `delayCallsMs` remains `[]` and the task exits
`.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_1_emit_coro_cancelAfterEmitSuspend_skipsDelay
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId true true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitDirectCancelSchedule s0 = some sEnd ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [] ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let proj := fun (_ sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId true true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitDirectCancelSchedule)
    proj
    ([(.ext (.collector collectorId), .ext (.cellState cellId))], [],
     some (.failed (.ext .cancelEx)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hemit, h1⟩
  rcases Prod.mk.inj h1 with ⟨hdel, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hemit, hdel, hst⟩

/-- `$transform$1$1.emit` structured parent-job cancellation (`cancelTree 0`) at suspension point 1:
propagates cancellation from parent `LaunchedEffect` job `0` to suspended child `1`, skipping
`delay(5.seconds)` (`delayCallsMs = []`) and failing with `.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_1_emit_coro_cancelTreeAfterEmitSuspend_skipsDelay
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId true true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitCancelTreeSchedule s0 = some sEnd ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [] ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 0).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let proj := fun (_ sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 0).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId true true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitCancelTreeSchedule)
    proj
    ([(.ext (.collector collectorId), .ext (.cellState cellId))], [],
     some true, some true, some (.failed (.ext .cancelEx)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hemit, h1⟩
  rcases Prod.mk.inj h1 with ⟨hdel, h2⟩
  rcases Prod.mk.inj h2 with ⟨hc1, h3⟩
  rcases Prod.mk.inj h3 with ⟨hc0, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hemit, hdel, hc1, hc0, hst⟩

/-- `$transform$1$1.emit` direct cancellation at suspension point 2 (after `emit` resumed normally
and `delay(5.seconds)` returned `COROUTINE_SUSPENDED`): throws `CancellationException` on `label = 2`
resumption after recording the single emission and `5000` ms delay. -/
theorem transformFlow_1_1_emit_coro_cancelAfterDelaySuspend_directFailure
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId true true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitCancelAtDelayDirectSchedule s0 = some sEnd ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [5000] ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let proj := fun (_ sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (sEnd.jvmHeap.readField? (.heapRef 1) "label",
     sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId true true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitCancelAtDelayDirectSchedule)
    proj
    (some (.i32 2), [(.ext (.collector collectorId), .ext (.cellState cellId))], [5000],
     some (.failed (.ext .cancelEx)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hlbl, h1⟩
  rcases Prod.mk.inj h1 with ⟨hemit, h2⟩
  rcases Prod.mk.inj h2 with ⟨hdel, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hlbl, hemit, hdel, hst⟩

/-- `$transform$1$1.emit` structured parent-job cancellation (`cancelTree 0`) at suspension point 2
(suspended inside `delay(5.seconds)`): wakes child `1` with `CancellationException`, sets
`cancelRequested = true`, and exits `.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_1_emit_coro_cancelTreeAfterDelaySuspend
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId true true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitCancelAtDelayTreeSchedule s0 = some sEnd ∧
      sEnd.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [5000] ∧
      (sEnd.findTask? 1).map (fun t => t.cancelRequested) = some true ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let proj := fun (_ sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (sEnd.jvmHeap.readField? (.heapRef 1) "label",
     sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.cancelRequested),
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId true true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitCancelAtDelayTreeSchedule)
    proj
    (some (.i32 2), [(.ext (.collector collectorId), .ext (.cellState cellId))], [5000],
     some true, some (.failed (.ext .cancelEx)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hlbl, h1⟩
  rcases Prod.mk.inj h1 with ⟨hemit, h2⟩
  rcases Prod.mk.inj h2 with ⟨hdel, h3⟩
  rcases Prod.mk.inj h3 with ⟨hc1, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hlbl, hemit, hdel, hc1, hst⟩

/-- `$transform$1$1.emit` when downstream `emit` completes synchronously and only `delay(5.seconds)`
suspends (`label = 2`): normal resume completes with `Unit.INSTANCE`. -/
theorem transformFlow_1_1_emit_coro_syncEmitSuspendDelay_normalResume
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId false true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitSingleResumeSchedule s0 = some sEnd ∧
      s0.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [5000] ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.completed (.ext .unitObj)) := by
  let proj := fun (s0 sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (s0.jvmHeap.readField? (.heapRef 1) "label",
     sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId false true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitSingleResumeSchedule)
    proj
    (some (.i32 2), [(.ext (.collector collectorId), .ext (.cellState cellId))], [5000],
     some (.completed (.ext .unitObj)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hlbl, h1⟩
  rcases Prod.mk.inj h1 with ⟨hemit, h2⟩
  rcases Prod.mk.inj h2 with ⟨hdel, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hlbl, hemit, hdel, hst⟩

/-- `$transform$1$1.emit` when downstream `emit` completes synchronously and `delay(5.seconds)`
suspends (`label = 2`): cancellation on `COROUTINE_SUSPENDED` exits `.failed (.ext .cancelEx)`. -/
theorem transformFlow_1_1_emit_coro_syncEmitSuspendDelay_cancel
    (collectorId cellId contId : Nat) :
    ∃ s0 sEnd,
      transformFlowStartEmit? collectorId cellId contId false true = some s0 ∧
      Jvm.Coroutines.runSchedule transformFlowSchedCfg
        transformFlowEmitDirectCancelSchedule s0 = some sEnd ∧
      s0.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 2) ∧
      sEnd.heap.emitCalls = [(.ext (.collector collectorId), .ext (.cellState cellId))] ∧
      sEnd.heap.delayCallsMs = [5000] ∧
      (sEnd.findTask? 1).map (fun t => t.status) = some (.failed (.ext .cancelEx)) := by
  let proj := fun (s0 sEnd : Jvm.Coroutines.SchedulerState TransformFlowExt TransformFlowHeap) =>
    (s0.jvmHeap.readField? (.heapRef 1) "label",
     sEnd.heap.emitCalls,
     sEnd.heap.delayCallsMs,
     (sEnd.findTask? 1).map (fun t => t.status))
  have ⟨s0, sEnd, hs0, hrun, hp⟩ := transformFlow_exists_start_and_run
    (transformFlowStartEmit? collectorId cellId contId false true)
    (Jvm.Coroutines.runSchedule transformFlowSchedCfg transformFlowEmitDirectCancelSchedule)
    proj
    (some (.i32 2), [(.ext (.collector collectorId), .ext (.cellState cellId))], [5000],
     some (.failed (.ext .cancelEx)))
    (by jvm_rfl)
  rcases Prod.mk.inj hp with ⟨hlbl, h1⟩
  rcases Prod.mk.inj h1 with ⟨hemit, h2⟩
  rcases Prod.mk.inj h2 with ⟨hdel, hst⟩
  exact ⟨s0, sEnd, hs0, hrun, hlbl, hemit, hdel, hst⟩

end UiApp.KotlinJvmVerification

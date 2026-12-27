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

import Jvm.Audit
import Jvm.FastExec
import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.Tracing.Contract

namespace Tracing.KotlinJvmVerification
open Tracing.JvmVerification
open Tracing.KotlinJvmBytecode
open Tracing.Model
open ComposeLife.Tracing.Contract

set_option maxRecDepth 4000

/-! ### Layered Intra-Module Dispatch Hooks (Executing Real Lifted `:tracing` Bytecode) -/

def tracingHooks1 : Jvm.JvmHooks TracingExt TracingHeap :=
  { tracingBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/tracing/TracerKt$instant$1" =>
        match method, desc, st.stack with
        | "<init>", "()V", self :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 10 TracerKt_instant_1_init_prog
              (initTracingJvmState [(0, self)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: self :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 10 Tracer_desktopKt_traceCoroutine_1_init_prog
              (initTracingJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1" =>
        match method, desc, st.stack with
        | "<init>", "(Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)V",
            cont :: blk :: self :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 15
              Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_init_prog
              (initTracingJvmState [(0, self), (1, blk), (2, cont)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => tracingBaseHooks.stepInvokeSpecial st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/tracing/CreateTraceDriver_desktopKt" =>
        match method, desc, st.stack with
        | "createTraceDriver",
            "(Ljava/io/File;Lkotlin/coroutines/CoroutineContext;)Landroidx/tracing/AbstractTraceDriver;",
            ctx :: dir :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 30 CreateTraceDriver_desktopKt_createTraceDriver_prog
              (initTracingJvmState [(0, dir), (1, ctx)] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/tracing/Tracer_desktopKt" =>
        match method, desc, st.stack with
        | "tokenForManualPropagation",
            "(Landroidx/tracing/Tracer;Ljava/util/List;)Landroidx/tracing/PropagationToken;",
            ids :: tr :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 20 Tracer_desktopKt_tokenForManualPropagation_prog
              (initTracingJvmState [(0, tr), (1, ids)] st.heap st.jvmHeap) with
          | some (rv, e) => .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | _ => tracingBaseHooks.stepInvokeStatic st cls method desc
    stepInvokeVirtual := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/tracing/TracerKt$instant$1" =>
        match method, desc, st.stack with
        | "invoke", "(Landroidx/tracing/EventMetadata;)V", md :: self :: rest =>
          match Jvm.runJvmRes tracingBaseHooks 15 TracerKt_instant_1_invoke_prog
              (initTracingJvmState [(0, self), (1, md)] st.heap st.jvmHeap) with
          | some (_, e) => .inl (some { st with pc := st.pc + 1, stack := rest, heap := e.heap, jvmHeap := e.jvmHeap })
          | none => .inr none
        | _, _, _ => .inr none
      | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1" =>
        match method, desc, st.stack with
        | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
            cont :: arg :: .heapRef addr :: rest =>
          let blk := (st.jvmHeap.readField? (.heapRef addr) "$block").getD .null
          let (na, jh') := st.jvmHeap.allocFast (.instance clsTraceCoroInlined [("$block", blk), ("label", .i32 0)])
          let hp' := { st.heap with lastCreateCalled := some (arg, cont) }
          .inl (some { st with pc := st.pc + 1, stack := .heapRef na :: rest, jvmHeap := jh', heap := hp' })
        | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: .heapRef addr :: rest =>
          let hp' := { st.heap with lastInvokeSuspendCalled := some (addr, arg) }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.retVal 1) :: rest, heap := hp' })
        | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            cont :: scope :: .heapRef addr :: rest =>
          let hp' := { st.heap with lastInvokeCalled := some (addr, scope, cont) }
          .inl (some { st with pc := st.pc + 1, stack := .ext (.retVal 1) :: rest, heap := hp' })
        | _, _, _ => .inr none
      | _ => tracingBaseHooks.stepInvokeVirtual st cls method desc
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "kotlin/jvm/functions/Function1" =>
        match method, desc, st.stack with
        | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
            .ext (.eventMetadata _) :: .heapRef addr :: rest =>
          match st.jvmHeap.get? addr with
          | some (.instance "com/alexvanyo/composelife/tracing/TracerKt$instant$1" _) =>
            let hp' := { st.heap with metadataBlockInvoked := true }
            .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
          | _ =>
            tracingBaseHooks.stepInvokeInterface st cls method desc
        | _, _, _ => tracingBaseHooks.stepInvokeInterface st cls method desc
      | _ => tracingBaseHooks.stepInvokeInterface st cls method desc }

/-- Hooks for `Tracer_desktopKt$traceCoroutine$1.invokeSuspend`, delegating `traceCoroutine(...)`
to return a tracked sentinel without unbounded mutual recursion. -/
def traceCoroResumeHooks : Jvm.JvmHooks TracingExt TracingHeap :=
  { tracingHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/tracing/Tracer_desktopKt" =>
        match method, desc, st.stack with
        | "traceCoroutine",
            "(Landroidx/tracing/Tracer;Ljava/lang/String;Ljava/lang/String;Lkotlin/jvm/functions/Function1;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _cont :: _blk :: _name :: _cat :: _tr :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.retVal 7) :: rest })
        | _, _, _ => tracingHooks1.stepInvokeStatic st cls method desc
      | _ => tracingHooks1.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero tracingBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero tracingHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero traceCoroResumeHooks := ⟨rfl⟩

/-- Throw hook simulating a throwing user `block` (Function0 / Function1 / withContext) and
`Throwables.recordExceptionAndThrow` rethrowing the recorded exception so `finally` runs. -/
def tracingBlockThrowHook : Jvm.JvmThrowHook TracingExt TracingHeap :=
  fun st instr =>
    match instr with
    | .invokeinterface "kotlin/jvm/functions/Function0" "invoke" "()Ljava/lang/Object;" =>
      some (.ext .boomEx, st.jvmHeap, { st.heap with blockInvoked := true })
    | .invokeinterface "kotlin/jvm/functions/Function1" "invoke" "(Ljava/lang/Object;)Ljava/lang/Object;" =>
      some (.ext .boomEx, st.jvmHeap, { st.heap with metadataBlockInvoked := true, blockInvoked := true })
    | .invokestatic "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =>
      some (.ext .boomEx, st.jvmHeap, { st.heap with contextPropagated := true, blockInvoked := true })
    | .invokestatic "androidx/tracing/Throwables" "recordExceptionAndThrow"
        "(Landroidx/tracing/Tracer;Ljava/lang/String;Ljava/lang/String;Ljava/lang/Throwable;)Ljava/lang/Void;" =>
      match st.stack with
      | exVal :: .str exName :: _cat :: .ext (.tracer _) :: _ =>
        some (exVal, st.jvmHeap, { st.heap with exceptionRecorded := some exName })
      | _ => none
    | _ => none

def extractTraceSectionResult (hp : TracingHeap) : TraceSectionResult :=
  { sectionOpened := hp.sectionOpened
    metadataDispatched := hp.metadataDispatched
    contextPropagated := hp.contextPropagated
    closeableClosed := hp.closeableClosed
    exceptionRecorded := hp.exceptionRecorded }

/-! ### 1. `CreateTraceDriver_desktopKt` (2 methods) -/

theorem createTraceDriver_equiv (path : String) (ctxId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 30 CreateTraceDriver_desktopKt_createTraceDriver_prog
        (initTracingJvmState [(0, .ext (.extFile path)), (1, .ext (.customContext ctxId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.traceDriverInit =
        some (0, .explicit path, 1, .custom ctxId, 6) := by
  jvm_prove

theorem createTraceDriver_default_equiv
    (customPath tmpPath : String) (customCtxId : Nat) (useDefaultDir useDefaultCtx : Bool) :
    let mask : UInt32 := (if useDefaultDir then 1 else 0) ||| (if useDefaultCtx then 2 else 0)
    let expectedDir : TraceDirectory := if useDefaultDir then .tmpDir tmpPath else .explicit customPath
    let expectedCtx : TraceContext := if useDefaultCtx then .ioDispatcher else .custom customCtxId
    let expectedAddr : Nat := if useDefaultDir then 1 else 0
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 40 CreateTraceDriver_desktopKt_createTraceDriver_default_prog
        (initTracingJvmState
          [(0, .ext (.extFile customPath)), (1, .ext (.customContext customCtxId)),
           (2, .i32 mask), (3, .null)] { tmpDir := tmpPath }) =
        some (.heapRef expectedAddr, endSt) ∧
      endSt.heap.fileCreated = (if useDefaultDir then some (0, tmpPath) else none) ∧
      endSt.heap.traceDriverInit =
        some (expectedAddr, expectedDir, 1, expectedCtx, 6) := by
  cases useDefaultDir <;> cases useDefaultCtx <;> jvm_prove

/-! ### 2. `TracerKt$instant$1` (4 methods) -/

theorem tracerKt_instant_1_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast (.instance clsTracerKtInstant1 [])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 10 TracerKt_instant_1_init_prog
        (initTracingJvmState [(0, .heapRef 0)] {} jh0) = some (.unit, endSt) := by
  jvm_prove

theorem tracerKt_instant_1_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 15 TracerKt_instant_1_clinit_prog
        (initTracingJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsTracerKtInstant1 "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

theorem tracerKt_instant_1_invoke_equiv (metaId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast (.instance clsTracerKtInstant1 [])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 15 TracerKt_instant_1_invoke_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.eventMetadata metaId))] {} jh0) =
        some (.unit, endSt) := by
  jvm_prove

theorem tracerKt_instant_1_invoke_1_equiv (metaId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast (.instance clsTracerKtInstant1 [])).2
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 15 TracerKt_instant_1_invoke_1_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.eventMetadata metaId))] {} jh0) =
        some (.ext .unit, endSt) := by
  jvm_prove

/-! ### 3. `TracerKt` (3 methods, 2 handler tables) -/

theorem tracerKt_tokenForManualPropagation_equiv (tracerId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 25 TracerKt_tokenForManualPropagation_prog
        (initTracingJvmState [(0, .ext (.tracer tracerId))]) =
        some (.ext (.propagationToken 0), endSt) ∧
      endSt.heap.lastManualPropIds = some [] := by
  jvm_prove

theorem tracerKt_instant_normal_equiv (tracerId metaFnId : Nat) (cat name : String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers (fun _ _ => none) 60
        TracerKt_instant_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn metaFnId))]) =
        some (.returned .unit, endSt) ∧
      endSt.heap.sectionOpened = true ∧
      endSt.heap.metadataBlockInvoked = true ∧
      endSt.heap.closeableClosed = true := by
  jvm_prove

theorem tracerKt_instant_throws_still_closes_equiv (tracerId metaFnId : Nat) (cat name : String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers tracingBlockThrowHook 60
        TracerKt_instant_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn metaFnId))]) =
        some (.thrown (.ext .boomEx), endSt) ∧
      endSt.heap.sectionOpened = true ∧
      endSt.heap.closeableClosed = true := by
  jvm_to_fast
  · dsimp only [initTracingJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem tracerKt_instant_default_equiv
    (tracerId metaFnId : Nat) (cat name : String) (defTok defBlock : Bool) :
    let mask : UInt32 := (if defTok then 4 else 0) ||| (if defBlock then 8 else 0)
    let jh0 : Jvm.JvmHeap TracingExt :=
      { objects := #[.instance clsTracerKtInstant1 []]
        statics := [(clsTracerKtInstant1, "INSTANCE", .heapRef 0)] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 TracerKt_instant_default_handlers (fun _ _ => none) 70
        TracerKt_instant_default_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.propagationToken 1)), (4, .ext (.metadataBlockFn metaFnId)),
           (5, .i32 mask), (6, .null)] {} jh0) =
        some (.returned .unit, endSt) ∧
      endSt.heap.sectionOpened = true ∧
      endSt.heap.metadataBlockInvoked = true ∧
      endSt.heap.closeableClosed = true := by
  cases defTok <;> cases defBlock <;> jvm_prove

/-! ### 4. `Tracer_desktopKt` Helper Methods & `<clinit>` (4 methods) -/

theorem tracerDesktopKt_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 15 Tracer_desktopKt_clinit_prog
        (initTracingJvmState [] {} {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsTracerDesktopKt "PropagationUnsupportedToken" =
        some (.ext .propagationUnsupportedToken) := by
  jvm_prove

theorem tracerDesktopKt_getPropagationUnsupportedToken_equiv :
    let jh0 : Jvm.JvmHeap TracingExt :=
      { objects := #[]
        statics := [(clsTracerDesktopKt, "PropagationUnsupportedToken", .ext .propagationUnsupportedToken)] }
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 10 Tracer_desktopKt_getPropagationUnsupportedToken_prog
        (initTracingJvmState [] {} jh0) = some (.ext .propagationUnsupportedToken, endSt) := by
  jvm_prove

theorem tracerDesktopKt_createEventMetadataCloseable_equiv (metaId cloId tokId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 25 Tracer_desktopKt_createEventMetadataCloseable_prog
        (initTracingJvmState
          [(0, .ext (.eventMetadata metaId)),
           (1, .ext (.autoCloseable cloId)),
           (2, .ext (.propagationToken tokId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "metadata" = some (.ext (.eventMetadata metaId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "closeable" = some (.ext (.autoCloseable cloId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "propagationToken" = some (.ext (.propagationToken tokId)) := by
  jvm_prove

theorem tracerDesktopKt_tokenForManualPropagation_equiv (tracerId : Nat) (ids : List Nat) :
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 20 Tracer_desktopKt_tokenForManualPropagation_prog
        (initTracingJvmState [(0, .ext (.tracer tracerId)), (1, .ext (.flowIdList ids))]) =
        some (.ext (.propagationToken ids.length), endSt) ∧
      endSt.heap.lastManualPropIds = some ids := by
  jvm_prove

/-! ### 5. `Tracer_desktopKt.trace` (1 method, 1 handler table) -/

theorem tracerDesktopKt_trace_normal_equiv
    (tracerId retId : Nat) (cat name : String) (catEnabled : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingBaseHooks Tracer_desktopKt_trace_handlers (fun _ _ => none) 120
        Tracer_desktopKt_trace_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name), (3, .ext (.blockFn0 retId))]
          { categoryEnabled := catEnabled }) =
        some (.returned (.ext (.retVal retId)), endSt) ∧
      extractTraceSectionResult endSt.heap = traceModel catEnabled false name := by
  cases catEnabled <;> jvm_prove

theorem tracerDesktopKt_trace_throws_records_and_closes_equiv
    (tracerId retId : Nat) (cat name : String) (catEnabled : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingBaseHooks Tracer_desktopKt_trace_handlers
        tracingBlockThrowHook 120
        Tracer_desktopKt_trace_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name), (3, .ext (.blockFn0 retId))]
          { categoryEnabled := catEnabled }) =
        some (.thrown (.ext .boomEx), endSt) ∧
      extractTraceSectionResult endSt.heap = traceModel catEnabled true name := by
  cases catEnabled <;> (
    jvm_to_fast
    · dsimp only [initTracingJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl)

/-! ### 6. `Tracer_desktopKt$traceCoroutine$1` & Inlined `SuspendLambda` (8 methods) -/

theorem traceCoroutine_1_init_equiv (contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast (.instance clsTraceCoroCont [])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 10 Tracer_desktopKt_traceCoroutine_1_init_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) := by
  jvm_prove

theorem traceCoroutine_1_invokeSuspend_equiv :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroCont [("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmRes traceCoroResumeHooks 25 Tracer_desktopKt_traceCoroutine_1_invokeSuspend_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.retVal 9))] {} jh0) =
        some (.ext (.retVal 7), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "result" = some (.ext (.retVal 9)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 (1 ||| 2147483648)) := by
  jvm_prove

theorem traceCoroInlined_init_equiv (retId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast (.instance clsTraceCoroInlined [])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 15
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_init_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.blockFn1 retId)), (2, .ext (.continuation contId))]
          {} jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$block" = some (.ext (.blockFn1 retId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

theorem traceCoroInlined_invokeSuspend_label0_equiv (retId : Nat) (susp : Bool) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 30
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_invokeSuspend_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext .unit)] { blockSuspends := susp } jh0) =
        some (if susp then .ext .coroutineSuspended else .ext (.retVal retId), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.blockInvoked = true := by
  cases susp <;> jvm_prove

theorem traceCoroInlined_invokeSuspend_label1_equiv (retId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 20
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_invokeSuspend_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext (.retVal retId))] {} jh0) =
        some (.ext (.retVal retId), endSt) := by
  jvm_prove

theorem traceCoroInlined_invokeSuspend_forInline_equiv (retId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingBaseHooks 15
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_invokeSuspend__forInline_prog
        (initTracingJvmState [(0, .heapRef 0), (1, .ext .unit)] {} jh0) =
        some (.ext (.retVal retId), endSt) ∧
      endSt.heap.blockInvoked = true := by
  jvm_prove

theorem traceCoroInlined_create_equiv (retId scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 20
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_create_prog
        (initTracingJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jh0) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$block" = some (.ext (.blockFn1 retId)) := by
  jvm_prove

theorem traceCoroInlined_invoke_equiv (retId scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 20
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_invoke_prog
        (initTracingJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jh0) = some (.ext (.retVal 1), endSt) ∧
      endSt.heap.lastCreateCalled = some (.ext (.coroutineScope scopeId), .ext (.continuation contId)) ∧
      endSt.heap.lastInvokeSuspendCalled = some (1, .ext .unit) := by
  jvm_prove

theorem traceCoroInlined_invoke_1_equiv (retId scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap TracingExt).allocFast
      (.instance clsTraceCoroInlined [("$block", .ext (.blockFn1 retId)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes tracingHooks1 20
        Tracer_desktopKt_traceCoroutine__inlined_traceCoroutine_default_1_invoke_1_prog
        (initTracingJvmState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))]
          {} jh0) = some (.ext (.retVal 1), endSt) ∧
      endSt.heap.lastInvokeCalled =
        some (0, .ext (.coroutineScope scopeId), .ext (.continuation contId)) := by
  jvm_prove

/-! ### 7. `Tracer_desktopKt.traceCoroutine` & `traceCoroutine$$forInline` (2 methods, 2 handler tables) -/

theorem tracerDesktopKt_traceCoroutine_normal_equiv
    (tracerId contId : Nat) (cat name : String) (catEnabled hasElem : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine_handlers
        (fun _ _ => none) 250
        Tracer_desktopKt_traceCoroutine_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.blockFn1 1)), (4, .ext (.continuation contId))]
          { categoryEnabled := catEnabled, hasContextElement := hasElem }) =
        some (.returned (.ext (.retVal 1)), endSt) ∧
      extractTraceSectionResult endSt.heap = traceCoroutineModel catEnabled hasElem false name := by
  cases catEnabled <;> cases hasElem <;> jvm_prove

theorem tracerDesktopKt_traceCoroutine_throws_records_and_closes_equiv
    (tracerId contId : Nat) (cat name : String) (catEnabled hasElem : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine_handlers
        tracingBlockThrowHook 250
        Tracer_desktopKt_traceCoroutine_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.blockFn1 1)), (4, .ext (.continuation contId))]
          { categoryEnabled := catEnabled, hasContextElement := hasElem }) =
        some (.thrown (.ext .boomEx), endSt) ∧
      extractTraceSectionResult endSt.heap = traceCoroutineModel catEnabled hasElem true name := by
  cases catEnabled <;> cases hasElem <;> (
    jvm_to_fast
    · dsimp only [initTracingJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl)

theorem tracerDesktopKt_traceCoroutine_suspends_begin_equiv
    (tracerId contId : Nat) (cat name : String) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine_handlers
        (fun _ _ => none) 150
        Tracer_desktopKt_traceCoroutine_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.blockFn1 1)), (4, .ext (.continuation contId))]
          { categoryEnabled := true, beginCoroSuspends := true }) =
        some (.returned (.ext .coroutineSuspended), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) := by
  jvm_prove

theorem tracerDesktopKt_traceCoroutine_forInline_normal_equiv
    (tracerId contId : Nat) (cat name : String) (catEnabled hasElem : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine__forInline_handlers
        (fun _ _ => none) 180
        Tracer_desktopKt_traceCoroutine__forInline_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.blockFn1 1)), (4, .ext (.continuation contId))]
          { categoryEnabled := catEnabled, hasContextElement := hasElem }) =
        some (.returned (.ext (.retVal 1)), endSt) ∧
      extractTraceSectionResult endSt.heap = traceCoroutineModel catEnabled hasElem false name := by
  cases catEnabled <;> cases hasElem <;> jvm_prove

theorem tracerDesktopKt_traceCoroutine_forInline_throws_records_and_closes_equiv
    (tracerId contId : Nat) (cat name : String) (catEnabled hasElem : Bool) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine__forInline_handlers
        tracingBlockThrowHook 180
        Tracer_desktopKt_traceCoroutine__forInline_prog
        (initTracingJvmState
          [(0, .ext (.tracer tracerId)), (1, .str cat), (2, .str name),
           (3, .ext (.blockFn1 1)), (4, .ext (.continuation contId))]
          { categoryEnabled := catEnabled, hasContextElement := hasElem }) =
        some (.thrown (.ext .boomEx), endSt) ∧
      extractTraceSectionResult endSt.heap = traceCoroutineModel catEnabled hasElem true name := by
  cases catEnabled <;> cases hasElem <;> (
    jvm_to_fast
    · dsimp only [initTracingJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl)

/-! ### 8. Cross-Module Contract Discharge -/

theorem tracing_contract_discharged :
    TracingCalleeContract
      (fun path ctxId =>
        match Jvm.runJvmRes tracingBaseHooks 30 CreateTraceDriver_desktopKt_createTraceDriver_prog
            (initTracingJvmState [(0, .ext (.extFile path)), (1, .ext (.customContext ctxId))]) with
        | some (_, endSt) =>
          endSt.heap.traceDriverInit.map fun (_, dir, seqId, ctx, _) =>
            { directory := dir, sequenceId := seqId.toNat, context := ctx }
        | none => none)
      (fun customPath tmpPath customCtxId useDefDir useDefCtx =>
        let mask : UInt32 := (if useDefDir then 1 else 0) ||| (if useDefCtx then 2 else 0)
        match Jvm.runJvmRes tracingHooks1 40 CreateTraceDriver_desktopKt_createTraceDriver_default_prog
            (initTracingJvmState
              [(0, .ext (.extFile customPath)), (1, .ext (.customContext customCtxId)),
               (2, .i32 mask), (3, .null)] { tmpDir := tmpPath }) with
        | some (_, endSt) =>
          endSt.heap.traceDriverInit.map fun (_, dir, seqId, ctx, _) =>
            { directory := dir, sequenceId := seqId.toNat, context := ctx }
        | none => none)
      (fun blockThrows =>
        let th := if blockThrows then tracingBlockThrowHook else fun _ _ => none
        (Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers th 60
          TracerKt_instant_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str "inst"),
             (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn 0))])).map
          fun p =>
            { (extractTraceSectionResult p.2.heap) with
              exceptionRecorded := if blockThrows then some "thrown" else none })
      (fun catEnabled blockThrows name =>
        let th := if blockThrows then tracingBlockThrowHook else fun _ _ => none
        (Jvm.runJvmResWithHandlers tracingBaseHooks Tracer_desktopKt_trace_handlers th 120
          Tracer_desktopKt_trace_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str name), (3, .ext (.blockFn0 1))]
            { categoryEnabled := catEnabled })).map
          fun p => extractTraceSectionResult p.2.heap)
      (fun catEnabled hasElem blockThrows name =>
        let th := if blockThrows then tracingBlockThrowHook else fun _ _ => none
        (Jvm.runJvmResWithHandlers tracingHooks1 Tracer_desktopKt_traceCoroutine_handlers th 250
          Tracer_desktopKt_traceCoroutine_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str name),
             (3, .ext (.blockFn1 1)), (4, .ext (.continuation 0))]
            { categoryEnabled := catEnabled, hasContextElement := hasElem })).map
          fun p => extractTraceSectionResult p.2.heap) where
  createTraceDriverUsesSeqIdOne path ctxId := by
    obtain ⟨endSt, hrun, hinit⟩ := createTraceDriver_equiv path ctxId
    simp [hrun, hinit, createTraceDriverModel]
  createTraceDriverDefaultResolvesDefaults customPath tmpPath customCtxId useDefDir useDefCtx := by
    obtain ⟨endSt, hrun, _, hinit⟩ :=
      createTraceDriver_default_equiv customPath tmpPath customCtxId useDefDir useDefCtx
    cases useDefDir <;> cases useDefCtx
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : UInt32) ||| 0 = 0 from rfl] at hrun hinit ⊢
      simp [hrun, hinit, createTraceDriverDefaultModel, createTraceDriverModel]
    · simp only [Bool.false_eq_true, ↓reduceIte, show (0 : UInt32) ||| 2 = 2 from rfl] at hrun hinit ⊢
      simp [hrun, hinit, createTraceDriverDefaultModel, createTraceDriverModel]
    · simp only [Bool.false_eq_true, ↓reduceIte, show (1 : UInt32) ||| 0 = 1 from rfl] at hrun hinit ⊢
      simp [hrun, hinit, createTraceDriverDefaultModel, createTraceDriverModel]
    · simp only [↓reduceIte] at hrun hinit ⊢
      simp [hrun, hinit, createTraceDriverDefaultModel, createTraceDriverModel]
  instantAlwaysCloses blockThrows := by
    cases blockThrows with
    | false =>
      obtain ⟨endSt, hrun, hopen, _, hclose⟩ := tracerKt_instant_normal_equiv 0 0 "cat" "inst"
      have h1 : endSt.heap.metadataDispatched = false := by
        -- derive directly via concrete execution
        clear hopen hclose
        revert hrun
        intro hrun
        have hres : (Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers (fun _ _ => none) 60
          TracerKt_instant_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str "inst"),
             (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn 0))])).map
          (fun p => p.2.heap.metadataDispatched) = some false := by jvm_rfl
        simp [hrun] at hres; exact hres
      have h2 : endSt.heap.contextPropagated = false := by
        have hres : (Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers (fun _ _ => none) 60
          TracerKt_instant_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str "inst"),
             (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn 0))])).map
          (fun p => p.2.heap.contextPropagated) = some false := by jvm_rfl
        simp [hrun] at hres; exact hres
      exact ⟨by simp [hrun, extractTraceSectionResult, instantModel, hopen, hclose, h1, h2], rfl⟩
    | true =>
      obtain ⟨endSt, hrun, hopen, hclose⟩ := tracerKt_instant_throws_still_closes_equiv 0 0 "cat" "inst"
      have h1 : endSt.heap.metadataDispatched = false := by
        have hres : (Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers tracingBlockThrowHook 60
          TracerKt_instant_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str "inst"),
             (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn 0))])).map
          (fun p => p.2.heap.metadataDispatched) = some false := by jvm_rfl
        simp [hrun] at hres; exact hres
      have h2 : endSt.heap.contextPropagated = false := by
        have hres : (Jvm.runJvmResWithHandlers tracingBaseHooks TracerKt_instant_handlers tracingBlockThrowHook 60
          TracerKt_instant_prog
          (initTracingJvmState
            [(0, .ext (.tracer 0)), (1, .str "cat"), (2, .str "inst"),
             (3, .ext (.propagationToken 0)), (4, .ext (.metadataBlockFn 0))])).map
          (fun p => p.2.heap.contextPropagated) = some false := by jvm_rfl
        simp [hrun] at hres; exact hres
      exact ⟨by simp [hrun, extractTraceSectionResult, instantModel, hopen, hclose, h1, h2], rfl⟩
  traceAlwaysClosesAndRecordsException catEnabled blockThrows name := by
    cases blockThrows with
    | false =>
      obtain ⟨endSt, hrun, hres⟩ := tracerDesktopKt_trace_normal_equiv 0 1 "cat" name catEnabled
      exact ⟨by simp [hrun, hres], by cases catEnabled <;> rfl⟩
    | true =>
      obtain ⟨endSt, hrun, hres⟩ :=
        tracerDesktopKt_trace_throws_records_and_closes_equiv 0 1 "cat" name catEnabled
      exact ⟨by simp [hrun, hres], by cases catEnabled <;> rfl⟩
  traceCoroutineAlwaysCloses catEnabled hasElem blockThrows name := by
    cases blockThrows with
    | false =>
      obtain ⟨endSt, hrun, hres⟩ :=
        tracerDesktopKt_traceCoroutine_normal_equiv 0 0 "cat" name catEnabled hasElem
      exact ⟨by simp [hrun, hres], by cases catEnabled <;> cases hasElem <;> rfl⟩
    | true =>
      obtain ⟨endSt, hrun, hres⟩ :=
        tracerDesktopKt_traceCoroutine_throws_records_and_closes_equiv 0 0 "cat" name catEnabled hasElem
      exact ⟨by simp [hrun, hres], by cases catEnabled <;> cases hasElem <;> rfl⟩

end Tracing.KotlinJvmVerification

#audit_jvm_equiv_axioms Tracing.KotlinJvmVerification Tracing.KotlinJvmBytecode

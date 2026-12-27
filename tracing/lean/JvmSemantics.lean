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

import Jvm
import models.TracingModel

namespace Tracing.JvmVerification

export Jvm (JvmInstr setLocal)

/-- Domain-specific JVM extension values for `:tracing`. -/
inductive TracingExt where
  | unit
  | coroutineSuspended
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | extFile (path : String)
  | customContext (id : Nat)
  | ioDispatcher
  | contextElement (id : Nat)
  | combinedContext (baseId elemId : Nat)
  | traceSink (dir : Tracing.Model.TraceDirectory) (seqId : UInt32) (ctx : Tracing.Model.TraceContext)
  | tracer (id : Nat)
  | propagationToken (id : Nat)
  | propagationUnsupportedToken
  | eventMetadata (id : Nat)
  | autoCloseable (id : Nat)
  | emptyCloseable
  | blockFn0 (ret : Nat)
  | blockFn1 (ret : Nat)
  | metadataBlockFn (id : Nat)
  | retVal (id : Nat)
  | flowIdList (ids : List Nat)
  | boomEx
  deriving Repr, Inhabited

abbrev TracingVal := Jvm.JvmVal TracingExt

/-- Auxiliary heap state tracking tracing side effects, coroutine suspension flags, and
resource-closure accounting. -/
structure TracingHeap where
  tmpDir : String := "/tmp"
  categoryEnabled : Bool := true
  hasContextElement : Bool := false
  beginCoroSuspends : Bool := false
  withContextSuspends : Bool := false
  blockSuspends : Bool := false
  sectionOpened : Bool := false
  metadataDispatched : Bool := false
  contextPropagated : Bool := false
  closeableClosed : Bool := false
  metadataBlockInvoked : Bool := false
  blockInvoked : Bool := false
  exceptionRecorded : Option String := none
  fileCreated : Option (Nat × String) := none
  traceDriverInit : Option (Nat × Tracing.Model.TraceDirectory × UInt32 × Tracing.Model.TraceContext × UInt32) := none
  lastManualPropIds : Option (List Nat) := none
  lastSuspendLambdaInit : Option (UInt32 × TracingVal) := none
  lastCreateCalled : Option (TracingVal × TracingVal) := none
  lastInvokeSuspendCalled : Option (Nat × TracingVal) := none
  lastInvokeCalled : Option (Nat × TracingVal × TracingVal) := none
  deriving Inhabited

abbrev TracingState := Jvm.JvmState TracingExt TracingHeap

def clsCreateTraceDriverDesktopKt : String :=
  "com/alexvanyo/composelife/tracing/CreateTraceDriver_desktopKt"
def clsTracerKt : String := "com/alexvanyo/composelife/tracing/TracerKt"
def clsTracerKtInstant1 : String := "com/alexvanyo/composelife/tracing/TracerKt$instant$1"
def clsTracerDesktopKt : String := "com/alexvanyo/composelife/tracing/Tracer_desktopKt"
def clsTraceCoroCont : String :=
  "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$1"
def clsTraceCoroInlined : String :=
  "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1"
def clsEventMetadataCloseable : String := "androidx/tracing/EventMetadataCloseable"
def clsTraceDriver : String := "androidx/tracing/wire/TraceDriver"
def clsFile : String := "java/io/File"

def initTracingJvmState (slots : List (Nat × TracingVal))
    (hp : TracingHeap := {}) (jh : Jvm.JvmHeap TracingExt := {}) : TracingState :=
  Jvm.initJvmState slots (.i32 0) hp jh

def toTraceDirectory? (jh : Jvm.JvmHeap TracingExt) : TracingVal → Option Tracing.Model.TraceDirectory
  | .ext (.extFile p) => some (.explicit p)
  | .heapRef addr =>
    match jh.readField? (.heapRef addr) "path" with
    | some (.str p) => some (.tmpDir p)
    | _ => none
  | _ => none

def toTraceContext? : TracingVal → Option Tracing.Model.TraceContext
  | .ext (.customContext id) => some (.custom id)
  | .ext .ioDispatcher => some .ioDispatcher
  | _ => none

def tracingIsSubtypeOf (subCls supCls : String) : Bool :=
  match subCls, supCls with
  | "androidx/tracing/wire/TraceDriver", "androidx/tracing/AbstractTraceDriver"
  | "androidx/tracing/wire/TraceSink", "androidx/tracing/AbstractTraceSink"
  | "com/alexvanyo/composelife/tracing/TracerKt$instant$1", "kotlin/jvm/functions/Function1"
  | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$1",
      "kotlin/coroutines/jvm/internal/ContinuationImpl"
  | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1",
      "kotlin/coroutines/jvm/internal/SuspendLambda"
  | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1",
      "kotlin/coroutines/Continuation"
  | "com/alexvanyo/composelife/tracing/Tracer_desktopKt$traceCoroutine$$inlined$traceCoroutine$default$1",
      "kotlin/jvm/functions/Function2"
  | "java/lang/IllegalStateException", "java/lang/RuntimeException"
  | "java/lang/IllegalStateException", "java/lang/Exception"
  | "java/lang/IllegalStateException", "java/lang/Throwable"
  | "kotlin/KotlinNothingValueException", "java/lang/RuntimeException"
  | "kotlin/KotlinNothingValueException", "java/lang/Exception"
  | "kotlin/KotlinNothingValueException", "java/lang/Throwable" => true
  | _, _ => Jvm.defaultIsSubtypeOf subCls supCls

def tracingCheckInstanceOf (cls : String) (v : TracingVal) : Bool :=
  Jvm.defaultCheckInstanceOf (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => true
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => true
    | "kotlin/coroutines/Continuation", .continuation _ => true
    | "kotlin/coroutines/CoroutineContext", .customContext _ => true
    | "kotlin/coroutines/CoroutineContext", .ioDispatcher => true
    | "kotlin/coroutines/CoroutineContext", .contextElement _ => true
    | "kotlin/coroutines/CoroutineContext", .combinedContext _ _ => true
    | "kotlin/coroutines/CoroutineContext$Element", .contextElement _ => true
    | "androidx/tracing/AbstractTraceSink", .traceSink _ _ _ => true
    | "androidx/tracing/Tracer", .tracer _ => true
    | "androidx/tracing/PropagationToken", .propagationToken _ => true
    | "androidx/tracing/PropagationToken", .propagationUnsupportedToken => true
    | "androidx/tracing/EventMetadata", .eventMetadata _ => true
    | "java/lang/AutoCloseable", .autoCloseable _ => true
    | "java/lang/AutoCloseable", .emptyCloseable => true
    | "kotlin/jvm/functions/Function0", .blockFn0 _ => true
    | "kotlin/jvm/functions/Function1", .blockFn1 _ => true
    | "kotlin/jvm/functions/Function1", .metadataBlockFn _ => true
    | "java/lang/Throwable", .boomEx => true
    | "java/lang/Object", _ => true
    | _, _ => false) cls v

def tracingCheckCast (cls : String) (v : TracingVal) : Option TracingVal :=
  Jvm.defaultCheckCast (fun c ext =>
    match c, ext with
    | "kotlin/Unit", .unit => some (.ext ext)
    | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
    | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .customContext _ => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .ioDispatcher => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .contextElement _ => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext", .combinedContext _ _ => some (.ext ext)
    | "kotlin/coroutines/CoroutineContext$Element", .contextElement _ => some (.ext ext)
    | "androidx/tracing/AbstractTraceSink", .traceSink _ _ _ => some (.ext ext)
    | "androidx/tracing/Tracer", .tracer _ => some (.ext ext)
    | "androidx/tracing/PropagationToken", .propagationToken _ => some (.ext ext)
    | "androidx/tracing/PropagationToken", .propagationUnsupportedToken => some (.ext ext)
    | "androidx/tracing/EventMetadata", .eventMetadata _ => some (.ext ext)
    | "java/lang/AutoCloseable", .autoCloseable _ => some (.ext ext)
    | "java/lang/AutoCloseable", .emptyCloseable => some (.ext ext)
    | "kotlin/jvm/functions/Function0", .blockFn0 _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .blockFn1 _ => some (.ext ext)
    | "kotlin/jvm/functions/Function1", .metadataBlockFn _ => some (.ext ext)
    | "java/lang/Throwable", .boomEx => some (.ext ext)
    | "java/lang/Object", _ => some (.ext ext)
    | _, _ => none) cls v

def beqRefTracingExt : TracingExt → TracingExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, .unit | .unit, .coroutineSuspended => some false
  | .coroutineSuspended, .retVal _ | .retVal _, .coroutineSuspended => some false
  | .unit, .unit => some true
  | _, _ => none

def tracingExtDisjointFromHeap : TracingExt → Bool
  | .coroutineSuspended => true
  | _ => false

/-- 2-level `invokespecial` dispatcher for `:tracing` base hooks. -/
def tracingStepInvokeSpecial (st : TracingState) (cls method desc : String) :
    Sum (Option TracingState) (Option TracingVal) :=
  match cls with
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/lang/IllegalStateException" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str msg :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/lang/IllegalStateException" _) =>
        let jh' := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/KotlinNothingValueException" =>
    match method, desc, st.stack with
    | "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "kotlin/KotlinNothingValueException" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "java/io/File" =>
    match method, desc, st.stack with
    | "<init>", "(Ljava/lang/String;)V", .str path :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "java/io/File" _) =>
        let jh' := st.jvmHeap.writeField addr "path" (.str path)
        let hp' := { st.heap with fileCreated := some (addr, path) }
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/wire/TraceDriver" =>
    match method, desc, st.stack with
    | "<init>",
        "(Landroidx/tracing/AbstractTraceSink;Lkotlin/jvm/functions/Function1;Lkotlin/jvm/functions/Function1;ILkotlin/jvm/internal/DefaultConstructorMarker;)V",
        _mk :: .i32 mask :: _f2 :: _f1 :: .ext (.traceSink dir seqId ctx) :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/tracing/wire/TraceDriver" _) =>
        let hp' := { st.heap with traceDriverInit := some (addr, dir, seqId, ctx, mask) }
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadataCloseable" =>
    match method, desc, st.stack with
    | "<init>",
        "(Landroidx/tracing/EventMetadata;Ljava/lang/AutoCloseable;Landroidx/tracing/PropagationToken;)V",
        tok :: clo :: md :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "androidx/tracing/EventMetadataCloseable" _) =>
        let jh' := st.jvmHeap.setFast addr (.instance clsEventMetadataCloseable
          [("metadata", md), ("closeable", clo), ("propagationToken", tok)])
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/ContinuationImpl" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if tracingIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          let jh1 := st.jvmHeap.writeField addr "label" (.i32 0)
          let jh2 := jh1.writeField addr "result" .null
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
    match method, desc, st.stack with
    | "<init>", "(ILkotlin/coroutines/Continuation;)V", cont :: .i32 arity :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if tracingIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" then
          let jh' := st.jvmHeap.writeField addr "label" (.i32 0)
          let hp' := { st.heap with lastSuspendLambdaInit := some (arity, cont) }
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh', heap := hp' })
        else .inr none
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokestatic` dispatcher for `:tracing` base hooks. -/
def tracingStepInvokeStatic (st : TracingState) (cls method desc : String) :
    Sum (Option TracingState) (Option TracingVal) :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
  | some res => res
  | none =>
    match cls with
    | "kotlin/jvm/internal/InlineMarker" =>
      match method, desc, st.stack with
      | "finallyStart", "(I)V", _ :: rest
      | "finallyEnd", "(I)V", _ :: rest
      | "mark", "(I)V", _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _, _ => .inr none
    | "java/lang/System" =>
      match method, desc, st.stack with
      | "getProperty", "(Ljava/lang/String;)Ljava/lang/String;", .str "java.io.tmpdir" :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .str st.heap.tmpDir :: rest })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/Dispatchers" =>
      match method, desc, st.stack with
      | "getIO", "()Lkotlinx/coroutines/CoroutineDispatcher;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .ioDispatcher :: rest })
      | _, _, _ => .inr none
    | "androidx/tracing/wire/TraceSinks" =>
      match method, desc, st.stack with
      | "TraceSink",
          "(Ljava/io/File;ILkotlin/coroutines/CoroutineContext;)Landroidx/tracing/wire/TraceSink;",
          ctx :: .i32 seqId :: dir :: rest =>
        match toTraceDirectory? st.jvmHeap dir, toTraceContext? ctx with
        | some dirRef, some ctxRef =>
          .inl (some { st with pc := st.pc + 1, stack := .ext (.traceSink dirRef seqId ctxRef) :: rest })
        | _, _ => .inr none
      | _, _, _ => .inr none
    | "kotlin/collections/CollectionsKt" =>
      match method, desc, st.stack with
      | "emptyList", "()Ljava/util/List;", rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flowIdList []) :: rest })
      | _, _, _ => .inr none
    | "androidx/tracing/EventMetadataCloseableKt" =>
      match method, desc, st.stack with
      | "getEmptyEventMetadataCloseable", "()Landroidx/tracing/EventMetadataCloseable;", rest =>
        let (addr, jh') := st.jvmHeap.allocFast (.instance clsEventMetadataCloseable
          [("metadata", .ext (.eventMetadata 0)),
           ("closeable", .ext .emptyCloseable),
           ("propagationToken", .ext .propagationUnsupportedToken)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh' })
      | _, _, _ => .inr none
    | "kotlinx/coroutines/BuildersKt" =>
      match method, desc, st.stack with
      | "withContext",
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          _cont :: _fn :: _ctx :: rest =>
        let hp' := { st.heap with contextPropagated := true, blockInvoked := true }
        let ret : TracingVal :=
          if st.heap.withContextSuspends then .ext .coroutineSuspended else .ext (.retVal 1)
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
      | _, _, _ => .inr none
    | "androidx/tracing/Throwables" =>
      match method, desc, st.stack with
      | "recordExceptionAndThrow",
          "(Landroidx/tracing/Tracer;Ljava/lang/String;Ljava/lang/String;Ljava/lang/Throwable;)Ljava/lang/Void;",
          _ex :: .str exName :: _cat :: .ext (.tracer _) :: rest =>
        let hp' := { st.heap with exceptionRecorded := some exName }
        .inl (some { st with pc := st.pc + 1, stack := .null :: rest, heap := hp' })
      | _, _, _ => .inr none
    | _ => .inr none

/-- 2-level `invokevirtual` dispatcher for `:tracing` base hooks. -/
def tracingStepInvokeVirtual (st : TracingState) (cls method desc : String) :
    Sum (Option TracingState) (Option TracingVal) :=
  match cls with
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", "(Ljava/lang/String;)Z", .str _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.categoryEnabled then 1 else 0) :: rest })
    | "writeInstant",
        "(Ljava/lang/String;Ljava/lang/String;Landroidx/tracing/PropagationToken;)Landroidx/tracing/EventMetadataCloseable;",
        tok :: .str _ :: .str _ :: .ext (.tracer _) :: rest =>
      let (addr, jh') := st.jvmHeap.allocFast (.instance clsEventMetadataCloseable
        [("metadata", .ext (.eventMetadata 1)),
         ("closeable", .ext (.autoCloseable 1)),
         ("propagationToken", tok)])
      let hp' := { st.heap with sectionOpened := true }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh', heap := hp' })
    | "beginSectionWithMetadata",
        "(Ljava/lang/String;Ljava/lang/String;Landroidx/tracing/PropagationToken;Z)Landroidx/tracing/EventMetadataCloseable;",
        _isRoot :: _tok :: .str _ :: .str _ :: .ext (.tracer _) :: rest =>
      let (addr, jh') := st.jvmHeap.allocFast (.instance clsEventMetadataCloseable
        [("metadata", .ext (.eventMetadata 1)),
         ("closeable", .ext (.autoCloseable 1)),
         ("propagationToken", .ext (.propagationToken 1))])
      let hp' := { st.heap with sectionOpened := true }
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh', heap := hp' })
    | "beginCoroutineSectionWithMetadata",
        "(Ljava/lang/String;Ljava/lang/String;Landroidx/tracing/PropagationToken;ZLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _isRoot :: _tok :: .str _ :: .str _ :: .ext (.tracer _) :: rest =>
      if st.heap.beginCoroSuspends then
        .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
      else
        let (addr, jh') := st.jvmHeap.allocFast (.instance clsEventMetadataCloseable
          [("metadata", .ext (.eventMetadata 1)),
           ("closeable", .ext (.autoCloseable 1)),
           ("propagationToken", .ext (.propagationToken 1))])
        let hp' := { st.heap with sectionOpened := true }
        .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest, jvmHeap := jh', heap := hp' })
    | "tokenForManualPropagation", "(Ljava/util/List;)Landroidx/tracing/PropagationToken;",
        .ext (.flowIdList ids) :: .ext (.tracer _) :: rest =>
      let hp' := { st.heap with lastManualPropIds := some ids }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.propagationToken ids.length) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, desc, st.stack with
    | "dispatchToTraceSink", "()V", .ext (.eventMetadata _) :: rest =>
      let hp' := { st.heap with metadataDispatched := true }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | _ => .inr none

/-- 2-level `invokeinterface` dispatcher for `:tracing` base hooks. -/
def tracingStepInvokeInterface (st : TracingState) (cls method desc : String) :
    Sum (Option TracingState) (Option TracingVal) :=
  match cls with
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", "()V", .ext (.autoCloseable _) :: rest
    | "close", "()V", .ext .emptyCloseable :: rest =>
      let hp' := { st.heap with closeableClosed := true }
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function0" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/Object;", .ext (.blockFn0 retId) :: rest =>
      let hp' := { st.heap with blockInvoked := true }
      .inl (some { st with pc := st.pc + 1, stack := .ext (.retVal retId) :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "kotlin/jvm/functions/Function1" =>
    match method, desc, st.stack with
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        .ext (.eventMetadata _) :: .ext (.metadataBlockFn _) :: rest =>
      let hp' := { st.heap with metadataBlockInvoked := true }
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest, heap := hp' })
    | "invoke", "(Ljava/lang/Object;)Ljava/lang/Object;",
        _cont :: .ext (.blockFn1 retId) :: rest =>
      let hp' := { st.heap with blockInvoked := true }
      let ret : TracingVal :=
        if st.heap.blockSuspends then .ext .coroutineSuspended else .ext (.retVal retId)
      .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
    | _, _, _ => .inr none
  | "androidx/tracing/PropagationToken" =>
    match method, desc, st.stack with
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext (.propagationToken id) :: rest =>
      let elemVal : TracingVal :=
        if st.heap.hasContextElement then .ext (.contextElement id) else .null
      .inl (some { st with pc := st.pc + 1, stack := elemVal :: rest })
    | "contextElementOrNull", "()Lkotlin/coroutines/CoroutineContext$Element;",
        .ext .propagationUnsupportedToken :: rest =>
      let elemVal : TracingVal :=
        if st.heap.hasContextElement then .ext (.contextElement 0) else .null
      .inl (some { st with pc := st.pc + 1, stack := elemVal :: rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/Continuation" =>
    match method, desc, st.stack with
    | "getContext", "()Lkotlin/coroutines/CoroutineContext;", _cont :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.customContext 0) :: rest })
    | _, _, _ => .inr none
  | "kotlin/coroutines/CoroutineContext" =>
    match method, desc, st.stack with
    | "plus", "(Lkotlin/coroutines/CoroutineContext;)Lkotlin/coroutines/CoroutineContext;",
        .ext (.contextElement eid) :: .ext (.customContext cid) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.combinedContext cid eid) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

/-- Non-recursive base hooks for `:tracing` leaf operations. -/
def tracingBaseHooks : Jvm.JvmHooks TracingExt TracingHeap where
  isSubtypeOf := tracingIsSubtypeOf
  checkInstanceOf := tracingCheckInstanceOf
  checkCast := tracingCheckCast
  beqRefExt := beqRefTracingExt
  extDisjointFromHeap := tracingExtDisjointFromHeap
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unit)
    | "androidx/tracing/EmptyCloseable", "INSTANCE" => some (.ext .emptyCloseable)
    | "androidx/tracing/PropagationUnsupportedToken", "INSTANCE" =>
      some (.ext .propagationUnsupportedToken)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial := tracingStepInvokeSpecial
  stepInvokeStatic := tracingStepInvokeStatic
  stepInvokeVirtual := tracingStepInvokeVirtual
  stepInvokeInterface := tracingStepInvokeInterface

end Tracing.JvmVerification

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

import Jvm.Proofs
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode
import ComposeLife.DesktopApp.Model

namespace DesktopApp.KotlinJvmVerification

open DesktopApp.KotlinJvmBytecode
open ComposeLife.DesktopApp.Model

set_option maxRecDepth 4096

/-! ### Domain Extension, State, and Fast JVM Hooks for `:desktop-app` Helper Classes -/

def dmhClsAppUpdOuter : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1"

def dmhClsAppUpdInner : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1"

private def dmhClsAppUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1$1$1"

def dmhClsUiUpdOuter : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1"

def dmhClsUiUpdInner : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1$1"

private def dmhClsUiUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1$1$1$1"

def dmhClsAppGraphDispose : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$_get_lambda__1161379260_$lambda$0$1$0$$inlined$onDispose$1"

def dmhClsUiGraphDispose : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$_get_lambda__1161379260_$lambda$0$5$1$0$1$0$$inlined$onDispose$1"

inductive DmhFileRef where
  | heapFile (addr : Nat)
  | extFile (path : String)

inductive DmhCtxRef where
  | ioDispatcher
  | custom (id : Nat)

inductive DmhExt where
  | coroSuspended
  | coroCompleted
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | updatablesSet (ids : List Nat)
  | updatableIter
  | updatable (id : Nat)
  | appLauncher
  | uiLauncher
  | job
  | appGraph (id : Nat)
  | uiGraph (id : Nat)
  | extFile (path : String)
  | customContext (id : Nat)
  | ioDispatcher
  | traceSink (dir : DmhFileRef) (seqId : UInt32) (ctx : DmhCtxRef)
  | traceDriverResult (dir : DmhFileRef) (ctx : DmhCtxRef)

abbrev DmhVal := Jvm.JvmVal DmhExt

structure DmhHeap where
  host : DesktopHostState := initialDesktopHostState
  suspendSupervisorScope : Bool := false
  iterRemaining : List Nat := []
  lastLauncherUpdatable : Option Nat := none
  launchedUpdatables : List (Nat × Nat × UInt32) := []
  lastSuspendLambdaInit : Option (UInt32 × DmhVal) := none
  supervisorScopeCalled : Option (DmhVal × DmhVal) := none
  lastCreateCalled : Option (String × DmhVal × DmhVal) := none
  lastInvokeSuspendCalled : Option (String × Nat × DmhVal) := none
  lastInvokeCalled : Option (String × Nat × DmhVal × DmhVal) := none
  closedAppGraphId : Option Nat := none
  closedUiGraphId : Option Nat := none
  tmpDir : String := "/tmp"
  fileCreated : Option (Nat × String) := none
  traceDriverInit : Option (Nat × DmhFileRef × UInt32 × DmhCtxRef × UInt32) := none
  createTraceDriverCalled : Option (DmhFileRef × DmhCtxRef) := none
  deriving Inhabited

abbrev DmhState := Jvm.JvmState DmhExt DmhHeap

def dmhInit (locals : List (Nat × DmhVal))
    (jh : Jvm.JvmHeap DmhExt := {})
    (hp : DmhHeap := {}) : DmhState :=
  Jvm.initJvmState locals .null hp jh

private def dmhBeqRefExt : DmhExt → DmhExt → Option Bool
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | _, _ => none

private def dmhExtDisjointFromHeap : DmhExt → Bool
  | .coroSuspended => true
  | _ => false

private def dmhIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "kotlin/jvm/functions/Function2" =>
    sub == dmhClsAppUpdOuter || sub == dmhClsAppUpdInner || sub == dmhClsAppUpdLauncher ||
    sub == dmhClsUiUpdOuter || sub == dmhClsUiUpdInner || sub == dmhClsUiUpdLauncher
  | "kotlin/coroutines/Continuation" =>
    sub == dmhClsAppUpdOuter || sub == dmhClsAppUpdInner ||
    sub == dmhClsUiUpdOuter || sub == dmhClsUiUpdInner
  | "androidx/tracing/AbstractTraceDriver" =>
    sub == "androidx/tracing/wire/TraceDriver"
  | "java/lang/Throwable" =>
    sub == "java/lang/IllegalStateException"
  | _ => sub == sup

private def dmhExtCheckCast (cls : String) (ext : DmhExt) : Option DmhVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
  | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
  | "java/lang/Iterable", .updatablesSet _ => some (.ext ext)
  | "com/alexvanyo/composelife/updatable/Updatable", .updatable _ => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .appLauncher => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .uiLauncher => some (.ext ext)
  | "androidx/tracing/AbstractTraceSink", .traceSink _ _ _ => some (.ext ext)
  | "kotlin/coroutines/CoroutineContext", .ioDispatcher => some (.ext ext)
  | "kotlin/coroutines/CoroutineContext", .customContext _ => some (.ext ext)
  | _, _ => none

private def dmhResolveStatic (_st : DmhState) (cls field _desc : String) : Option DmhVal :=
  match field, cls with
  | "INSTANCE", "kotlin/Unit" => some .unit
  | _, _ => none

private def dmhToFileRef? : DmhVal → Option DmhFileRef
  | .heapRef addr => some (.heapFile addr)
  | .ext (.extFile path) => some (.extFile path)
  | _ => none

private def dmhToCtxRef? : DmhVal → Option DmhCtxRef
  | .ext .ioDispatcher => some .ioDispatcher
  | .ext (.customContext id) => some (.custom id)
  | _ => none

private def dmhStepNewClass (st : DmhState) (cls : String) : Option DmhState ⊕ Option DmhVal :=
  if cls == dmhClsAppUpdLauncher then
    .inl (some { st with pc := st.pc + 1, stack := .ext .appLauncher :: st.stack })
  else if cls == dmhClsUiUpdLauncher then
    .inl (some { st with pc := st.pc + 1, stack := .ext .uiLauncher :: st.stack })
  else
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def dmhStepInvokeSpecial (st : DmhState) (cls method _desc : String) :
    Option DmhState ⊕ Option DmhVal :=
  match method with
  | "<init>" =>
    match cls, st.stack with
    | "java/lang/Object", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SuspendLambda",
      cont :: .i32 arity :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "label" (.i32 0)
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with lastSuspendLambdaInit := some (arity, cont) } })
    | "androidx/tracing/wire/TraceDriver",
      _ :: .i32 mask :: _ :: _ :: .ext (.traceSink dirRef seqId ctxRef) :: .heapRef selfAddr :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with traceDriverInit := some (selfAddr, dirRef, seqId, ctxRef, mask) } })
    | "java/io/File", .str path :: .heapRef selfAddr :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with fileCreated := some (selfAddr, path) } })
    | _, args =>
      if cls == dmhClsAppUpdOuter || cls == dmhClsAppUpdInner then
        match args with
        | cont :: upds :: .heapRef selfAddr :: rest =>
          let jh1 := st.jvmHeap.writeField selfAddr "$appUpdatables" upds
          let jh2 := jh1.writeField selfAddr "label" (.i32 0)
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh2
            heap := { st.heap with lastSuspendLambdaInit := some (2, cont) } })
        | _ => .inr none
      else if cls == dmhClsUiUpdOuter || cls == dmhClsUiUpdInner then
        match args with
        | cont :: upds :: .heapRef selfAddr :: rest =>
          let jh1 := st.jvmHeap.writeField selfAddr "$uiUpdatables" upds
          let jh2 := jh1.writeField selfAddr "label" (.i32 0)
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh2
            heap := { st.heap with lastSuspendLambdaInit := some (2, cont) } })
        | _ => .inr none
      else if cls == dmhClsAppUpdLauncher then
        match args with
        | _ :: .ext (.updatable uid) :: .ext .appLauncher :: rest =>
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastLauncherUpdatable := some uid } })
        | _ => .inr none
      else if cls == dmhClsUiUpdLauncher then
        match args with
        | _ :: .ext (.updatable uid) :: .ext .uiLauncher :: rest =>
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            heap := { st.heap with lastLauncherUpdatable := some uid } })
        | _ => .inr none
      else
        .inr none
  | _ => .inr none

private def dmhStepInvokeStatic (st : DmhState) (_cls method _desc : String) :
    Option DmhState ⊕ Option DmhVal :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroSuspended) with
  | some res => res
  | none =>
    match method, st.stack with
    | "checkNotNullParameter", _ :: .null :: _ => .inl none
    | "checkNotNullParameter", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "supervisorScope", cont :: block :: rest =>
      let ret : DmhVal :=
        if st.heap.suspendSupervisorScope then .ext .coroSuspended else .ext .coroCompleted
      .inl (some { st with
        pc := st.pc + 1
        stack := ret :: rest
        heap := { st.heap with supervisorScopeCalled := some (block, cont) } })
    | "launch$default", _ :: .i32 mask :: .ext .appLauncher :: _ :: _ :: .ext (.coroutineScope scopeId) :: rest
    | "launch$default", _ :: .i32 mask :: .ext .uiLauncher :: _ :: _ :: .ext (.coroutineScope scopeId) :: rest =>
      match st.heap.lastLauncherUpdatable with
      | some uid =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .job :: rest
          heap := { st.heap with
            launchedUpdatables := st.heap.launchedUpdatables ++ [(scopeId, uid, mask)] } })
      | none => .inl none
    | "TraceSink", ctx :: .i32 seqId :: dir :: rest =>
      match dmhToFileRef? dir, dmhToCtxRef? ctx with
      | some dirRef, some ctxRef =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.traceSink dirRef seqId ctxRef) :: rest })
      | _, _ => .inl none
    | "getProperty", .str "java.io.tmpdir" :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .str st.heap.tmpDir :: rest })
    | "getIO", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .ioDispatcher :: rest })
    | "createTraceDriver", ctx :: dir :: rest =>
      match dmhToFileRef? dir, dmhToCtxRef? ctx with
      | some dirRef, some ctxRef =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.traceDriverResult dirRef ctxRef) :: rest
          heap := { st.heap with createTraceDriverCalled := some (dirRef, ctxRef) } })
      | _, _ => .inl none
    | _, _ => .inr none

private def dmhStepInvokeVirtual (st : DmhState) (cls method _desc : String) :
    Option DmhState ⊕ Option DmhVal :=
  match method, st.stack with
  | "create", cont :: arg :: .heapRef selfAddr :: rest =>
    let fields : List (String × DmhVal) :=
      if cls == dmhClsAppUpdOuter then
        match st.jvmHeap.readField? (.heapRef selfAddr) "$appUpdatables" with
        | some u => [("$appUpdatables", u), ("label", .i32 0)]
        | none => [("label", .i32 0)]
      else if cls == dmhClsAppUpdInner then
        match st.jvmHeap.readField? (.heapRef selfAddr) "$appUpdatables" with
        | some u => [("$appUpdatables", u), ("L$0", arg), ("label", .i32 0)]
        | none => [("L$0", arg), ("label", .i32 0)]
      else if cls == dmhClsUiUpdOuter then
        match st.jvmHeap.readField? (.heapRef selfAddr) "$uiUpdatables" with
        | some u => [("$uiUpdatables", u), ("label", .i32 0)]
        | none => [("label", .i32 0)]
      else if cls == dmhClsUiUpdInner then
        match st.jvmHeap.readField? (.heapRef selfAddr) "$uiUpdatables" with
        | some u => [("$uiUpdatables", u), ("L$0", arg), ("label", .i32 0)]
        | none => [("L$0", arg), ("label", .i32 0)]
      else []
    let (newAddr, jh') := st.jvmHeap.allocFast (.instance cls fields)
    .inl (some { st with
      pc := st.pc + 1
      stack := .heapRef newAddr :: rest
      jvmHeap := jh'
      heap := { st.heap with lastCreateCalled := some (cls, arg, cont) } })
  | "invokeSuspend", arg :: .heapRef selfAddr :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .unit :: rest
      heap := { st.heap with lastInvokeSuspendCalled := some (cls, selfAddr, arg) } })
  | "invoke", cont :: scope :: .heapRef selfAddr :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .unit :: rest
      heap := { st.heap with lastInvokeCalled := some (cls, selfAddr, scope, cont) } })
  | _, _ => .inr none

private def dmhStepInvokeInterface (st : DmhState) (_cls method _desc : String) :
    Option DmhState ⊕ Option DmhVal :=
  match method, st.stack with
  | "iterator", .ext (.updatablesSet upds) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext .updatableIter :: rest
      heap := { st.heap with iterRemaining := upds } })
  | "hasNext", .ext .updatableIter :: rest =>
    let has := match st.heap.iterRemaining with | [] => false | _ :: _ => true
    .inl (some { st with pc := st.pc + 1, stack := .bool has :: rest })
  | "next", .ext .updatableIter :: rest =>
    match st.heap.iterRemaining with
    | u :: us =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.updatable u) :: rest
        heap := { st.heap with iterRemaining := us } })
    | [] => .inl none
  | "close", .ext (.appGraph id) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with
        host := { st.heap.host with appGraphClosed := true }
        closedAppGraphId := some id } })
  | "close", .ext (.uiGraph id) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with
        host := { st.heap.host with uiGraphClosed := true }
        closedUiGraphId := some id } })
  | _, _ => .inr none

def dmhHooks : Jvm.JvmHooks DmhExt DmhHeap where
  beqRefExt := dmhBeqRefExt
  extDisjointFromHeap := dmhExtDisjointFromHeap
  stepNewClass := dmhStepNewClass
  checkCast := Jvm.defaultCheckCast dmhExtCheckCast
  isSubtypeOf := dmhIsSubtypeOf
  resolveStatic := dmhResolveStatic
  stepInvokeSpecial := dmhStepInvokeSpecial
  stepInvokeStatic := dmhStepInvokeStatic
  stepInvokeVirtual := dmhStepInvokeVirtual
  stepInvokeInterface := dmhStepInvokeInterface

local instance : Jvm.HasDefaultIsZero dmhHooks := ⟨rfl⟩

/-! ### 1. `appUpdatables` Outer SuspendLambda (`lambda$-1161379260$1$2$1`, 5 methods) -/

/-- `appUpdatables` outer `SuspendLambda.<init>` stores `$appUpdatables` and initializes `SuspendLambda(2, cont)`. -/
theorem appUpdatablesOuter_init_equiv (upds : List Nat) (contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsAppUpdOuter [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.updatablesSet upds)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$appUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `appUpdatables` outer `SuspendLambda.invokeSuspend` from `label = 0` constructs the inner
    `supervisorScope` lambda capturing `$appUpdatables`, advances `label` to `1`, and delegates
    to `SupervisorKt.supervisorScope` (returning `COROUTINE_SUSPENDED` or `Unit`). -/
theorem appUpdatablesOuter_invokeSuspend_label0_equiv (upds : List Nat) (susp : Bool) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdOuter [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    let hp0 : DmhHeap := { suspendSupervisorScope := susp }
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 40
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0 hp0) =
        some (if susp then .ext .coroSuspended else .unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$appUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.heap.supervisorScopeCalled = some (.heapRef 1, .heapRef 0) := by
  cases susp <;> jvm_prove

/-- `appUpdatables` outer `SuspendLambda.invokeSuspend` from `label = 1` resumes after
    `supervisorScope`, checks `ResultKt.throwOnFailure`, and returns `Unit.INSTANCE`. -/
theorem appUpdatablesOuter_invokeSuspend_label1_equiv (upds : List Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdOuter [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.unit, endSt) := by
  jvm_prove

/-- `appUpdatables` outer `SuspendLambda.create` clones `$appUpdatables` into a fresh `Continuation`. -/
theorem appUpdatablesOuter_create_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdOuter [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_create_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$appUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `appUpdatables` outer `SuspendLambda.invoke(CoroutineScope, Continuation)` creates a fresh
    coroutine instance and starts it via `invokeSuspend(Unit.INSTANCE)`. -/
theorem appUpdatablesOuter_invoke_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdOuter [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastCreateCalled =
        some (dmhClsAppUpdOuter, .ext (.coroutineScope scopeId), .ext (.continuation contId)) ∧
      endSt.heap.lastInvokeSuspendCalled = some (dmhClsAppUpdOuter, 1, .unit) := by
  jvm_prove

/-- Bridge `Function2.invoke(Object, Object)` on `appUpdatables` outer `SuspendLambda` casts to
    `(CoroutineScope, Continuation)` and delegates to typed `invoke`. -/
theorem appUpdatablesOuter_invoke_1_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdOuter [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastInvokeCalled =
        some (dmhClsAppUpdOuter, 0, .ext (.coroutineScope scopeId), .ext (.continuation contId)) := by
  jvm_prove

/-! ### 2. `appUpdatables` Inner `supervisorScope` SuspendLambda (`lambda$-1161379260$1$2$1$1`, 5 methods) -/

/-- `appUpdatables` inner `SuspendLambda.<init>` stores `$appUpdatables` and initializes `SuspendLambda(2, cont)`. -/
theorem appUpdatablesInner_init_equiv (upds : List Nat) (contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsAppUpdInner [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.updatablesSet upds)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$appUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

private theorem dmhExistsFast {α : Type} {f pc : Nat} {prog instrs : List Jvm.JvmInstr}
    {st : DmhState} {v : DmhVal} {proj : DmhState → α} {expected : α}
    (h : (Jvm.runJvmResFast dmhHooks f prog pc instrs st).map (fun p => (p.1, proj p.2)) =
      some (v, expected)) :
    ∃ endSt, Jvm.runJvmResFast dmhHooks f prog pc instrs st = some (v, endSt) ∧
      proj endSt = expected := by
  cases hrun : Jvm.runJvmResFast dmhHooks f prog pc instrs st with
  | none => simp [hrun] at h
  | some p =>
    rcases p with ⟨rv, rs⟩
    simp only [hrun, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rs, by rw [h.1], h.2⟩

private def dmhInnerLoopLocals (scopeId : Nat) (l0 l1 l3 l4 l6 l7 l8 : DmhVal) : Nat → DmhVal
  | 0 => l0
  | 1 => l1
  | 2 => .ext (.coroutineScope scopeId)
  | 3 => l3
  | 4 => l4
  | 5 => .ext .updatableIter
  | 6 => l6
  | 7 => l7
  | 8 => l8
  | _ => .null

private theorem dmhInnerLoopLocals_entry (scopeId : Nat) (upds : List Nat) :
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 .unit)
      2 (.ext (.coroutineScope scopeId)))
      3 (.ext (.updatablesSet upds)))
      4 (.i32 0))
      5 (.ext .updatableIter) =
    dmhInnerLoopLocals scopeId (.heapRef 0) .unit (.ext (.updatablesSet upds)) (.i32 0)
      .null .null .null := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

private theorem dmhInnerLoopLocals_step (scopeId : Nat) (l0 l1 l3 l4 l6 l7 l8 v6 v7 v8 : DmhVal) :
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8) 6 v6) 7 v7) 8 v8 =
    dmhInnerLoopLocals scopeId l0 l1 l3 l4 v6 v7 v8 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

private theorem dmhAppUpdInner_loop (scopeId : Nat) (upds : List Nat)
    (l0 l1 l3 l4 l6 l7 l8 : DmhVal) (objs : Array (Jvm.HeapObj DmhExt))
    (lastUpd : Option Nat) (acc : List (Nat × Nat × UInt32)) :
    ∃ endSt,
      Jvm.runJvmResFast dmhHooks (26 * upds.length + 6)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := objs, statics := [] },
          heap := { ({} : DmhHeap) with
            iterRemaining := upds
            lastLauncherUpdatable := lastUpd
            launchedUpdatables := acc } } =
        some (.unit, endSt) ∧
      endSt.heap.launchedUpdatables =
        acc ++ upds.map (fun uid => (scopeId, uid, 3)) := by
  induction upds generalizing l6 l7 l8 lastUpd acc with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    apply dmhExistsFast (proj := fun st => st.heap.launchedUpdatables)
    jvm_rfl
  | cons u us ih =>
    have hfuel : 26 * (u :: us).length + 6 = (26 * us.length + 6) + 26 := by simp; omega
    rw [hfuel]
    have hstep :
        Jvm.runJvmResFast dmhHooks ((26 * us.length + 6) + 26)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
            jvmHeap := { objects := objs, statics := [] },
            heap := { ({} : DmhHeap) with
              iterRemaining := u :: us
              lastLauncherUpdatable := lastUpd
              launchedUpdatables := acc } } =
        Jvm.runJvmResFast dmhHooks (26 * us.length + 6)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8)
              6 (.ext (.updatable u))) 7 (.ext (.updatable u))) 8 (.i32 0),
            jvmHeap := { objects := objs, statics := [] },
            heap := { ({} : DmhHeap) with
              iterRemaining := us
              lastLauncherUpdatable := some u
              launchedUpdatables := acc ++ [(scopeId, u, 3)] } } := by
      jvm_rfl
    rw [hstep, dmhInnerLoopLocals_step]
    obtain ⟨endSt, hrun, hlaunch⟩ := ih
      (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0) (some u) (acc ++ [(scopeId, u, 3)])
    exact ⟨endSt, hrun, by simpa [List.append_assoc] using hlaunch⟩

/-- `appUpdatables` inner `SuspendLambda.invokeSuspend` iterates over every `Updatable` in
    `$appUpdatables` and launches each one on the `supervisorScope` `CoroutineScope` via
    `BuildersKt.launch$default` (preserving exact iteration order for any finite list). -/
theorem appUpdatablesInner_invokeSuspend_equiv (scopeId : Nat) (upds : List Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdInner
        [("$appUpdatables", .ext (.updatablesSet upds)),
         ("L$0", .ext (.coroutineScope scopeId)),
         ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks (26 * upds.length + 26)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.launchedUpdatables = upds.map (fun uid => (scopeId, uid, 3)) := by
  intro jh0
  have hfuel : 26 * upds.length + 26 = (26 * upds.length + 6) + 20 := by omega
  have hentry :
      Jvm.runJvmResFast dmhHooks ((26 * upds.length + 6) + 20)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
      Jvm.runJvmResFast dmhHooks (26 * upds.length + 6)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 .unit)
            2 (.ext (.coroutineScope scopeId)))
            3 (.ext (.updatablesSet upds)))
            4 (.i32 0))
            5 (.ext .updatableIter),
          jvmHeap := jh0,
          heap := { ({} : DmhHeap) with iterRemaining := upds } } := by
    dsimp only [dmhInit, Jvm.initJvmState, List.foldl]
    jvm_rfl
  obtain ⟨endSt, hloop, hlaunch⟩ := dmhAppUpdInner_loop scopeId upds
    (.heapRef 0) .unit (.ext (.updatablesSet upds)) (.i32 0) .null .null .null jh0.objects none []
  refine ⟨endSt, ?_, by simpa using hlaunch⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 (hpc := rfl)
  rw [hfuel, hentry, dmhInnerLoopLocals_entry]
  exact hloop

/-- `appUpdatables` inner `SuspendLambda.create` clones `$appUpdatables` and binds `L$0` to the
    receiver `CoroutineScope`. -/
theorem appUpdatablesInner_create_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdInner [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_create_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$appUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.coroutineScope scopeId)) := by
  jvm_prove

/-- `appUpdatables` inner `SuspendLambda.invoke(CoroutineScope, Continuation)` creates a bound
    coroutine instance and runs `invokeSuspend(Unit.INSTANCE)`. -/
theorem appUpdatablesInner_invoke_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdInner [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastCreateCalled =
        some (dmhClsAppUpdInner, .ext (.coroutineScope scopeId), .ext (.continuation contId)) ∧
      endSt.heap.lastInvokeSuspendCalled = some (dmhClsAppUpdInner, 1, .unit) := by
  jvm_prove

/-- Bridge `Function2.invoke(Object, Object)` on `appUpdatables` inner `SuspendLambda` casts to
    `(CoroutineScope, Continuation)` and delegates to typed `invoke`. -/
theorem appUpdatablesInner_invoke_1_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdInner [("$appUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastInvokeCalled =
        some (dmhClsAppUpdInner, 0, .ext (.coroutineScope scopeId), .ext (.continuation contId)) := by
  jvm_prove

/-! ### 3. `uiUpdatables` Outer SuspendLambda (`lambda$-1161379260$1$3$1$1$2$1`, 5 methods) -/

/-- `uiUpdatables` outer `SuspendLambda.<init>` stores `$uiUpdatables` and initializes `SuspendLambda(2, cont)`. -/
theorem uiUpdatablesOuter_init_equiv (upds : List Nat) (contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsUiUpdOuter [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.updatablesSet upds)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$uiUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `uiUpdatables` outer `SuspendLambda.invokeSuspend` from `label = 0` constructs the inner
    `supervisorScope` lambda capturing `$uiUpdatables`, advances `label` to `1`, and delegates
    to `SupervisorKt.supervisorScope` (returning `COROUTINE_SUSPENDED` or `Unit`). -/
theorem uiUpdatablesOuter_invokeSuspend_label0_equiv (upds : List Nat) (susp : Bool) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdOuter [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    let hp0 : DmhHeap := { suspendSupervisorScope := susp }
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 40
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0 hp0) =
        some (if susp then .ext .coroSuspended else .unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$uiUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.heap.supervisorScopeCalled = some (.heapRef 1, .heapRef 0) := by
  cases susp <;> jvm_prove

/-- `uiUpdatables` outer `SuspendLambda.invokeSuspend` from `label = 1` resumes after
    `supervisorScope`, checks `ResultKt.throwOnFailure`, and returns `Unit.INSTANCE`. -/
theorem uiUpdatablesOuter_invokeSuspend_label1_equiv (upds : List Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdOuter [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 1)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.unit, endSt) := by
  jvm_prove

/-- `uiUpdatables` outer `SuspendLambda.create` clones `$uiUpdatables` into a fresh `Continuation`. -/
theorem uiUpdatablesOuter_create_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdOuter [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_create_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$uiUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

/-- `uiUpdatables` outer `SuspendLambda.invoke(CoroutineScope, Continuation)` creates a fresh
    coroutine instance and starts it via `invokeSuspend(Unit.INSTANCE)`. -/
theorem uiUpdatablesOuter_invoke_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdOuter [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastCreateCalled =
        some (dmhClsUiUpdOuter, .ext (.coroutineScope scopeId), .ext (.continuation contId)) ∧
      endSt.heap.lastInvokeSuspendCalled = some (dmhClsUiUpdOuter, 1, .unit) := by
  jvm_prove

/-- Bridge `Function2.invoke(Object, Object)` on `uiUpdatables` outer `SuspendLambda` casts to
    `(CoroutineScope, Continuation)` and delegates to typed `invoke`. -/
theorem uiUpdatablesOuter_invoke_1_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdOuter [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastInvokeCalled =
        some (dmhClsUiUpdOuter, 0, .ext (.coroutineScope scopeId), .ext (.continuation contId)) := by
  jvm_prove

/-! ### 4. `uiUpdatables` Inner `supervisorScope` SuspendLambda (`lambda$-1161379260$1$3$1$1$2$1$1`, 5 methods) -/

/-- `uiUpdatables` inner `SuspendLambda.<init>` stores `$uiUpdatables` and initializes `SuspendLambda(2, cont)`. -/
theorem uiUpdatablesInner_init_equiv (upds : List Nat) (contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsUiUpdInner [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.updatablesSet upds)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$uiUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) ∧
      endSt.heap.lastSuspendLambdaInit = some (2, .ext (.continuation contId)) := by
  jvm_prove

private theorem dmhUiUpdInner_loop (scopeId : Nat) (upds : List Nat)
    (l0 l1 l3 l4 l6 l7 l8 : DmhVal) (objs : Array (Jvm.HeapObj DmhExt))
    (lastUpd : Option Nat) (acc : List (Nat × Nat × UInt32)) :
    ∃ endSt,
      Jvm.runJvmResFast dmhHooks (26 * upds.length + 6)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := objs, statics := [] },
          heap := { ({} : DmhHeap) with
            iterRemaining := upds
            lastLauncherUpdatable := lastUpd
            launchedUpdatables := acc } } =
        some (.unit, endSt) ∧
      endSt.heap.launchedUpdatables =
        acc ++ upds.map (fun uid => (scopeId, uid, 3)) := by
  induction upds generalizing l6 l7 l8 lastUpd acc with
  | nil =>
    simp only [List.map_nil, List.append_nil]
    apply dmhExistsFast (proj := fun st => st.heap.launchedUpdatables)
    jvm_rfl
  | cons u us ih =>
    have hfuel : 26 * (u :: us).length + 6 = (26 * us.length + 6) + 26 := by simp; omega
    rw [hfuel]
    have hstep :
        Jvm.runJvmResFast dmhHooks ((26 * us.length + 6) + 26)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
            jvmHeap := { objects := objs, statics := [] },
            heap := { ({} : DmhHeap) with
              iterRemaining := u :: us
              lastLauncherUpdatable := lastUpd
              launchedUpdatables := acc } } =
        Jvm.runJvmResFast dmhHooks (26 * us.length + 6)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (dmhInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8)
              6 (.ext (.updatable u))) 7 (.ext (.updatable u))) 8 (.i32 0),
            jvmHeap := { objects := objs, statics := [] },
            heap := { ({} : DmhHeap) with
              iterRemaining := us
              lastLauncherUpdatable := some u
              launchedUpdatables := acc ++ [(scopeId, u, 3)] } } := by
      jvm_rfl
    rw [hstep, dmhInnerLoopLocals_step]
    obtain ⟨endSt, hrun, hlaunch⟩ := ih
      (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0) (some u) (acc ++ [(scopeId, u, 3)])
    exact ⟨endSt, hrun, by simpa [List.append_assoc] using hlaunch⟩

/-- `uiUpdatables` inner `SuspendLambda.invokeSuspend` iterates over every `Updatable` in
    `$uiUpdatables` and launches each one on the `supervisorScope` `CoroutineScope` via
    `BuildersKt.launch$default` (preserving exact iteration order for any finite list). -/
theorem uiUpdatablesInner_invokeSuspend_equiv (scopeId : Nat) (upds : List Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdInner
        [("$uiUpdatables", .ext (.updatablesSet upds)),
         ("L$0", .ext (.coroutineScope scopeId)),
         ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks (26 * upds.length + 26)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.launchedUpdatables = upds.map (fun uid => (scopeId, uid, 3)) := by
  intro jh0
  have hfuel : 26 * upds.length + 26 = (26 * upds.length + 6) + 20 := by omega
  have hentry :
      Jvm.runJvmResFast dmhHooks ((26 * upds.length + 6) + 20)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        (dmhInit [(0, .heapRef 0), (1, .unit)] jh0) =
      Jvm.runJvmResFast dmhHooks (26 * upds.length + 6)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 0)) 1 .unit)
            2 (.ext (.coroutineScope scopeId)))
            3 (.ext (.updatablesSet upds)))
            4 (.i32 0))
            5 (.ext .updatableIter),
          jvmHeap := jh0,
          heap := { ({} : DmhHeap) with iterRemaining := upds } } := by
    dsimp only [dmhInit, Jvm.initJvmState, List.foldl]
    jvm_rfl
  obtain ⟨endSt, hloop, hlaunch⟩ := dmhUiUpdInner_loop scopeId upds
    (.heapRef 0) .unit (.ext (.updatablesSet upds)) (.i32 0) .null .null .null jh0.objects none []
  refine ⟨endSt, ?_, by simpa using hlaunch⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 (hpc := rfl)
  rw [hfuel, hentry, dmhInnerLoopLocals_entry]
  exact hloop

/-- `uiUpdatables` inner `SuspendLambda.create` clones `$uiUpdatables` and binds `L$0` to the
    receiver `CoroutineScope`. -/
theorem uiUpdatablesInner_create_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdInner [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_create_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$uiUpdatables" = some (.ext (.updatablesSet upds)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "L$0" = some (.ext (.coroutineScope scopeId)) := by
  jvm_prove

/-- `uiUpdatables` inner `SuspendLambda.invoke(CoroutineScope, Continuation)` creates a bound
    coroutine instance and runs `invokeSuspend(Unit.INSTANCE)`. -/
theorem uiUpdatablesInner_invoke_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdInner [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastCreateCalled =
        some (dmhClsUiUpdInner, .ext (.coroutineScope scopeId), .ext (.continuation contId)) ∧
      endSt.heap.lastInvokeSuspendCalled = some (dmhClsUiUpdInner, 1, .unit) := by
  jvm_prove

/-- Bridge `Function2.invoke(Object, Object)` on `uiUpdatables` inner `SuspendLambda` casts to
    `(CoroutineScope, Continuation)` and delegates to typed `invoke`. -/
theorem uiUpdatablesInner_invoke_1_equiv (upds : List Nat) (scopeId contId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdInner [("$uiUpdatables", .ext (.updatablesSet upds)), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation contId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.lastInvokeCalled =
        some (dmhClsUiUpdInner, 0, .ext (.coroutineScope scopeId), .ext (.continuation contId)) := by
  jvm_prove

/-! ### 5. Inlined `onDispose` `DisposableEffectResult` Implementations (4 methods) -/

/-- `DisposableEffect(applicationGraph)` inlined `onDispose.<init>` captures `$applicationGraph$inlined`. -/
theorem appGraphOnDispose_1_init_equiv (graphId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsAppGraphDispose [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_1_0__inlined_onDispose_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.appGraph graphId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$applicationGraph$inlined" =
        some (.ext (.appGraph graphId)) := by
  jvm_prove

/-- `DisposableEffect(applicationGraph)` inlined `onDispose.dispose` closes `DesktopApplicationGraph`,
    marking `host.appGraphClosed = true`. -/
theorem appGraphOnDispose_1_dispose_equiv (graphId : Nat) (h : DesktopHostState) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppGraphDispose [("$applicationGraph$inlined", .ext (.appGraph graphId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_1_0__inlined_onDispose_1_dispose_prog
        (dmhInit [(0, .heapRef 0)] jh0 { host := h }) =
        some (.unit, endSt) ∧
      endSt.heap.host = { h with appGraphClosed := true } ∧
      endSt.heap.closedAppGraphId = some graphId := by
  jvm_prove

/-- `DisposableEffect(uiGraph)` inlined `onDispose.<init>` captures `$uiGraph$inlined`. -/
theorem uiGraphOnDispose_1_init_equiv (graphId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast (.instance dmhClsUiGraphDispose [])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_1_0__inlined_onDispose_1_init_prog
        (dmhInit [(0, .heapRef 0), (1, .ext (.uiGraph graphId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$uiGraph$inlined" =
        some (.ext (.uiGraph graphId)) := by
  jvm_prove

/-- `DisposableEffect(uiGraph)` inlined `onDispose.dispose` closes `DesktopUiGraph`,
    marking `host.uiGraphClosed = true`. -/
theorem uiGraphOnDispose_1_dispose_equiv (graphId : Nat) (h : DesktopHostState) :
    let jh0 := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiGraphDispose [("$uiGraph$inlined", .ext (.uiGraph graphId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 15
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_1_0__inlined_onDispose_1_dispose_prog
        (dmhInit [(0, .heapRef 0)] jh0 { host := h }) =
        some (.unit, endSt) ∧
      endSt.heap.host = { h with uiGraphClosed := true } ∧
      endSt.heap.closedUiGraphId = some graphId := by
  jvm_prove

/-! ### 6. `CreateTraceDriver_desktopKt` (2 methods) -/

/-- `CreateTraceDriver_desktopKt.createTraceDriver(directory, coroutineContext)` validates non-null
    arguments, creates a `TraceSink(directory, sequenceId = 1, coroutineContext)`, and constructs a
    wire `TraceDriver` with default-argument mask `6` returned as `AbstractTraceDriver`. -/
theorem createTraceDriver_equiv (path : String) (ctxId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 30
        CreateTraceDriver_desktopKt_createTraceDriver_prog
        (dmhInit [(0, .ext (.extFile path)), (1, .ext (.customContext ctxId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.heap.traceDriverInit =
        some (0, .extFile path, 1, .custom ctxId, 6) := by
  jvm_prove

/-- `CreateTraceDriver_desktopKt.createTraceDriver$default` resolves default `File(java.io.tmpdir)`
    when `mask & 1 ≠ 0` and `Dispatchers.IO` when `mask & 2 ≠ 0`, then delegates to
    `createTraceDriver(directory, coroutineContext)`. -/
theorem createTraceDriver_default_equiv
    (customPath tmpPath : String) (customCtxId : Nat) (useDefaultDir useDefaultCtx : Bool) :
    let mask : UInt32 := (if useDefaultDir then 1 else 0) ||| (if useDefaultCtx then 2 else 0)
    let expectedDir : DmhFileRef := if useDefaultDir then .heapFile 0 else .extFile customPath
    let expectedCtx : DmhCtxRef := if useDefaultCtx then .ioDispatcher else .custom customCtxId
    let hp0 : DmhHeap := { tmpDir := tmpPath }
    ∃ endSt,
      Jvm.runJvmRes dmhHooks 35
        CreateTraceDriver_desktopKt_createTraceDriver_default_prog
        (dmhInit [(0, .ext (.extFile customPath)), (1, .ext (.customContext customCtxId)),
          (2, .i32 mask)] {} hp0) =
        some (.ext (.traceDriverResult expectedDir expectedCtx), endSt) ∧
      endSt.heap.fileCreated = (if useDefaultDir then some (0, tmpPath) else none) ∧
      endSt.heap.createTraceDriverCalled = some (expectedDir, expectedCtx) := by
  cases useDefaultDir <;> cases useDefaultCtx <;> jvm_prove

end DesktopApp.KotlinJvmVerification

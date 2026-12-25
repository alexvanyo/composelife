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
import KotlinJvmBytecode

namespace UiMobile.KotlinJvmVerification

open UiMobile.KotlinJvmBytecode

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ### Local JVM Semantics & Hooks for `EditableSliderKt` Lambdas and Coroutine Helpers -/

/-- Domain extension values for `EditableSliderKt` function references, coroutine body, and collector. -/
inductive EslExt where
  | unitObj
  | coroutineSuspended
  | editableSliderState (id : Nat)
  | comparableVal (v : Int)
  | focusState (isFocused : Bool)
  | stateDelegate (id : Nat)
  | sessionValueHolder (id : Nat)
  | sessionValue (v : Int)
  | continuation (id : Nat)
  | coroutineScope (id : Nat)
  | lambda0 (captured : Jvm.JvmVal EslExt)
  | flow (stage : Nat) (source : Jvm.JvmVal EslExt)
  deriving Inhabited

abbrev EslVal := Jvm.JvmVal EslExt

/-- Heap and oracle state for `EditableSliderKt` lambda and coroutine proofs. -/
structure EslHeap where
  sliderValueChanges : List (Nat × Int) := []
  focusChanges : List (Nat × Bool) := []
  stateToEditableSliderState : Nat → Nat := fun _ => 0
  transientValues : Nat → Option Int := fun _ => none
  holderSessionValue : Nat → Int := fun _ => 0
  setValueCalls : List (Nat × Int) := []
  collectSuspends : Bool := true
  collectedStages : List Nat := []

abbrev EslState := Jvm.JvmState EslExt EslHeap

def eslInitState (slots : List (Nat × EslVal))
    (hp : EslHeap := {}) (jh : Jvm.JvmHeap EslExt := {}) : EslState :=
  Jvm.initJvmState slots (.i32 0) hp jh

private def eslSliderRefCls : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$2$1"

private def eslFocusRefCls : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1"

private def eslCoroCls : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1"

private def eslCollectorCls : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1$2"

private def eslStateImplCls : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1"

private def eslEditableSliderStateIface : String :=
  "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState"

private def eslInvokeSuspendLambda0BsmArg : String :=
  "REF_invokeStatic com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1.invokeSuspend$lambda$0:(Landroidx/compose/runtime/State;)Ljava/lang/Comparable;"

private def eslBeqExt : EslExt → EslExt → Bool
  | .unitObj, .unitObj => true
  | .coroutineSuspended, .coroutineSuspended => true
  | .comparableVal a, .comparableVal b => a == b
  | _, _ => false

private def eslBeqRefExt : EslExt → EslExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .unitObj, .unitObj => some true
  | .coroutineSuspended, .unitObj | .unitObj, .coroutineSuspended => some false
  | _, _ => none

private def eslIsSubtypeOf (subCls supCls : String) : Bool :=
  subCls == supCls ||
  (subCls == eslSliderRefCls &&
   (supCls == "kotlin/jvm/internal/FunctionReferenceImpl" || supCls == "kotlin/jvm/functions/Function1")) ||
  (subCls == eslFocusRefCls &&
   (supCls == "kotlin/jvm/internal/FunctionReferenceImpl" || supCls == "kotlin/jvm/functions/Function1")) ||
  (subCls == eslCoroCls &&
   (supCls == "kotlin/coroutines/jvm/internal/SuspendLambda" ||
    supCls == "kotlin/coroutines/Continuation" ||
    supCls == "kotlin/jvm/functions/Function2")) ||
  (subCls == eslCollectorCls && supCls == "kotlinx/coroutines/flow/FlowCollector") ||
  (subCls == eslStateImplCls && supCls == eslEditableSliderStateIface) ||
  Jvm.defaultIsSubtypeOf subCls supCls

private def eslCheckInstanceOf (cls : String) (v : EslVal) : Bool :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState", .ext (.editableSliderState _) => true
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1",
      .ext (.editableSliderState _) => true
  | "java/lang/Comparable", .ext (.comparableVal _) => true
  | "androidx/compose/ui/focus/FocusState", .ext (.focusState _) => true
  | "androidx/compose/runtime/State", .ext (.stateDelegate _) => true
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.sessionValueHolder _) => true
  | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sessionValue _) => true
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => true
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => true
  | "kotlin/jvm/functions/Function0", .ext (.lambda0 _) => true
  | "kotlinx/coroutines/flow/Flow", .ext (.flow _ _) => true
  | "kotlin/Unit", .ext .unitObj => true
  | "java/lang/Object", .ext _ => true
  | _, _ => Jvm.defaultCheckInstanceOf (fun _ _ => false) cls v

private def eslCheckCast (cls : String) (v : EslVal) : Option EslVal :=
  match cls, v with
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState", .ext (.editableSliderState _) => some v
  | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1",
      .ext (.editableSliderState _) => some v
  | "java/lang/Comparable", .ext (.comparableVal _) => some v
  | "androidx/compose/ui/focus/FocusState", .ext (.focusState _) => some v
  | "androidx/compose/runtime/State", .ext (.stateDelegate _) => some v
  | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder", .ext (.sessionValueHolder _) => some v
  | "com/alexvanyo/composelife/sessionvalue/SessionValue", .ext (.sessionValue _) => some v
  | "kotlin/coroutines/Continuation", .ext (.continuation _) => some v
  | "kotlinx/coroutines/CoroutineScope", .ext (.coroutineScope _) => some v
  | "kotlin/jvm/functions/Function0", .ext (.lambda0 _) => some v
  | "kotlinx/coroutines/flow/Flow", .ext (.flow _ _) => some v
  | "kotlin/Unit", .ext .unitObj => some v
  | "java/lang/Object", .ext _ => some v
  | _, _ => Jvm.defaultCheckCast (fun _ _ => none) cls v

private def eslMkHooks
    (runInvokeVirtual : EslState → String → String → String →
      Option (Option EslState ⊕ Option EslVal) := fun _ _ _ _ => none)
    (runInvokeSpecial : EslState → String → String → String →
      Option (Option EslState ⊕ Option EslVal) := fun _ _ _ _ => none) :
    Jvm.JvmHooks EslExt EslHeap where
  beqExt := eslBeqExt
  beqRefExt := eslBeqRefExt
  isSubtypeOf := eslIsSubtypeOf
  iteZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => jump | some false => fall | none => none
  iteNonZero? v jump fall :=
    match v.asI32?.map (· == 0) with | some true => fall | some false => jump | none => none
  checkInstanceOf := eslCheckInstanceOf
  checkCast := eslCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeDynamic st bsmKind bsmArg desc :=
    match bsmKind, bsmArg, desc, st.stack with
    | "LambdaMetafactory", arg, "(Landroidx/compose/runtime/State;)Lkotlin/jvm/functions/Function0;",
        stateDel :: rest =>
      if arg == eslInvokeSuspendLambda0BsmArg then
        .inl (some { st with pc := st.pc + 1, stack := .ext (.lambda0 stateDel) :: rest })
      else .inr none
    | _, _, _, _ => .inr none
  stepInvokeSpecial st cls method desc :=
    match runInvokeSpecial st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "java/lang/Object", "<init>", "()V", .heapRef _ :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | "kotlin/jvm/internal/FunctionReferenceImpl", "<init>",
          "(ILjava/lang/Object;Ljava/lang/Class;Ljava/lang/String;Ljava/lang/String;I)V",
          .i32 flags :: .str sig :: .str name :: .classRef owner :: recv :: .i32 arity :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "receiver" recv
        let jh2 := jh1.writeField addr "arity" (.i32 arity)
        let jh3 := jh2.writeField addr "owner" (.classRef owner)
        let jh4 := jh3.writeField addr "name" (.str name)
        let jh5 := jh4.writeField addr "signature" (.str sig)
        let jh6 := jh5.writeField addr "flags" (.i32 flags)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh6 })
      | "kotlin/coroutines/jvm/internal/SuspendLambda", "<init>", "(ILkotlin/coroutines/Continuation;)V",
          cont :: .i32 arity :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "label" (.i32 0)
        let jh2 := jh1.writeField addr "arity" (.i32 arity)
        let jh3 := jh2.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh3 })
      | "java/lang/IllegalStateException", "<init>", "(Ljava/lang/String;)V",
          .str msg :: .heapRef addr :: rest =>
        let jh1 := st.jvmHeap.writeField addr "message" (.str msg)
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh1 })
      | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match runInvokeVirtual st cls method desc with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/sessionvalue/SessionValue", "getValue", "()Ljava/lang/Object;",
          .ext (.sessionValue v) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.comparableVal v) :: rest })
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1",
          "getTransientValue", "()Ljava/lang/Comparable;",
          .ext (.editableSliderState sid) :: rest =>
        let out : EslVal := match st.heap.transientValues sid with
          | some v => .ext (.comparableVal v)
          | none => .null
        .inl (some { st with pc := st.pc + 1, stack := out :: rest })
      | _, _, _, _ => .inr none
  stepInvokeInterface st cls method desc :=
    match cls, method, desc, st.stack with
    | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState",
        "onSliderValueChange", "(Ljava/lang/Comparable;)V",
        .ext (.comparableVal v) :: .ext (.editableSliderState sid) :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest,
        heap := { st.heap with sliderValueChanges := st.heap.sliderValueChanges ++ [(sid, v)] } })
    | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderState",
        "onTextFieldFocusChanged", "(Landroidx/compose/ui/focus/FocusState;)V",
        .ext (.focusState focused) :: .ext (.editableSliderState sid) :: rest =>
      .inl (some { st with
        pc := st.pc + 1, stack := rest,
        heap := { st.heap with focusChanges := st.heap.focusChanges ++ [(sid, focused)] } })
    | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder",
        "getSessionValue", "()Lcom/alexvanyo/composelife/sessionvalue/SessionValue;",
        .ext (.sessionValueHolder hid) :: rest =>
      let cur := st.heap.holderSessionValue hid
      .inl (some { st with pc := st.pc + 1, stack := .ext (.sessionValue cur) :: rest })
    | "kotlinx/coroutines/flow/Flow",
        "collect", "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _collector :: .ext (.flow stage _) :: rest =>
      let ret : EslVal := if st.heap.collectSuspends then .ext .coroutineSuspended else .ext .unitObj
      .inl (some { st with
        pc := st.pc + 1, stack := ret :: rest,
        heap := { st.heap with collectedStages := st.heap.collectedStages ++ [stage] } })
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
    | some r => r
    | none =>
      match cls, method, desc, st.stack with
      | "androidx/compose/runtime/SnapshotStateKt",
          "snapshotFlow", "(Lkotlin/jvm/functions/Function0;)Lkotlinx/coroutines/flow/Flow;",
          .ext (.lambda0 src) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flow 0 src) :: rest })
      | "kotlinx/coroutines/flow/FlowKt",
          "buffer$default", "(Lkotlinx/coroutines/flow/Flow;ILkotlinx/coroutines/channels/BufferOverflow;ILjava/lang/Object;)Lkotlinx/coroutines/flow/Flow;",
          .null :: .i32 2 :: .null :: .i32 4294967295 :: .ext (.flow 0 src) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flow 1 src) :: rest })
      | "kotlinx/coroutines/flow/FlowKt",
          "filterNotNull", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;",
          .ext (.flow 1 src) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.flow 2 src) :: rest })
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt",
          "access$rememberEditableSliderState$lambda$5",
          "(Landroidx/compose/runtime/State;)Lcom/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$editableSliderState$1$1;",
          .ext (.stateDelegate delId) :: rest =>
        let sid := st.heap.stateToEditableSliderState delId
        .inl (some { st with pc := st.pc + 1, stack := .ext (.editableSliderState sid) :: rest })
      | "com/alexvanyo/composelife/sessionvalue/SessionValueHolder",
          "setValue$default",
          "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Ljava/lang/Object;Lkotlin/uuid/Uuid;ILjava/lang/Object;)V",
          .null :: .i32 2 :: .null :: .ext (.comparableVal v) :: .ext (.sessionValueHolder hid) :: rest =>
        .inl (some { st with
          pc := st.pc + 1, stack := rest,
          heap := { st.heap with setValueCalls := st.heap.setValueCalls ++ [(hid, v)] } })
      | _, _, _, _ => .inr none

/-- Base hooks for leaf `EditableSliderKt` lambda and coroutine methods. -/
def eslBaseHooks : Jvm.JvmHooks EslExt EslHeap := eslMkHooks

/-- Level-1 compositional hooks executing lifted `$2$1.invoke`, `$3$1$1.invoke`,
    `$1$1.<init>`, `$1$1$2.<init>`, and `$1$1$2.emit`. -/
def eslHooks1 : Jvm.JvmHooks EslExt EslHeap :=
  eslMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$2$1",
          "invoke", "(Ljava/lang/Comparable;)V", arg :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, arg)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslBaseHooks 25 EditableSliderKt_EditableSlider_2_1_invoke_prog 0
            EditableSliderKt_EditableSlider_2_1_invoke_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$EditableSlider$3$1$1",
          "invoke", "(Landroidx/compose/ui/focus/FocusState;)V", arg :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, arg)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslBaseHooks 25 EditableSliderKt_EditableSlider_3_1_1_invoke_prog 0
            EditableSliderKt_EditableSlider_3_1_1_invoke_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1$2",
          "emit", "(Ljava/lang/Comparable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: val :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, val), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslBaseHooks 30 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)
    (runInvokeSpecial := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
          "<init>",
          "(Landroidx/compose/runtime/State;Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;Lkotlin/coroutines/Continuation;)V",
          cont :: holder :: del :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, del), (2, holder), (3, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslBaseHooks 25 EditableSliderKt_rememberEditableSliderState_1_1_init_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1$2",
          "<init>", "(Lcom/alexvanyo/composelife/sessionvalue/SessionValueHolder;)V",
          holder :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, holder)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslBaseHooks 20 EditableSliderKt_rememberEditableSliderState_1_1_2_init_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_2_init_prog subSt with
        | some (.unit, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-- Level-2 compositional hooks executing lifted `$1$1.create` and `$1$1.invokeSuspend`. -/
def eslHooks2 : Jvm.JvmHooks EslExt EslHeap :=
  eslMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
          "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
          cont :: obj :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslHooks1 30 EditableSliderKt_rememberEditableSliderState_1_1_create_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_create_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
          "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;",
          res :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, res)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslHooks1 60 EditableSliderKt_rememberEditableSliderState_1_1_invokeSuspend_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_invokeSuspend_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-- Level-3 compositional hooks executing lifted `$1$1.invoke(CoroutineScope, Continuation)`. -/
def eslHooks3 : Jvm.JvmHooks EslExt EslHeap :=
  eslMkHooks
    (runInvokeVirtual := fun st cls method desc =>
      match cls, method, desc, st.stack with
      | "com/alexvanyo/composelife/ui/mobile/component/EditableSliderKt$rememberEditableSliderState$1$1",
          "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
          cont :: scope :: recv :: rest =>
        let subSt := eslInitState [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap
        match Jvm.runJvmResFast eslHooks2 30 EditableSliderKt_rememberEditableSliderState_1_1_invoke_prog 0
            EditableSliderKt_rememberEditableSliderState_1_1_invoke_prog subSt with
        | some (ret, endSt) =>
          some (.inl (some { st with pc := st.pc + 1, stack := ret :: rest, jvmHeap := endSt.jvmHeap, heap := endSt.heap }))
        | _ => some (.inr none)
      | _, _, _, _ => none)

/-! ### 1. `EditableSliderKt$EditableSlider$2$1` (3 programs) -/

theorem editableSlider_2_1_init_equiv (sid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt := { objects := #[.instance eslSliderRefCls []] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_EditableSlider_2_1_init_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.editableSliderState sid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.editableSliderState sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "onSliderValueChange") := by
  jvm_prove

theorem editableSlider_2_1_invoke_equiv (sid : Nat) (v : Int) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslSliderRefCls [("receiver", .ext (.editableSliderState sid))]] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_EditableSlider_2_1_invoke_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal v))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.heap.sliderValueChanges = hp.sliderValueChanges ++ [(sid, v)] := by
  jvm_prove

theorem editableSlider_2_1_invoke_1_equiv (sid : Nat) (v : Int) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslSliderRefCls [("receiver", .ext (.editableSliderState sid))]] }
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 20 EditableSliderKt_EditableSlider_2_1_invoke_1_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal v))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.sliderValueChanges = hp.sliderValueChanges ++ [(sid, v)] := by
  jvm_prove

/-! ### 2. `EditableSliderKt$EditableSlider$3$1$1` (3 programs) -/

theorem editableSlider_3_1_1_init_equiv (sid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt := { objects := #[.instance eslFocusRefCls []] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_EditableSlider_3_1_1_init_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.editableSliderState sid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.editableSliderState sid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str "onTextFieldFocusChanged") := by
  jvm_prove

theorem editableSlider_3_1_1_invoke_equiv (sid : Nat) (focused : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslFocusRefCls [("receiver", .ext (.editableSliderState sid))]] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_EditableSlider_3_1_1_invoke_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.focusState focused))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.heap.focusChanges = hp.focusChanges ++ [(sid, focused)] := by
  jvm_prove

theorem editableSlider_3_1_1_invoke_1_equiv (sid : Nat) (focused : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslFocusRefCls [("receiver", .ext (.editableSliderState sid))]] }
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 20 EditableSliderKt_EditableSlider_3_1_1_invoke_1_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.focusState focused))] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.focusChanges = hp.focusChanges ++ [(sid, focused)] := by
  jvm_prove

/-! ### 3. `EditableSliderKt$rememberEditableSliderState$1$1` (6 programs) -/

theorem rememberEditableSliderState_1_1_init_equiv (delId hid cid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt := { objects := #[.instance eslCoroCls []] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_rememberEditableSliderState_1_1_init_prog
        (eslInitState
          [(0, .heapRef 0), (1, .ext (.stateDelegate delId)),
           (2, .ext (.sessionValueHolder hid)), (3, .ext (.continuation cid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$currentEditableSliderState$delegate" =
        some (.ext (.stateDelegate delId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$textFieldSessionValueHolder" =
        some (.ext (.sessionValueHolder hid)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 0) := by
  jvm_prove

theorem rememberEditableSliderState_1_1_invokeSuspend_label0_equiv
    (delId hid : Nat) (suspends : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCoroCls
          [("$currentEditableSliderState$delegate", .ext (.stateDelegate delId)),
           ("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid)),
           ("label", .i32 0)]] }
    let hp0 : EslHeap := { hp with collectSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 60 EditableSliderKt_rememberEditableSliderState_1_1_invokeSuspend_prog
        (eslInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$textFieldSessionValueHolder" =
        some (.ext (.sessionValueHolder hid)) ∧
      endSt.heap.collectedStages = hp.collectedStages ++ [2] := by
  cases suspends <;> jvm_prove

theorem rememberEditableSliderState_1_1_invokeSuspend_label1_equiv
    (delId hid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCoroCls
          [("$currentEditableSliderState$delegate", .ext (.stateDelegate delId)),
           ("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid)),
           ("label", .i32 1)]] }
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 30 EditableSliderKt_rememberEditableSliderState_1_1_invokeSuspend_prog
        (eslInitState [(0, .heapRef 0), (1, .ext .unitObj)] hp jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.collectedStages = hp.collectedStages := by
  jvm_prove

theorem rememberEditableSliderState_1_1_create_equiv
    (delId hid cid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCoroCls
          [("$currentEditableSliderState$delegate", .ext (.stateDelegate delId)),
           ("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid)),
           ("label", .i32 0)]] }
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 25 EditableSliderKt_rememberEditableSliderState_1_1_create_prog
        (eslInitState [(0, .heapRef 0), (1, .null), (2, .ext (.continuation cid))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$currentEditableSliderState$delegate" =
        some (.ext (.stateDelegate delId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$textFieldSessionValueHolder" =
        some (.ext (.sessionValueHolder hid)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 0) := by
  jvm_prove

theorem rememberEditableSliderState_1_1_invoke_equiv
    (delId hid scopeId cid : Nat) (suspends : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCoroCls
          [("$currentEditableSliderState$delegate", .ext (.stateDelegate delId)),
           ("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid)),
           ("label", .i32 0)]] }
    let hp0 : EslHeap := { hp with collectSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes eslHooks2 25 EditableSliderKt_rememberEditableSliderState_1_1_invoke_prog
        (eslInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.collectedStages = hp.collectedStages ++ [2] := by
  cases suspends <;> jvm_prove

theorem rememberEditableSliderState_1_1_invokeSuspend_lambda_0_equiv
    (delId sid : Nat) (optVal : Option Int) (hp : EslHeap) :
    let hp0 : EslHeap :=
      { hp with
        stateToEditableSliderState := fun _ => sid
        transientValues := fun _ => optVal }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_rememberEditableSliderState_1_1_invokeSuspend_lambda_0_prog
        (eslInitState [(0, .ext (.stateDelegate delId))] hp0) =
        some (match optVal with | some v => .ext (.comparableVal v) | none => .null, endSt) ∧
      endSt.heap = hp0 := by
  cases optVal <;> jvm_prove

theorem rememberEditableSliderState_1_1_invoke_1_equiv
    (delId hid scopeId cid : Nat) (suspends : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCoroCls
          [("$currentEditableSliderState$delegate", .ext (.stateDelegate delId)),
           ("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid)),
           ("label", .i32 0)]] }
    let hp0 : EslHeap := { hp with collectSuspends := suspends }
    ∃ endSt,
      Jvm.runJvmRes eslHooks3 25 EditableSliderKt_rememberEditableSliderState_1_1_invoke_1_prog
        (eslInitState
          [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.continuation cid))]
          hp0 jh0) =
        some (if suspends then .ext .coroutineSuspended else .ext .unitObj, endSt) ∧
      endSt.heap.collectedStages = hp.collectedStages ++ [2] := by
  cases suspends <;> jvm_prove

/-! ### 4. `EditableSliderKt$rememberEditableSliderState$1$1$2` (3 programs) -/

theorem rememberEditableSliderState_1_1_2_init_equiv (hid : Nat) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt := { objects := #[.instance eslCollectorCls []] }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 20 EditableSliderKt_rememberEditableSliderState_1_1_2_init_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.sessionValueHolder hid))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$textFieldSessionValueHolder" =
        some (.ext (.sessionValueHolder hid)) := by
  jvm_prove

private theorem eslRunJvmResFast_areEqual
    (hooks : Jvm.JvmHooks EslExt EslHeap) (f pc : Nat) (prog instrs rest : List Jvm.JvmInstr)
    (a b : EslVal) (stk : List EslVal) (locs : Nat → EslVal)
    (jh : Jvm.JvmHeap EslExt) (hp : EslHeap) (eqRes : Bool)
    (hInstrs : instrs =
      .invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z" :: rest)
    (hmA : a.equalsModeled jh (fun e => hooks.beqExt e e) = true)
    (hmB : b.equalsModeled jh (fun e => hooks.beqExt e e) = true)
    (hEq : Jvm.JvmVal.beqVal hooks.beqExt a b = eqRes) :
    Jvm.runJvmResFast hooks (f + 1) prog pc instrs ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, .bool eqRes :: stk, locs, jh, hp⟩ := by
  subst hInstrs
  have hs : Jvm.stepInstr hooks
      (.invokestatic "kotlin/jvm/internal/Intrinsics" "areEqual" "(Ljava/lang/Object;Ljava/lang/Object;)Z")
      ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
      Sum.inl (some ⟨pc + 1, .bool eqRes :: stk, locs, jh, hp⟩) := by
    rw [Jvm.stepInstr_areEqual hooks hmA hmB, hEq]
  exact Jvm.runJvmResFast_step_of_stepInstr (hooks := hooks) rfl (fun h => by cases h.1) hs rfl

private theorem eslEmitFast_proj
    (hid cid : Nat) (curVal newVal : Int) (eqRes : Bool) (hp : EslHeap)
    (hEq : (curVal == newVal) = eqRes) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCollectorCls [("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid))]] }
    let hp0 : EslHeap := { hp with holderSessionValue := fun _ => curVal }
    Option.map (fun p => (p.1, p.2.heap.setValueCalls))
      (Jvm.runJvmResFast eslBaseHooks 30 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 0
        EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal newVal)), (2, .ext (.continuation cid))] hp0 jh0)) =
    some (.ext .unitObj, if eqRes then hp.setValueCalls else hp.setValueCalls ++ [(hid, newVal)]) := by
  dsimp only
  let jh0 : Jvm.JvmHeap EslExt :=
    { objects := #[.instance eslCollectorCls [("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid))]] }
  let hp0 : EslHeap := { hp with holderSessionValue := fun _ => curVal }
  let st0 := eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal newVal)), (2, .ext (.continuation cid))] hp0 jh0
  let locs0 := st0.locals
  have h0 : Jvm.runJvmResFast eslBaseHooks 30 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 0
      EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog st0 =
      Jvm.runJvmResFast eslBaseHooks 29 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 1
        (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 1)
        ⟨1, [.heapRef 0], locs0, jh0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr (hooks := eslBaseHooks) rfl (fun h => by cases h.1) rfl rfl
  have h1 : Jvm.runJvmResFast eslBaseHooks 29 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 1
      (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 1)
      ⟨1, [.heapRef 0], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast eslBaseHooks 28 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 2
        (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 2)
        ⟨2, [.ext (.sessionValueHolder hid)], locs0, jh0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr (hooks := eslBaseHooks) rfl (fun h => by cases h.1) rfl rfl
  have h2 : Jvm.runJvmResFast eslBaseHooks 28 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 2
      (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 2)
      ⟨2, [.ext (.sessionValueHolder hid)], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast eslBaseHooks 27 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 3
        (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 3)
        ⟨3, [.ext (.sessionValue curVal)], locs0, jh0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr (hooks := eslBaseHooks) rfl (fun h => by cases h.1) rfl rfl
  have h3 : Jvm.runJvmResFast eslBaseHooks 27 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 3
      (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 3)
      ⟨3, [.ext (.sessionValue curVal)], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast eslBaseHooks 26 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 4
        (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 4)
        ⟨4, [.ext (.comparableVal curVal)], locs0, jh0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr (hooks := eslBaseHooks) rfl (fun h => by cases h.1) rfl rfl
  have h4 : Jvm.runJvmResFast eslBaseHooks 26 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 4
      (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 4)
      ⟨4, [.ext (.comparableVal curVal)], locs0, jh0, hp0⟩ =
      Jvm.runJvmResFast eslBaseHooks 25 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog 5
        (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 5)
        ⟨5, [.ext (.comparableVal newVal), .ext (.comparableVal curVal)], locs0, jh0, hp0⟩ :=
    Jvm.runJvmResFast_step_of_stepInstr (hooks := eslBaseHooks) rfl (fun h => by cases h.1) rfl rfl
  rw [h0, h1, h2, h3, h4]
  have hStep5 := eslRunJvmResFast_areEqual eslBaseHooks 24 5
    EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog
    (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 5)
    (EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog.drop 6)
    (.ext (.comparableVal curVal)) (.ext (.comparableVal newVal)) [] locs0 jh0 hp0 eqRes
    rfl
    (by simp [Jvm.JvmVal.equalsModeled, eslBaseHooks, eslMkHooks, eslBeqExt])
    (by simp [Jvm.JvmVal.equalsModeled, eslBaseHooks, eslMkHooks, eslBeqExt])
    (by simpa [Jvm.JvmVal.beqVal, eslBaseHooks, eslMkHooks, eslBeqExt] using hEq)
  rw [hStep5]
  cases eqRes <;> jvm_rfl

theorem rememberEditableSliderState_1_1_2_emit_same_equiv
    (hid cid : Nat) (v : Int) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCollectorCls [("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid))]] }
    let hp0 : EslHeap := { hp with holderSessionValue := fun _ => v }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 30 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal v)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.setValueCalls = hp.setValueCalls := by
  exact Jvm.runJvmRes_exists_of_proj _ _ _ _ _ (fun st : EslState => st.heap.setValueCalls)
    hp.setValueCalls rfl (eslEmitFast_proj hid cid v v true hp (beq_self_eq_true v))

theorem rememberEditableSliderState_1_1_2_emit_diff_equiv
    (hid cid : Nat) (curVal newVal : Int) (hp : EslHeap)
    (hNe : (curVal == newVal) = false) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCollectorCls [("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid))]] }
    let hp0 : EslHeap := { hp with holderSessionValue := fun _ => curVal }
    ∃ endSt,
      Jvm.runJvmRes eslBaseHooks 30 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal newVal)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.setValueCalls = hp.setValueCalls ++ [(hid, newVal)] := by
  exact Jvm.runJvmRes_exists_of_proj _ _ _ _ _ (fun st : EslState => st.heap.setValueCalls)
    (hp.setValueCalls ++ [(hid, newVal)]) rfl (eslEmitFast_proj hid cid curVal newVal false hp hNe)

theorem rememberEditableSliderState_1_1_2_emit_1_equiv
    (hid cid : Nat) (same : Bool) (hp : EslHeap) :
    let jh0 : Jvm.JvmHeap EslExt :=
      { objects := #[.instance eslCollectorCls [("$textFieldSessionValueHolder", .ext (.sessionValueHolder hid))]] }
    let hp0 : EslHeap := { hp with holderSessionValue := fun _ => 7 }
    let emitted : Int := if same then 7 else 12
    ∃ endSt,
      Jvm.runJvmRes eslHooks1 25 EditableSliderKt_rememberEditableSliderState_1_1_2_emit_1_prog
        (eslInitState [(0, .heapRef 0), (1, .ext (.comparableVal emitted)), (2, .ext (.continuation cid))] hp0 jh0) =
        some (.ext .unitObj, endSt) ∧
      endSt.heap.setValueCalls = (if same then hp.setValueCalls else hp.setValueCalls ++ [(hid, 12)]) := by
  cases same <;> jvm_prove

end UiMobile.KotlinJvmVerification

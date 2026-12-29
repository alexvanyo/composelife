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
import Jvm.Tactics
import JvmSemantics
import KotlinJvmBytecode

namespace UiApp.KotlinJvmVerification
open UiApp.KotlinJvmBytecode

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

/-! ============================================================================
    Wave 9F (Part 1) — `InlineEditPaneCtxKt` State & Onboarding Verification (42 progs)
      1. `rememberClipboardWatchingOnboardingState$1$1` + `onAllow` / `onDisallow`
         `SuspendLambda` coroutines & preference transform lambdas (15 progs)
      2. `rememberInlineEditPaneState$1$1` + `setTouch` / `setStylus` / `setMouse`
         `SuspendLambda` coroutines & getters/setters (23 progs)
      3. Top-level composables: `rememberClipboardWatchingOnboardingState`,
         `rememberClipboardWatchingState`, `rememberInlineEditPaneState` (2 overloads) (4 progs)
    ============================================================================ -/

private def w9fClsCtxKt : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt"

private def w9fClsOnb11 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingOnboardingState$1$1"

private def w9fClsAllow1 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingOnboardingState$1$1$onAllowClipboardWatching$1"

private def w9fClsDisallow1 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberClipboardWatchingOnboardingState$1$1$onDisallowClipboardWatching$1"

private def w9fClsPane11 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberInlineEditPaneState$1$1"

private def w9fClsSetTouch1 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberInlineEditPaneState$1$1$setTouchToolConfig$1"

private def w9fClsSetStylus1 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberInlineEditPaneState$1$1$setStylusToolConfig$1"

private def w9fClsSetMouse1 : String :=
  "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt$rememberInlineEditPaneState$1$1$setMouseToolConfig$1"

/-- Pure representation of `ToolConfig` variants for Wave 9F proofs. -/
inductive W9FToolConfig where
  | pan
  | draw
  | select
  | erase
  | none
  deriving DecidableEq, Repr, Inhabited

/-- Pure representation of which tool setter was invoked. -/
inductive W9FToolKind where
  | touch
  | stylus
  | mouse
  deriving DecidableEq, Repr, Inhabited

/-- Pure snapshot of the fields read from `LoadedComposeLifePreferences`. -/
structure W9FLoadedPrefs where
  touch : W9FToolConfig := .draw
  stylus : W9FToolConfig := .pan
  mouse : W9FToolConfig := .select
  completedOnboarding : Bool := false
  enableClipboardWatching : Bool := false
  deriving DecidableEq, Repr, Inhabited

private inductive W9FStateExt where
  | prefs (id : Nat)
  | prefsTransform (id : Nat)
  | prefsHolder (id : Nat)
  | loadedPrefs (lp : W9FLoadedPrefs)
  | toolConfig (tc : W9FToolConfig)
  | cellStateParser (id : Nat)
  | clipboardReader (id : Nat)
  | setSelectionFn (id : Nat)
  | onViewInfoFn (id : Nat)
  | coroutineScope (id : Nat)
  | outerCont (id : Nat)
  | job (id : Nat)
  | watchingState (id : Nat)
  | enabledState (parserId readerId : Nat)
  | disabledState
  | transformLam (isAllow : Bool)
  | composer
  | composerCompanion
  | composerEmpty
  | emptyCoroutineContext
  | coroutineSuspended
  | unitObj
  deriving Repr, Inhabited

private abbrev W9FStateVal := Jvm.JvmVal W9FStateExt

private structure W9FStateHeap where
  holderPrefs : W9FLoadedPrefs := {}
  suspendCalls : Bool := false
  runTransformOnUpdate : Bool := false
  paramChanged : Bool := false
  rememberSlots : List W9FStateVal := []
  updatedRemembered : List W9FStateVal := []
  createdScopeId : Nat := 100
  createdScopeCount : Nat := 0
  replaceGroups : List UInt32 := []
  endedReplaceGroups : Nat := 0
  launchedBlocks : List (Nat × W9FStateVal) := []
  prefUpdateCalls : List (Nat × Bool) := []
  transformEnableClipboard : Option Bool := none
  transformCompletedOnboarding : Option Bool := none
  setToolCalls : List (W9FToolKind × Nat × W9FToolConfig) := []
  enabledStateCalls : List (Nat × Nat × W9FLoadedPrefs) := []
  deriving Inhabited

private abbrev W9FEsState := Jvm.JvmState W9FStateExt W9FStateHeap

private def w9fStateInit (slots : List (Nat × W9FStateVal))
    (hp : W9FStateHeap := {}) (jh : Jvm.JvmHeap W9FStateExt := {}) : W9FEsState :=
  Jvm.initJvmState slots .null hp jh

private def w9fStateBeqRefExt : W9FStateExt → W9FStateExt → Option Bool
  | .coroutineSuspended, .coroutineSuspended => some true
  | .coroutineSuspended, _ => some false
  | _, .coroutineSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | .unitObj, .unitObj => some true
  | .disabledState, .disabledState => some true
  | _, _ => none

private def w9fIsSuspendLambdaCls (c : String) : Bool :=
  c == w9fClsAllow1 || c == w9fClsDisallow1 ||
  c == w9fClsSetTouch1 || c == w9fClsSetStylus1 || c == w9fClsSetMouse1

private def w9fStateIsSubtype (subCls supCls : String) : Bool :=
  if subCls == supCls || supCls == "java/lang/Object" then true
  else match supCls with
  | "kotlin/coroutines/Continuation" => w9fIsSuspendLambdaCls subCls
  | "kotlin/coroutines/jvm/internal/SuspendLambda" => w9fIsSuspendLambdaCls subCls
  | "kotlin/jvm/functions/Function2" => w9fIsSuspendLambdaCls subCls
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$Onboarding" =>
    subCls == w9fClsOnb11
  | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState" =>
    subCls == w9fClsOnb11
  | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneState" =>
    subCls == w9fClsPane11
  | _ => Jvm.defaultIsSubtypeOf subCls supCls

private def w9fStateExtInstanceOf (cls : String) (e : W9FStateExt) : Bool :=
  if cls == "java/lang/Object" then true
  else match e with
  | .coroutineScope _ => cls == "kotlinx/coroutines/CoroutineScope"
  | .outerCont _ => cls == "kotlin/coroutines/Continuation"
  | .emptyCoroutineContext => cls == "kotlin/coroutines/CoroutineContext"
  | .enabledState _ _ =>
    cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState" ||
    cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingEnabled"
  | .disabledState =>
    cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState" ||
    cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled"
  | .watchingState _ =>
    cls == "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState"
  | _ => false

private def w9fStateExtCheckCast (cls : String) (e : W9FStateExt) : Option W9FStateVal :=
  if w9fStateExtInstanceOf cls e then some (.ext e) else none

private def w9fStateNewClassFields (cls : String) : List (String × W9FStateVal) :=
  if cls == w9fClsAllow1 then
    [("label", .i32 0), ("$composeLifePreferences", .null), ("completion", .null),
     ("arity", .i32 0), ("$allowMode", .i32 1)]
  else if cls == w9fClsDisallow1 then
    [("label", .i32 0), ("$composeLifePreferences", .null), ("completion", .null),
     ("arity", .i32 0), ("$allowMode", .i32 0)]
  else if cls == w9fClsOnb11 then
    [("$coroutineScope", .null), ("$composeLifePreferences", .null)]
  else if cls == w9fClsSetTouch1 || cls == w9fClsSetStylus1 || cls == w9fClsSetMouse1 then
    [("label", .i32 0), ("$composeLifePreferences", .null), ("$toolConfig", .null),
     ("completion", .null), ("arity", .i32 0)]
  else if cls == w9fClsPane11 then
    [("$preferences", .null), ("$coroutineScope", .null),
     ("$composeLifePreferences", .null), ("$clipboardWatchingState", .null)]
  else if cls == "java/lang/IllegalStateException" then
    [("message", .null)]
  else []

/-- Base (Level-0) hooks: runtime services (Compose `Composer`, `EffectsKt`, `BuildersKt`,
    preferences interfaces, `SuspendLambda.<init>`, `IllegalStateException.<init>`). -/
private def w9fStateHooks0 : Jvm.JvmHooks W9FStateExt W9FStateHeap where
  beqRefExt := w9fStateBeqRefExt
  extDisjointFromHeap := fun _ => true
  isSubtypeOf := w9fStateIsSubtype
  checkInstanceOf := Jvm.defaultCheckInstanceOf w9fStateExtInstanceOf
  checkCast := Jvm.defaultCheckCast w9fStateExtCheckCast
  resolveStatic st cls field _desc :=
    match cls, field with
    | "kotlin/Unit", "INSTANCE" => some (.ext .unitObj)
    | "androidx/compose/runtime/Composer", "Companion" => some (.ext .composerCompanion)
    | "kotlin/coroutines/EmptyCoroutineContext", "INSTANCE" => some (.ext .emptyCoroutineContext)
    | "com/alexvanyo/composelife/model/CellStateParser", "$stable" => some (.i32 0)
    | "com/alexvanyo/composelife/ui/app/action/ClipboardWatchingState$ClipboardWatchingDisabled", "INSTANCE" =>
      some (.ext .disabledState)
    | _, _ => st.jvmHeap.getStatic? cls field
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.allocFast (.instance cls (w9fStateNewClassFields cls))
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method _desc :=
    match cls with
    | "java/lang/Object" =>
      match method, st.stack with
      | "<init>", _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _, _ => .inr none
    | "kotlin/coroutines/jvm/internal/SuspendLambda" =>
      match method, st.stack with
      | "<init>", cont :: .i32 arity :: .heapRef addr :: rest =>
        let h1 := st.jvmHeap.writeField addr "arity" (.i32 arity)
        let h2 := h1.writeField addr "completion" cont
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h2 })
      | _, _ => .inr none
    | "java/lang/IllegalStateException" =>
      match method, st.stack with
      | "<init>", msg :: .heapRef addr :: rest =>
        let h' := st.jvmHeap.writeField addr "message" msg
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := h' })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeStatic st cls method _desc :=
    match method, st.stack with
    | "checkNotNullParameter", _ :: v :: rest =>
      if v.isNull then .inl none else .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _ =>
      match Jvm.composeStdStaticStep st method with
      | some r => r
      | none =>
        match Jvm.kotlinCoroStdStaticStep st method (.ext .coroutineSuspended) with
        | some r => r
        | none =>
          match cls with
          | "kotlinx/coroutines/BuildersKt" =>
            match method, st.stack with
            | "launch$default", _ :: _ :: block :: _ :: _ :: .ext (.coroutineScope scId) :: rest =>
              let jobId := st.heap.launchedBlocks.length
              let hp' := { st.heap with launchedBlocks := st.heap.launchedBlocks ++ [(scId, block)] }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.job jobId) :: rest, heap := hp' })
            | _, _ => .inr none
          | "androidx/compose/runtime/EffectsKt" =>
            match method, st.stack with
            | "createCompositionCoroutineScope", .ext .composer :: _ :: rest =>
              let scId := st.heap.createdScopeId + st.heap.createdScopeCount
              let hp' := { st.heap with createdScopeCount := st.heap.createdScopeCount + 1 }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.coroutineScope scId) :: rest, heap := hp' })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesKt" =>
            match method, st.stack with
            | "setTouchToolConfig", _cont :: .ext (.toolConfig tc) :: .ext (.prefs pId) :: rest =>
              let hp' := { st.heap with setToolCalls := st.heap.setToolCalls ++ [(.touch, pId, tc)] }
              let ret : W9FStateVal := if st.heap.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
            | "setStylusToolConfig", _cont :: .ext (.toolConfig tc) :: .ext (.prefs pId) :: rest =>
              let hp' := { st.heap with setToolCalls := st.heap.setToolCalls ++ [(.stylus, pId, tc)] }
              let ret : W9FStateVal := if st.heap.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
            | "setMouseToolConfig", _cont :: .ext (.toolConfig tc) :: .ext (.prefs pId) :: rest =>
              let hp' := { st.heap with setToolCalls := st.heap.setToolCalls ++ [(.mouse, pId, tc)] }
              let ret : W9FStateVal := if st.heap.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp' })
            | _, _ => .inr none
          | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
            match method, st.stack with
            | "rememberClipboardWatchingEnabledState",
              _ch :: .ext .composer :: _onView :: _setSel :: .ext (.loadedPrefs lp) ::
              .ext (.clipboardReader rId) :: .ext (.cellStateParser pId) :: rest =>
              let hp' := { st.heap with
                enabledStateCalls := st.heap.enabledStateCalls ++ [(pId, rId, lp)] }
              .inl (some { st with pc := st.pc + 1, stack := .ext (.enabledState pId rId) :: rest, heap := hp' })
            | _, _ => .inr none
          | _ => .inr none
  stepInvokeInterface st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer" =>
      match method, st.stack with
      | "rememberedValue", .ext .composer :: rest =>
        match st.heap.rememberSlots with
        | v :: more =>
          .inl (some { st with pc := st.pc + 1, stack := v :: rest,
                               heap := { st.heap with rememberSlots := more } })
        | [] =>
          .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | "updateRememberedValue", v :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with updatedRemembered := st.heap.updatedRemembered ++ [v] } })
      | "changed", _ :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if st.heap.paramChanged then 1 else 0) :: rest })
      | "startReplaceGroup", .i32 key :: .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with replaceGroups := st.heap.replaceGroups ++ [key] } })
      | "endReplaceGroup", .ext .composer :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with endedReplaceGroups := st.heap.endedReplaceGroups + 1 } })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferencesHolder" =>
      match method, st.stack with
      | "getPreferences", .ext (.prefsHolder _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.loadedPrefs st.heap.holderPrefs) :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferences" =>
      match method, st.stack with
      | "update", _cont :: .ext (.transformLam isAllow) :: .ext (.prefs pId) :: rest =>
        let hp1 := { st.heap with prefUpdateCalls := st.heap.prefUpdateCalls ++ [(pId, isAllow)] }
        let ret : W9FStateVal := if hp1.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
        .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp1 })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/ComposeLifePreferencesTransform" =>
      match method, st.stack with
      | "setEnableClipboardWatching", .i32 b :: .ext (.prefsTransform _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with transformEnableClipboard := some (b != 0) } })
      | "setCompletedClipboardWatchingOnboarding", .i32 b :: .ext (.prefsTransform _) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := rest,
                             heap := { st.heap with transformCompletedOnboarding := some (b != 0) } })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeVirtual st cls method _desc :=
    match cls with
    | "androidx/compose/runtime/Composer$Companion" =>
      match method, st.stack with
      | "getEmpty", .ext .composerCompanion :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/preferences/LoadedComposeLifePreferences" =>
      match method, st.stack with
      | "getTouchToolConfig", .ext (.loadedPrefs lp) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig lp.touch) :: rest })
      | "getStylusToolConfig", .ext (.loadedPrefs lp) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig lp.stylus) :: rest })
      | "getMouseToolConfig", .ext (.loadedPrefs lp) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .ext (.toolConfig lp.mouse) :: rest })
      | "getCompletedClipboardWatchingOnboarding", .ext (.loadedPrefs lp) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if lp.completedOnboarding then 1 else 0) :: rest })
      | "getEnableClipboardWatching", .ext (.loadedPrefs lp) :: rest =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 (if lp.enableClipboardWatching then 1 else 0) :: rest })
      | _, _ => .inr none
    | _ => .inr none
  stepInvokeDynamic st bsmKind _bsmArg _desc :=
    if bsmKind == "LambdaMetafactory" then
      let isAllow :=
        match st.jvmHeap.readField? (st.locals 0) "$allowMode" with
        | some (.i32 1) => true
        | _ => false
      Jvm.stepInvokeDynamicPopN st 0 (fun _ => .ext (.transformLam isAllow))
    else .inr none

/-- Level-1 hooks:
    - Executes real lifted `invokeSuspend$lambda$0` inside `ComposeLifePreferences.update` when
      `runTransformOnUpdate = true`.
    - Dispatches `<init>` for all 7 inner classes to their real lifted `*_init_prog`. -/
private def w9fStateHooks1 : Jvm.JvmHooks W9FStateExt W9FStateHeap :=
  { w9fStateHooks0 with
    stepInvokeInterface := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/preferences/ComposeLifePreferences" =>
        match method, st.stack with
        | "update", _cont :: .ext (.transformLam isAllow) :: .ext (.prefs pId) :: rest =>
          let hp0 := { st.heap with prefUpdateCalls := st.heap.prefUpdateCalls ++ [(pId, isAllow)] }
          if hp0.runTransformOnUpdate then
            let lamProg :=
              if isAllow then
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_lambda_0_prog
              else
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invokeSuspend_lambda_0_prog
            match Jvm.runJvmResFast w9fStateHooks0 20 lamProg 0 lamProg
                (w9fStateInit [(0, .ext (.prefsTransform pId))] hp0 st.jvmHeap) with
            | some (_, endSt) =>
              let ret : W9FStateVal := if endSt.heap.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          else
            let ret : W9FStateVal := if hp0.suspendCalls then .ext .coroutineSuspended else .ext .unitObj
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest, heap := hp0 })
        | _, _ => .inr none
      | _ => w9fStateHooks0.stepInvokeInterface st cls method desc
    stepInvokeSpecial := fun st cls method desc =>
      match method with
      | "<init>" =>
        if cls == w9fClsAllow1 then
          match st.stack with
          | cont :: prefs :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_init_prog
                (w9fStateInit [(0, recv), (1, prefs), (2, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsDisallow1 then
          match st.stack with
          | cont :: prefs :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_init_prog
                (w9fStateInit [(0, recv), (1, prefs), (2, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsOnb11 then
          match st.stack with
          | prefs :: scope :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_init_prog 0
                InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_init_prog
                (w9fStateInit [(0, recv), (1, scope), (2, prefs)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsSetTouch1 then
          match st.stack with
          | cont :: tc :: prefs :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_init_prog 0
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_init_prog
                (w9fStateInit [(0, recv), (1, prefs), (2, tc), (3, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsSetStylus1 then
          match st.stack with
          | cont :: tc :: prefs :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_init_prog 0
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_init_prog
                (w9fStateInit [(0, recv), (1, prefs), (2, tc), (3, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsSetMouse1 then
          match st.stack with
          | cont :: tc :: prefs :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 20
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_init_prog 0
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_init_prog
                (w9fStateInit [(0, recv), (1, prefs), (2, tc), (3, cont)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else if cls == w9fClsPane11 then
          match st.stack with
          | cw :: prefs :: scope :: lp :: recv :: rest =>
            match Jvm.runJvmResFast w9fStateHooks0 25
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_init_prog 0
                InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_init_prog
                (w9fStateInit [(0, recv), (1, lp), (2, scope), (3, prefs), (4, cw)] st.heap st.jvmHeap) with
            | some (_, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => .inr none
        else
          w9fStateHooks0.stepInvokeSpecial st cls method desc
      | _ => w9fStateHooks0.stepInvokeSpecial st cls method desc }

/-- Level-2 hooks: dispatches `create` and `invokeSuspend` on all 5 `SuspendLambda` classes
    to their real lifted `*_prog` definitions, and dispatches `rememberClipboardWatchingOnboardingState`
    to its real lifted `*_prog`. -/
private def w9fStateHooks2 : Jvm.JvmHooks W9FStateExt W9FStateHeap :=
  { w9fStateHooks1 with
    stepInvokeVirtual := fun st cls method desc =>
      match method with
      | "create" =>
        match st.stack with
        | cont :: obj :: recv :: rest =>
          let prog? : Option (List Jvm.JvmInstr) :=
            if cls == w9fClsAllow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_create_prog
            else if cls == w9fClsDisallow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_create_prog
            else if cls == w9fClsSetTouch1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_create_prog
            else if cls == w9fClsSetStylus1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_create_prog
            else if cls == w9fClsSetMouse1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_create_prog
            else none
          match prog? with
          | some prog =>
            match Jvm.runJvmResFast w9fStateHooks1 30 prog 0 prog
                (w9fStateInit [(0, recv), (1, obj), (2, cont)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => w9fStateHooks1.stepInvokeVirtual st cls method desc
        | _ => .inr none
      | "invokeSuspend" =>
        match st.stack with
        | resVal :: recv :: rest =>
          let prog? : Option (List Jvm.JvmInstr) :=
            if cls == w9fClsAllow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_prog
            else if cls == w9fClsDisallow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invokeSuspend_prog
            else if cls == w9fClsSetTouch1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_invokeSuspend_prog
            else if cls == w9fClsSetStylus1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_invokeSuspend_prog
            else if cls == w9fClsSetMouse1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invokeSuspend_prog
            else none
          match prog? with
          | some prog =>
            match Jvm.runJvmResFast w9fStateHooks1 60 prog 0 prog
                (w9fStateInit [(0, recv), (1, resVal)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => w9fStateHooks1.stepInvokeVirtual st cls method desc
        | _ => .inr none
      | _ => w9fStateHooks1.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
        match method, st.stack with
        | "rememberClipboardWatchingOnboardingState",
          defMask :: ch :: comp :: scope :: prefs :: rest =>
          match Jvm.runJvmResFast w9fStateHooks1 240
              InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_prog
              (w9fStateInit [(0, prefs), (1, scope), (2, comp), (3, ch), (4, defMask)]
                st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fStateHooks1.stepInvokeStatic st cls method desc
      | _ => w9fStateHooks1.stepInvokeStatic st cls method desc }

/-- Level-3 hooks:
    - Dispatches typed `invoke(CoroutineScope, Continuation)` on all 5 `SuspendLambda` classes
      (for testing synthetic bridge `invoke(Object, Object)`).
    - Dispatches `rememberClipboardWatchingState` to its real lifted `*_prog`. -/
private def w9fStateHooks3 : Jvm.JvmHooks W9FStateExt W9FStateHeap :=
  { w9fStateHooks2 with
    stepInvokeVirtual := fun st cls method desc =>
      match method with
      | "invoke" =>
        match st.stack with
        | cont :: scope :: recv :: rest =>
          let prog? : Option (List Jvm.JvmInstr) :=
            if cls == w9fClsAllow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invoke_prog
            else if cls == w9fClsDisallow1 then
              some InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invoke_prog
            else if cls == w9fClsSetTouch1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_invoke_prog
            else if cls == w9fClsSetStylus1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_invoke_prog
            else if cls == w9fClsSetMouse1 then
              some InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invoke_prog
            else none
          match prog? with
          | some prog =>
            match Jvm.runJvmResFast w9fStateHooks2 30 prog 0 prog
                (w9fStateInit [(0, recv), (1, scope), (2, cont)] st.heap st.jvmHeap) with
            | some (ret, endSt) =>
              .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                   heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | none => w9fStateHooks2.stepInvokeVirtual st cls method desc
        | _ => .inr none
      | _ => w9fStateHooks2.stepInvokeVirtual st cls method desc
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
        match method, st.stack with
        | "rememberClipboardWatchingState",
          defMask :: ch :: comp :: scope :: onView :: setSel :: reader :: parser :: lp :: prefs :: rest =>
          match Jvm.runJvmResFast w9fStateHooks2 300
              InlineEditPaneCtxKt_rememberClipboardWatchingState_prog 0
              InlineEditPaneCtxKt_rememberClipboardWatchingState_prog
              (w9fStateInit
                [(0, prefs), (1, lp), (2, parser), (3, reader), (4, setSel),
                 (5, onView), (6, scope), (7, comp), (8, ch), (9, defMask)]
                st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fStateHooks2.stepInvokeStatic st cls method desc
      | _ => w9fStateHooks2.stepInvokeStatic st cls method desc }

/-- Level-4 hooks: dispatches `rememberInlineEditPaneState` (8-arg main overload) to real lifted
    `InlineEditPaneCtxKt_rememberInlineEditPaneState_1_prog` for testing the context-receiver wrapper. -/
private def w9fStateHooks4 : Jvm.JvmHooks W9FStateExt W9FStateHeap :=
  { w9fStateHooks3 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/ui/app/action/InlineEditPaneCtxKt" =>
        match method, st.stack with
        | "rememberInlineEditPaneState",
          ch :: comp :: onView :: setSel :: reader :: parser :: lp :: prefs :: rest =>
          match Jvm.runJvmResFast w9fStateHooks3 320
              InlineEditPaneCtxKt_rememberInlineEditPaneState_1_prog 0
              InlineEditPaneCtxKt_rememberInlineEditPaneState_1_prog
              (w9fStateInit
                [(0, prefs), (1, lp), (2, parser), (3, reader),
                 (4, setSel), (5, onView), (6, comp), (7, ch)]
                st.heap st.jvmHeap) with
          | some (ret, endSt) =>
            .inl (some { st with pc := st.pc + 1, stack := ret :: rest,
                                 heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _ => w9fStateHooks3.stepInvokeStatic st cls method desc
      | _ => w9fStateHooks3.stepInvokeStatic st cls method desc }

/-! ============================================================================
    SECTION 1 — Onboarding Coroutines & `ClipboardWatchingState.Onboarding` (15 progs)
    ============================================================================ -/

theorem inlineEditPane_onAllow1_init_equiv (prefsId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1 (w9fStateNewClassFields w9fClsAllow1)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.prefs prefsId)), (2, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

theorem inlineEditPane_onAllow1_transformLambda_equiv (prefsId : Nat) :
    let st0 := w9fStateInit [(0, .ext (.prefsTransform prefsId))] {}
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_lambda_0_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.transformEnableClipboard = some true ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  jvm_prove

theorem inlineEditPane_onAllow1_invokeSuspend_label0_equiv (prefsId : Nat) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend, runTransformOnUpdate := true }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 50
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, true)] ∧
      endSt.heap.transformEnableClipboard = some true ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_onAllow1_invokeSuspend_label1_equiv (prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 1), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.prefUpdateCalls = [] := by
  jvm_prove

theorem inlineEditPane_onAllow1_invokeSuspend_invalidLabel_throws (prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 2), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] {} jh0
    ∃ endSt,
      Jvm.runJvmResWithHandlers w9fStateHooks0 [] (fun _ _ => none) 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invokeSuspend_prog st0 =
          some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

theorem inlineEditPane_onAllow1_create_equiv (prefsId newContId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem inlineEditPane_onAllow1_invoke_equiv (prefsId scopeId contId : Nat) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend, runTransformOnUpdate := true }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invoke_prog st0 =
          some (expected, endSt) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, true)] ∧
      endSt.heap.transformEnableClipboard = some true ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_onAllow1_invokeBridge_equiv (prefsId scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsAllow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 1)]] }
    let hp0 : W9FStateHeap := { runTransformOnUpdate := true }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, true)] ∧
      endSt.heap.transformEnableClipboard = some true := by
  jvm_prove

theorem inlineEditPane_onDisallow1_init_equiv (prefsId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1 (w9fStateNewClassFields w9fClsDisallow1)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.prefs prefsId)), (2, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "arity" = some (.i32 2) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

theorem inlineEditPane_onDisallow1_transformLambda_equiv (prefsId : Nat) :
    let st0 := w9fStateInit [(0, .ext (.prefsTransform prefsId))] {}
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invokeSuspend_lambda_0_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.transformEnableClipboard = some false ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  jvm_prove

theorem inlineEditPane_onDisallow1_invokeSuspend_label0_equiv (prefsId : Nat) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 0)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend, runTransformOnUpdate := true }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 50
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, false)] ∧
      endSt.heap.transformEnableClipboard = some false ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_onDisallow1_invokeSuspend_label1_equiv (prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1
          [("label", .i32 1), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 0)]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.prefUpdateCalls = [] := by
  jvm_prove

theorem inlineEditPane_onDisallow1_create_equiv (prefsId newContId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 0)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem inlineEditPane_onDisallow1_invoke_equiv (prefsId scopeId contId : Nat) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 0)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend, runTransformOnUpdate := true }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invoke_prog st0 =
          some (expected, endSt) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, false)] ∧
      endSt.heap.transformEnableClipboard = some false ∧
      endSt.heap.transformCompletedOnboarding = some true := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_onDisallow1_invokeBridge_equiv (prefsId scopeId contId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsDisallow1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("completion", .null), ("arity", .i32 2), ("$allowMode", .i32 0)]] }
    let hp0 : W9FStateHeap := { runTransformOnUpdate := true }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.prefUpdateCalls = [(prefsId, false)] ∧
      endSt.heap.transformEnableClipboard = some false := by
  jvm_prove

theorem inlineEditPane_onboarding11_init_equiv (scopeId prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsOnb11 (w9fStateNewClassFields w9fClsOnb11)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.prefs prefsId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope scopeId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) := by
  jvm_prove

theorem inlineEditPane_onboarding11_onAllow_equiv (scopeId prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsOnb11
          [("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0)] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onAllowClipboardWatching_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.launchedBlocks = [(scopeId, .heapRef 1)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$allowMode" = some (.i32 1) := by
  jvm_prove

theorem inlineEditPane_onboarding11_onDisallow_equiv (scopeId prefsId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsOnb11
          [("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0)] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_1_1_onDisallowClipboardWatching_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.launchedBlocks = [(scopeId, .heapRef 1)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$allowMode" = some (.i32 0) := by
  jvm_prove

/-! ============================================================================
    SECTION 2 — `rememberInlineEditPaneState$1$1` & ToolConfig Coroutines (23 progs)
    ============================================================================ -/

theorem inlineEditPane_setMouse1_init_equiv (prefsId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1 (w9fStateNewClassFields w9fClsSetMouse1)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.prefs prefsId)), (2, .ext (.toolConfig tc)),
       (3, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

theorem inlineEditPane_setMouse1_invokeSuspend_label0_equiv
    (prefsId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 50
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.setToolCalls = [(.mouse, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setMouse1_invokeSuspend_label1_equiv (prefsId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1
          [("label", .i32 1), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invokeSuspend_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.setToolCalls = [] := by
  jvm_prove

theorem inlineEditPane_setMouse1_create_equiv (prefsId newContId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem inlineEditPane_setMouse1_invoke_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invoke_prog st0 =
          some (expected, endSt) ∧
      endSt.heap.setToolCalls = [(.mouse, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setMouse1_invokeBridge_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetMouse1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.setToolCalls = [(.mouse, prefsId, tc)] := by
  jvm_prove

theorem inlineEditPane_setStylus1_init_equiv (prefsId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetStylus1 (w9fStateNewClassFields w9fClsSetStylus1)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.prefs prefsId)), (2, .ext (.toolConfig tc)),
       (3, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

theorem inlineEditPane_setStylus1_invokeSuspend_label0_equiv
    (prefsId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetStylus1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 50
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.setToolCalls = [(.stylus, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setStylus1_create_equiv (prefsId newContId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetStylus1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem inlineEditPane_setStylus1_invoke_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetStylus1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_invoke_prog st0 =
          some (expected, endSt) ∧
      endSt.heap.setToolCalls = [(.stylus, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setStylus1_invokeBridge_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetStylus1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.setToolCalls = [(.stylus, prefsId, tc)] := by
  jvm_prove

theorem inlineEditPane_setTouch1_init_equiv (prefsId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetTouch1 (w9fStateNewClassFields w9fClsSetTouch1)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.prefs prefsId)), (2, .ext (.toolConfig tc)),
       (3, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_init_prog st0 =
          some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "completion" = some (.ext (.outerCont contId)) := by
  jvm_prove

theorem inlineEditPane_setTouch1_invokeSuspend_label0_equiv
    (prefsId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetTouch1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext .unitObj)] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 50
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_invokeSuspend_prog st0 =
          some (expected, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) ∧
      endSt.heap.setToolCalls = [(.touch, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setTouch1_create_equiv (prefsId newContId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetTouch1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.outerCont newContId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_create_prog st0 =
          some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "completion" = some (.ext (.outerCont newContId)) := by
  jvm_prove

theorem inlineEditPane_setTouch1_invoke_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) (doSuspend : Bool) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetTouch1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let hp0 : W9FStateHeap := { suspendCalls := doSuspend }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] hp0 jh0
    let expected : W9FStateVal := if doSuspend then .ext .coroutineSuspended else .ext .unitObj
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 30
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_invoke_prog st0 =
          some (expected, endSt) ∧
      endSt.heap.setToolCalls = [(.touch, prefsId, tc)] := by
  cases doSuspend <;> jvm_prove

theorem inlineEditPane_setTouch1_invokeBridge_equiv
    (prefsId scopeId contId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsSetTouch1
          [("label", .i32 0), ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$toolConfig", .ext (.toolConfig tc)), ("completion", .null), ("arity", .i32 2)]] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.coroutineScope scopeId)), (2, .ext (.outerCont contId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 20
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_1_invoke_1_prog st0 =
          some (.ext .unitObj, endSt) ∧
      endSt.heap.setToolCalls = [(.touch, prefsId, tc)] := by
  jvm_prove

theorem inlineEditPane_state11_init_equiv
    (lp : W9FLoadedPrefs) (scopeId prefsId cwId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsPane11 (w9fStateNewClassFields w9fClsPane11)] }
    let st0 := w9fStateInit
      [(0, .heapRef 0), (1, .ext (.loadedPrefs lp)), (2, .ext (.coroutineScope scopeId)),
       (3, .ext (.prefs prefsId)), (4, .ext (.watchingState cwId))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 25
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_init_prog st0 = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$preferences" = some (.ext (.loadedPrefs lp)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope scopeId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$clipboardWatchingState" = some (.ext (.watchingState cwId)) := by
  jvm_prove

theorem inlineEditPane_state11_getters_equiv
    (lp : W9FLoadedPrefs) (scopeId prefsId cwId : Nat) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsPane11
          [("$preferences", .ext (.loadedPrefs lp)),
           ("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$clipboardWatchingState", .ext (.watchingState cwId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0)] {} jh0
    (∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 15
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_getTouchToolConfig_prog st0 =
          some (.ext (.toolConfig lp.touch), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 15
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_getStylusToolConfig_prog st0 =
          some (.ext (.toolConfig lp.stylus), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 15
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_getMouseToolConfig_prog st0 =
          some (.ext (.toolConfig lp.mouse), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes w9fStateHooks0 15
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_getClipboardWatchingState_prog st0 =
          some (.ext (.watchingState cwId), endSt)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem inlineEditPane_state11_setTouchToolConfig_equiv
    (lp : W9FLoadedPrefs) (scopeId prefsId cwId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsPane11
          [("$preferences", .ext (.loadedPrefs lp)),
           ("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$clipboardWatchingState", .ext (.watchingState cwId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext (.toolConfig tc))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 35
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setTouchToolConfig_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.launchedBlocks = [(scopeId, .heapRef 1)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) := by
  jvm_prove

theorem inlineEditPane_state11_setStylusToolConfig_equiv
    (lp : W9FLoadedPrefs) (scopeId prefsId cwId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsPane11
          [("$preferences", .ext (.loadedPrefs lp)),
           ("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$clipboardWatchingState", .ext (.watchingState cwId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext (.toolConfig tc))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 35
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setStylusToolConfig_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.launchedBlocks = [(scopeId, .heapRef 1)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) := by
  jvm_prove

theorem inlineEditPane_state11_setMouseToolConfig_equiv
    (lp : W9FLoadedPrefs) (scopeId prefsId cwId : Nat) (tc : W9FToolConfig) :
    let jh0 : Jvm.JvmHeap W9FStateExt :=
      { objects := #[.instance w9fClsPane11
          [("$preferences", .ext (.loadedPrefs lp)),
           ("$coroutineScope", .ext (.coroutineScope scopeId)),
           ("$composeLifePreferences", .ext (.prefs prefsId)),
           ("$clipboardWatchingState", .ext (.watchingState cwId))]] }
    let st0 := w9fStateInit [(0, .heapRef 0), (1, .ext (.toolConfig tc))] {} jh0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 35
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_1_setMouseToolConfig_prog st0 =
          some (.unit, endSt) ∧
      endSt.heap.launchedBlocks = [(scopeId, .heapRef 1)] ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "$toolConfig" = some (.ext (.toolConfig tc)) := by
  jvm_prove

/-! ============================================================================
    SECTION 3 — Top-Level `@Composable` State Builders (4 progs)
    ============================================================================ -/

/-- `rememberClipboardWatchingOnboardingState` with explicit `coroutineScope` (`defaultMask = 0`)
    allocates and caches `Onboarding` capturing `(coroutineScope, composeLifePreferences)`. -/
theorem rememberClipboardWatchingOnboardingState_explicitScope_equiv
    (prefsId scopeId : Nat) :
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .ext (.coroutineScope scopeId)),
       (2, .ext .composer), (3, .i32 0), (4, .i32 0)] {}
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 240
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_prog st0 =
          some (.heapRef 0, endSt) ∧
      endSt.heap.createdScopeCount = 0 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope scopeId)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) ∧
      endSt.heap.updatedRemembered = [.heapRef 0] := by
  jvm_prove

/-- `rememberClipboardWatchingOnboardingState` with default `coroutineScope` (`defaultMask = 2`)
    creates a composition coroutine scope and binds it to the remembered `Onboarding` instance. -/
theorem rememberClipboardWatchingOnboardingState_defaultScope_equiv (prefsId : Nat) :
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .null),
       (2, .ext .composer), (3, .i32 0), (4, .i32 2)] { createdScopeId := 42 }
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks1 240
        InlineEditPaneCtxKt_rememberClipboardWatchingOnboardingState_prog st0 =
          some (.heapRef 0, endSt) ∧
      endSt.heap.createdScopeCount = 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope 42)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) := by
  jvm_prove

/-- `rememberClipboardWatchingState` 3-way preference dispatch:
    1. `!completedOnboarding` → allocates `Onboarding` via real `rememberClipboardWatchingOnboardingState`.
    2. `completedOnboarding && !enableClipboardWatching` → returns `ClipboardWatchingDisabled.INSTANCE`.
    3. `completedOnboarding && enableClipboardWatching` → delegates to `rememberClipboardWatchingEnabledState`. -/
theorem rememberClipboardWatchingState_branchDispatch_equiv
    (prefsId parserId readerId setSelId onViewId scopeId : Nat)
    (completed enable : Bool) :
    let lp : W9FLoadedPrefs :=
      { completedOnboarding := completed, enableClipboardWatching := enable }
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .ext (.loadedPrefs lp)),
       (2, .ext (.cellStateParser parserId)), (3, .ext (.clipboardReader readerId)),
       (4, .ext (.setSelectionFn setSelId)), (5, .ext (.onViewInfoFn onViewId)),
       (6, .ext (.coroutineScope scopeId)), (7, .ext .composer),
       (8, .i32 0), (9, .i32 0)] {}
    let expected : W9FStateVal :=
      if !completed then .heapRef 0
      else if enable then .ext (.enabledState parserId readerId)
      else .ext .disabledState
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 300
        InlineEditPaneCtxKt_rememberClipboardWatchingState_prog st0 = some (expected, endSt) ∧
      (if completed && enable then endSt.heap.enabledStateCalls = [(parserId, readerId, lp)]
       else endSt.heap.enabledStateCalls = []) ∧
      (if !completed then
         endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope scopeId)) ∧
         endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId))
       else True) := by
  cases completed <;> cases enable <;> jvm_prove

/-- `rememberClipboardWatchingState` with default `coroutineScope` (`defaultMask = 64`)
    creates a composition coroutine scope and forwards it to `rememberClipboardWatchingOnboardingState`. -/
theorem rememberClipboardWatchingState_defaultScope_onboarding_equiv
    (prefsId parserId readerId setSelId onViewId : Nat) :
    let lp : W9FLoadedPrefs := { completedOnboarding := false, enableClipboardWatching := false }
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .ext (.loadedPrefs lp)),
       (2, .ext (.cellStateParser parserId)), (3, .ext (.clipboardReader readerId)),
       (4, .ext (.setSelectionFn setSelId)), (5, .ext (.onViewInfoFn onViewId)),
       (6, .null), (7, .ext .composer), (8, .i32 0), (9, .i32 64)] { createdScopeId := 77 }
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks2 320
        InlineEditPaneCtxKt_rememberClipboardWatchingState_prog st0 = some (.heapRef 0, endSt) ∧
      endSt.heap.createdScopeCount = 1 ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$coroutineScope" = some (.ext (.coroutineScope 77)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$composeLifePreferences" = some (.ext (.prefs prefsId)) := by
  jvm_prove

/-- `rememberInlineEditPaneState` (main overload `_1_prog`) creates a composition `CoroutineScope`,
    computes `clipboardWatchingState` via real lifted `rememberClipboardWatchingState`, and remembers
    an `InlineEditPaneState` instance capturing all four dependencies. -/
theorem rememberInlineEditPaneState_main_equiv
    (prefsId parserId readerId setSelId onViewId : Nat)
    (completed enable : Bool) :
    let lp : W9FLoadedPrefs :=
      { touch := .draw, stylus := .select, mouse := .pan,
        completedOnboarding := completed, enableClipboardWatching := enable }
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .ext (.loadedPrefs lp)),
       (2, .ext (.cellStateParser parserId)), (3, .ext (.clipboardReader readerId)),
       (4, .ext (.setSelectionFn setSelId)), (5, .ext (.onViewInfoFn onViewId)),
       (6, .ext .composer), (7, .i32 0)] { createdScopeId := 10 }
    let expectedAddr : Nat := if !completed then 1 else 0
    let expectedWatching : W9FStateVal :=
      if !completed then .heapRef 0
      else if enable then .ext (.enabledState parserId readerId)
      else .ext .disabledState
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks3 360
        InlineEditPaneCtxKt_rememberInlineEditPaneState_1_prog st0 =
          some (.heapRef expectedAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$preferences" = some (.ext (.loadedPrefs lp)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$coroutineScope" =
        some (.ext (.coroutineScope 10)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$composeLifePreferences" =
        some (.ext (.prefs prefsId)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$clipboardWatchingState" =
        some expectedWatching := by
  cases completed <;> cases enable <;> jvm_prove

/-- `rememberInlineEditPaneState` (context-receiver overload `_prog`) reads
    `preferencesHolder.preferences` and delegates to the real lifted main overload `_1_prog`. -/
theorem rememberInlineEditPaneState_contextWrapper_equiv
    (prefsId holderId parserId readerId setSelId onViewId : Nat)
    (lp : W9FLoadedPrefs) :
    let hp0 : W9FStateHeap := { holderPrefs := lp, createdScopeId := 20 }
    let st0 := w9fStateInit
      [(0, .ext (.prefs prefsId)), (1, .ext (.prefsHolder holderId)),
       (2, .ext (.cellStateParser parserId)), (3, .ext (.clipboardReader readerId)),
       (4, .ext (.setSelectionFn setSelId)), (5, .ext (.onViewInfoFn onViewId)),
       (6, .ext .composer), (7, .i32 0)] hp0
    let expectedAddr : Nat := if !lp.completedOnboarding then 1 else 0
    ∃ endSt,
      Jvm.runJvmRes w9fStateHooks4 120
        InlineEditPaneCtxKt_rememberInlineEditPaneState_prog st0 =
          some (.heapRef expectedAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$preferences" = some (.ext (.loadedPrefs lp)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$coroutineScope" =
        some (.ext (.coroutineScope 20)) ∧
      endSt.jvmHeap.readField? (.heapRef expectedAddr) "$composeLifePreferences" =
        some (.ext (.prefs prefsId)) := by
  rcases lp with ⟨t, s, m, comp, en⟩
  cases comp <;> cases en <;> jvm_prove

end UiApp.KotlinJvmVerification

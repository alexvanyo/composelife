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
open ResourceState.Model
open Preferences.Model

set_option maxRecDepth 4096

/-!
# Single-Trace End-to-End Verification That All `AppScope` and `UiScope` Updatables Are Updated

This module constructs a single unified, strictly bottom-up, real-bytecode-chaining hook tower
(`updLeafHooks` -> `updLauncherInitHooks` -> `updLauncherInvokeHooks` -> `updLauncherHooks` ->
`updInnerInitHooks` -> `updInnerInvokeHooks` -> `updInnerHooks` -> `updOuterInitHooks` ->
`updOuterInvokeHooks` -> `updOuterHooks` -> `updAllHooks`) that executes ALL 4 layers of both
the `appUpdatables` and `uiUpdatables` coroutine call chains inside ONE continuous
`Jvm.runJvmRes` / `Jvm.runJvmResWithHandlers` execution with ZERO stubbing between Kotlin methods:

1. `ComposableSingletons$MainKt._get_lambda__1161379260_$lambda$0` (and `...$lambda$0$5$1$0`)
2. Outer `LaunchedEffect` `SuspendLambda` (`...$1$2$1` and `...$1$3$1$1$2$1`):
   `<init>` -> `invoke(Object, Object)` -> `invoke(CoroutineScope, Continuation)` -> `create` -> `invokeSuspend`
3. Inner `supervisorScope` `SuspendLambda` (`...$1$2$1$1` and `...$1$3$1$1$2$1$1`):
   `<init>` -> `invoke(Object, Object)` -> `invoke(CoroutineScope, Continuation)` -> `create` -> `invokeSuspend`
   (iterating `Iterable.iterator()` / `Iterator.hasNext()` / `Iterator.next()` over ALL updatables)
4. Per-updatable launcher `SuspendLambda` (`...$1$2$1$1$1$1` and `...$1$3$1$1$2$1$1$1$1`):
   `<init>` -> `invoke(Object, Object)` -> `invoke(CoroutineScope, Continuation)` -> `create` -> `invokeSuspend`
   (transitioning `label: 0 → 1` and calling `Updatable.update(this)` on every `uid`).
-/

/-! ### Class Names, Extension Values, and State -/

def updClsSingletons : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt"

def updClsAppUpdOuter : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1"

def updClsAppUpdInner : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1"

def updClsAppUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1$1$1$1"

def updClsUiUpdOuter : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1"

def updClsUiUpdInner : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1$1"

def updClsUiUpdLauncher : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1$1$1$1"

def updClsAppGraphArgs : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1"

def updClsUiGraphArgs : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"

def updClsExitAppRef : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$currentExitApplication$2$1"

private def updClsNothingEx : String :=
  "kotlin/KotlinNothingValueException"

private def updClsIllegalStateEx : String :=
  "java/lang/IllegalStateException"

inductive UpdAllLambdaTag where
  | appEntry
  | appGraphDispose (appGraphId : Nat)
  | uiGraphDispose (uiGraphId : Nat)
  | themeContent (uiGraphId windowStateId : Nat)
  | windowContent (stateSlot retainedStoreId appGraphId windowStateId : Nat)

inductive UpdAllExt where
  | composableSingletons
  | composer
  | composerCompanion
  | composerEmpty
  | localClipboard
  | emptyCloseable
  | desktopAppGraphCompanion
  | traceDriver
  | tracer
  | eventMetadataCloseable (category name : String)
  | eventMetadata (category name : String)
  | traceCloseable (name : String)
  | applicationScope (id : Nat)
  | applicationGraph (id : Nat)
  | uiGraph (id : Nat)
  | clipboard (id : Nat)
  | windowState (id : Nat) (size : UInt64)
  | retainedValuesStore (id : Nat)
  | stateOfRef (addr : Nat)
  | lambdaFn (tag : UpdAllLambdaTag)
  | composableLambda (key : UInt32) (tracked : Bool) (tag : UpdAllLambdaTag)
  | coroSuspended
  | coroCompleted
  | coroutineScope (id : Nat)
  | continuation (id : Nat)
  | updatablesSet (ids : List Nat)
  | updatableIter
  | updatable (id : Nat)
  | job

abbrev UpdAllVal := Jvm.JvmVal UpdAllExt

structure UpdAllHeap where
  appUpdatables : List Nat := []
  uiUpdatables : List Nat := []
  iterRemaining : List Nat := []
  updatedAppUpdatables : List Nat := []
  updatedUiUpdatables : List Nat := []
  prefsRes : ResourceState LoadedPreferencesModel := .loading
  systemDark : Bool := false
  traceEnabled : Bool := false
  composerChanged : Bool := true
  clipboardId : Nat := 7
  initialAppGraphId : Nat := 1
  initialWindowStateId : Nat := 3
  initialWindowSize : UInt64 := 0x0320000002580000
  initialRetainedStoreId : Nat := 5
  applicationLaunched : Option (UInt32 × UpdAllVal × UInt32) := none
  themeRendered : Option (Bool × UpdAllVal) := none
  windowOpened : Option (UpdAllVal × String × UpdAllVal × UpdAllVal) := none
  deriving Inhabited

abbrev UpdAllState := Jvm.JvmState UpdAllExt UpdAllHeap

def updAllInit (locals : List (Nat × UpdAllVal))
    (jh : Jvm.JvmHeap UpdAllExt := {})
    (hp : UpdAllHeap := {}) : UpdAllState :=
  Jvm.initJvmState locals .null hp jh

/-! ### Shared Predicate / Cast / Allocation / Static Field Helpers -/

private def updBeqRefExt : UpdAllExt → UpdAllExt → Option Bool
  | .coroSuspended, .coroSuspended => some true
  | .coroSuspended, _ => some false
  | _, .coroSuspended => some false
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | _, _ => none

private def updExtDisjointFromHeap : UpdAllExt → Bool
  | .coroSuspended => true
  | .composerEmpty => true
  | _ => false

private def updIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "kotlin/jvm/functions/Function2" =>
    sub == updClsAppUpdOuter || sub == updClsAppUpdInner || sub == updClsAppUpdLauncher ||
    sub == updClsUiUpdOuter || sub == updClsUiUpdInner || sub == updClsUiUpdLauncher
  | "kotlin/coroutines/Continuation" =>
    sub == updClsAppUpdOuter || sub == updClsAppUpdInner || sub == updClsAppUpdLauncher ||
    sub == updClsUiUpdOuter || sub == updClsUiUpdInner || sub == updClsUiUpdLauncher
  | "kotlin/reflect/KFunction" | "kotlin/jvm/functions/Function0" =>
    sub == updClsExitAppRef
  | "com/alexvanyo/composelife/scopes/ApplicationGraphArguments" =>
    sub == updClsAppGraphArgs
  | "com/alexvanyo/composelife/scopes/UiGraphArguments" =>
    sub == updClsUiGraphArgs
  | "java/lang/Throwable" =>
    sub == updClsNothingEx || sub == updClsIllegalStateEx
  | _ => sub == sup

private def updExtCheckCast (cls : String) (ext : UpdAllExt) : Option UpdAllVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "kotlinx/coroutines/CoroutineScope", .coroutineScope _ => some (.ext ext)
  | "kotlin/coroutines/Continuation", .continuation _ => some (.ext ext)
  | "java/lang/Iterable", .updatablesSet _ => some (.ext ext)
  | "com/alexvanyo/composelife/updatable/Updatable", .updatable _ => some (.ext ext)
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Factory", .desktopAppGraphCompanion =>
    some (.ext ext)
  | "com/alexvanyo/composelife/DesktopUiGraph$Factory", .applicationGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/DesktopUiGraph", .uiGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", .uiGraph _ =>
    some (.ext ext)
  | "androidx/compose/runtime/CompositionLocal", .localClipboard => some (.ext ext)
  | "androidx/compose/ui/platform/Clipboard", .clipboard _ => some (.ext ext)
  | "java/lang/AutoCloseable", .emptyCloseable => some (.ext ext)
  | "java/lang/AutoCloseable", .traceCloseable _ => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .lambdaFn (.appGraphDispose _) => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .lambdaFn (.uiGraphDispose _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .lambdaFn (.themeContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .composableLambda _ _ (.themeContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .lambdaFn (.windowContent _ _ _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .composableLambda _ _ (.windowContent _ _ _ _) =>
    some (.ext ext)
  | "kotlin/jvm/functions/Function3", .composableLambda _ _ .appEntry => some (.ext ext)
  | _, _ => none

private def updResolveStatic (_st : UpdAllState) (cls field _desc : String) : Option UpdAllVal :=
  match field with
  | "INSTANCE" =>
    match cls with
    | "kotlin/Unit" => some .unit
    | "com/alexvanyo/composelife/ComposableSingletons$MainKt" => some (.ext .composableSingletons)
    | "androidx/tracing/EmptyCloseable" => some (.ext .emptyCloseable)
    | _ => none
  | "Companion" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
    | "com/alexvanyo/composelife/DesktopApplicationGraph" => some (.ext .desktopAppGraphCompanion)
    | _ => none
  | _ => none

private def updStepNewClass (st : UpdAllState) (cls : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

/-! ### Bottom-Up Acyclic Real-Bytecode-Chaining Hook Tower -/

/-! #### Layer 4a: Leaf Hooks (`Updatable.update`, `SuspendLambda.<init>`, coroutine intrinsics) -/

private def updLeafStepInvokeSpecial (st : UpdAllState) (cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method with
  | "<init>" =>
    match cls, st.stack with
    | "java/lang/Object", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/coroutines/jvm/internal/SuspendLambda",
      _cont :: .i32 _arity :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "label" (.i32 0)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | "kotlin/KotlinNothingValueException", .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "java/lang/IllegalStateException", .str msg :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "message" (.str msg)
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _ => .inr none
  | _ => .inr none

private def updLeafStepInvokeStatic (st : UpdAllState) (_cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match Jvm.kotlinCoroStdStaticStep st method (.ext .coroSuspended) with
  | some res => res
  | none => .inr none

private def updLeafStepInvokeInterface (st : UpdAllState) (_cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "update", .heapRef contAddr :: .ext (.updatable uid) :: rest =>
    match st.jvmHeap.get? contAddr with
    | some (.instance cls _) =>
      if cls == updClsAppUpdLauncher then
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .coroSuspended :: rest
          heap := { st.heap with
            updatedAppUpdatables := st.heap.updatedAppUpdatables ++ [uid] } })
      else if cls == updClsUiUpdLauncher then
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext .coroSuspended :: rest
          heap := { st.heap with
            updatedUiUpdatables := st.heap.updatedUiUpdatables ++ [uid] } })
      else .inl none
    | _ => .inl none
  | _, _ => .inr none

private def updLeafHooks : Jvm.JvmHooks UpdAllExt UpdAllHeap where
  beqRefExt := updBeqRefExt
  extDisjointFromHeap := updExtDisjointFromHeap
  stepNewClass := updStepNewClass
  checkCast := Jvm.defaultCheckCast updExtCheckCast
  isSubtypeOf := updIsSubtypeOf
  resolveStatic := updResolveStatic
  stepInvokeSpecial := updLeafStepInvokeSpecial
  stepInvokeStatic := updLeafStepInvokeStatic
  stepInvokeInterface := updLeafStepInvokeInterface

/-! #### Layer 4b: Launcher Coroutine Hooks (`$1$2$1$1$1$1` & `$1$3$1$1$2$1$1$1$1`) -/

private def updLauncherInitStepInvokeSpecial (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  if method == "<init>" && (cls == updClsAppUpdLauncher || cls == updClsUiUpdLauncher) then
    match st.stack with
    | cont :: upd :: .heapRef selfAddr :: rest =>
      let initProg :=
        if cls == updClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, upd), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updLeafHooks 15 initProg 0 initProg subSt with
      | some (_, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    | _ => .inr none
  else
    updLeafStepInvokeSpecial st cls method desc

private def updLauncherInitHooks : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updLeafHooks with stepInvokeSpecial := updLauncherInitStepInvokeSpecial }

private def updLauncherInvokeStepInvokeVirtual (st : UpdAllState) (cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "create", cont :: arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdLauncher || cls == updClsUiUpdLauncher then
      let createProg :=
        if cls == updClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updLauncherInitHooks 20 createProg 0 createProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | "invokeSuspend", arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdLauncher || cls == updClsUiUpdLauncher then
      let suspProg :=
        if cls == updClsAppUpdLauncher then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updLeafHooks 35 suspProg 0 suspProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | _, _ => .inr none

private def updLauncherInvokeHooks : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updLauncherInitHooks with stepInvokeVirtual := updLauncherInvokeStepInvokeVirtual }

private def updLauncherHooks : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updLauncherInvokeHooks with
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "invoke", cont :: scope :: .heapRef selfAddr :: rest =>
        if cls == updClsAppUpdLauncher || cls == updClsUiUpdLauncher then
          let invokeProg :=
            if cls == updClsAppUpdLauncher then
              ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
            else
              ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          let subSt := updAllInit [(0, .heapRef selfAddr), (1, scope), (2, cont)] st.jvmHeap st.heap
          match Jvm.runJvmResFast updLauncherInvokeHooks 25 invokeProg 0 invokeProg subSt with
          | some (retVal, endSub) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              jvmHeap := endSub.jvmHeap
              heap := endSub.heap })
          | none => .inl none
        else .inr none
      | _, _ => updLauncherInvokeStepInvokeVirtual st cls method desc }

/-! #### Layer 3: Inner `supervisorScope` Coroutine Hooks (`$1$2$1$1` & `$1$3$1$1$2$1$1`) -/

private def updInnerInitStepInvokeSpecial (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  if method == "<init>" && (cls == updClsAppUpdInner || cls == updClsUiUpdInner) then
    match st.stack with
    | cont :: upds :: .heapRef selfAddr :: rest =>
      let initProg :=
        if cls == updClsAppUpdInner then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_init_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_init_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, upds), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updLeafHooks 15 initProg 0 initProg subSt with
      | some (_, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    | _ => .inr none
  else
    updLauncherInitStepInvokeSpecial st cls method desc

private def updInnerInitStepInvokeStatic (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "launch$default", _ :: .i32 _mask :: .heapRef blockAddr :: _ :: _ :: scope :: rest =>
    match st.jvmHeap.get? blockAddr with
    | some (.instance bcls _) =>
      if bcls == updClsAppUpdLauncher || bcls == updClsUiUpdLauncher then
        let invoke1Prog :=
          if bcls == updClsAppUpdLauncher then
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
          else
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        let subSt :=
          updAllInit [(0, .heapRef blockAddr), (1, scope), (2, .ext (.continuation 2))]
            st.jvmHeap st.heap
        match Jvm.runJvmResFast updLauncherHooks 25 invoke1Prog 0 invoke1Prog subSt with
        | some (_, endSub) =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext .job :: rest
            jvmHeap := endSub.jvmHeap
            heap := endSub.heap })
        | none => .inl none
      else .inl none
    | _ => .inl none
  | _, _ => updLeafStepInvokeStatic st cls method desc

private def updInnerInitStepInvokeInterface (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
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
  | _, _ => updLeafStepInvokeInterface st cls method desc

private def updInnerInitHooks : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updLauncherInitHooks with
    stepInvokeSpecial := updInnerInitStepInvokeSpecial
    stepInvokeStatic := updInnerInitStepInvokeStatic
    stepInvokeInterface := updInnerInitStepInvokeInterface }

private def updInnerInvokeStepInvokeVirtual (innerFuel : Nat) (st : UpdAllState)
    (cls method _desc : String) : Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "create", cont :: arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdInner || cls == updClsUiUpdInner then
      let createProg :=
        if cls == updClsAppUpdInner then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_create_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_create_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updInnerInitHooks 25 createProg 0 createProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | "invokeSuspend", arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdInner || cls == updClsUiUpdInner then
      let suspProg :=
        if cls == updClsAppUpdInner then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updInnerInitHooks innerFuel suspProg 0 suspProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | _, _ => .inr none

private def updInnerInvokeHooks (innerFuel : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updInnerInitHooks with stepInvokeVirtual := updInnerInvokeStepInvokeVirtual innerFuel }

private def updInnerHooks (innerFuel : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updInnerInvokeHooks innerFuel with
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "invoke", cont :: scope :: .heapRef selfAddr :: rest =>
        if cls == updClsAppUpdInner || cls == updClsUiUpdInner then
          let invokeProg :=
            if cls == updClsAppUpdInner then
              ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            else
              ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
          let subSt := updAllInit [(0, .heapRef selfAddr), (1, scope), (2, cont)] st.jvmHeap st.heap
          match Jvm.runJvmResFast (updInnerInvokeHooks innerFuel) 25 invokeProg 0 invokeProg subSt with
          | some (retVal, endSub) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              jvmHeap := endSub.jvmHeap
              heap := endSub.heap })
          | none => .inl none
        else .inr none
      | _, _ => updInnerInvokeStepInvokeVirtual innerFuel st cls method desc }

/-! #### Layer 2: Outer `LaunchedEffect` Coroutine Hooks (`$1$2$1` & `$1$3$1$1$2$1`) -/

private def updOuterInitStepInvokeSpecial (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  if method == "<init>" && (cls == updClsAppUpdOuter || cls == updClsUiUpdOuter) then
    match st.stack with
    | cont :: upds :: .heapRef selfAddr :: rest =>
      let initProg :=
        if cls == updClsAppUpdOuter then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_init_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_init_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, upds), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast updLeafHooks 15 initProg 0 initProg subSt with
      | some (_, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    | _ => .inr none
  else
    updInnerInitStepInvokeSpecial st cls method desc

private def updOuterInitStepInvokeStatic (innerFuel : Nat) (st : UpdAllState)
    (cls method desc : String) : Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "supervisorScope", cont :: .heapRef blockAddr :: rest =>
    match st.jvmHeap.get? blockAddr with
    | some (.instance bcls _) =>
      if bcls == updClsAppUpdInner || bcls == updClsUiUpdInner then
        let invoke1Prog :=
          if bcls == updClsAppUpdInner then
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          else
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
        let subSt :=
          updAllInit [(0, .heapRef blockAddr), (1, .ext (.coroutineScope 1)), (2, cont)]
            st.jvmHeap st.heap
        match Jvm.runJvmResFast (updInnerHooks innerFuel) 25 invoke1Prog 0 invoke1Prog subSt with
        | some (retVal, endSub) =>
          let normRet := match retVal with | .unit => .ext .coroCompleted | v => v
          .inl (some { st with
            pc := st.pc + 1
            stack := normRet :: rest
            jvmHeap := endSub.jvmHeap
            heap := endSub.heap })
        | none => .inl none
      else .inl none
    | _ => .inl none
  | _, _ => updLeafStepInvokeStatic st cls method desc

private def updOuterInitHooks (innerFuel : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updInnerInitHooks with
    stepInvokeSpecial := updOuterInitStepInvokeSpecial
    stepInvokeStatic := updOuterInitStepInvokeStatic innerFuel }

private def updOuterInvokeStepInvokeVirtual (innerFuel : Nat) (st : UpdAllState)
    (cls method _desc : String) : Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "create", cont :: arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdOuter || cls == updClsUiUpdOuter then
      let createProg :=
        if cls == updClsAppUpdOuter then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_create_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_create_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg), (2, cont)] st.jvmHeap st.heap
      match Jvm.runJvmResFast (updOuterInitHooks innerFuel) 25 createProg 0 createProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | "invokeSuspend", arg :: .heapRef selfAddr :: rest =>
    if cls == updClsAppUpdOuter || cls == updClsUiUpdOuter then
      let suspProg :=
        if cls == updClsAppUpdOuter then
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
        else
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
      let subSt := updAllInit [(0, .heapRef selfAddr), (1, arg)] st.jvmHeap st.heap
      match Jvm.runJvmResFast (updOuterInitHooks innerFuel) 40 suspProg 0 suspProg subSt with
      | some (retVal, endSub) =>
        .inl (some { st with
          pc := st.pc + 1
          stack := retVal :: rest
          jvmHeap := endSub.jvmHeap
          heap := endSub.heap })
      | none => .inl none
    else .inr none
  | _, _ => .inr none

private def updOuterInvokeHooks (innerFuel : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updOuterInitHooks innerFuel with stepInvokeVirtual := updOuterInvokeStepInvokeVirtual innerFuel }

private def updOuterHooks (innerFuel : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap :=
  { updOuterInvokeHooks innerFuel with
    stepInvokeVirtual := fun st cls method desc =>
      match method, st.stack with
      | "invoke", cont :: scope :: .heapRef selfAddr :: rest =>
        if cls == updClsAppUpdOuter || cls == updClsUiUpdOuter then
          let invokeProg :=
            if cls == updClsAppUpdOuter then
              ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
            else
              ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          let subSt := updAllInit [(0, .heapRef selfAddr), (1, scope), (2, cont)] st.jvmHeap st.heap
          match Jvm.runJvmResFast (updOuterInvokeHooks innerFuel) 25 invokeProg 0 invokeProg subSt with
          | some (retVal, endSub) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              jvmHeap := endSub.jvmHeap
              heap := endSub.heap })
          | none => .inl none
        else .inr none
      | _, _ => updOuterInvokeStepInvokeVirtual innerFuel st cls method desc }

/-! #### Layer 1: Unified Top-Level Hooks (`updAllHooks`) -/

private def updAllStepGetField (st : UpdAllState) (_cls field _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match field, st.stack with
  | "metadata", .ext (.eventMetadataCloseable cat name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.eventMetadata cat name) :: rest })
  | "closeable", .ext (.eventMetadataCloseable _ name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.traceCloseable name) :: rest })
  | _, _ => .inr none

private def updAllStepInvokeDynamic (st : UpdAllState) (bsmKind _bsmArg desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match bsmKind with
  | "LambdaMetafactory" =>
    match desc.utf8ByteSize with
    | 76 => Jvm.stepInvokeDynamicPopN st 1 fun caps =>
      match caps with
      | [.ext (.uiGraph id)] => .ext (.lambdaFn (.uiGraphDispose id))
      | _ => .ext (.lambdaFn (.uiGraphDispose 0))
    | 85 => Jvm.stepInvokeDynamicPopN st 1 fun caps =>
      match caps with
      | [.ext (.applicationGraph id)] => .ext (.lambdaFn (.appGraphDispose id))
      | _ => .ext (.lambdaFn (.appGraphDispose 0))
    | 116 => Jvm.stepInvokeDynamicPopN st 2 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.uiGraph uiId)] =>
        .ext (.lambdaFn (.themeContent uiId wsId))
      | _ => .ext (.lambdaFn (.themeContent 0 0))
    | 217 => Jvm.stepInvokeDynamicPopN st 4 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.applicationGraph appId),
         .ext (.retainedValuesStore storeId), .ext (.stateOfRef refAddr)] =>
        .ext (.lambdaFn (.windowContent refAddr storeId appId wsId))
      | _ => .ext (.lambdaFn (.windowContent 0 0 0 0))
    | _ => .inr none
  | _ => .inr none

private def updAllStepInvokeSpecial (st : UpdAllState) (cls method desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  if method == "<init>" && (cls == updClsAppUpdOuter || cls == updClsUiUpdOuter) then
    updOuterInitStepInvokeSpecial st cls method desc
  else if method == "<init>" then
    match st.stack with
    | .heapRef _ :: rest =>
      if cls == updClsAppGraphArgs || cls == "java/lang/Object" then
        .inl (some { st with pc := st.pc + 1, stack := rest })
      else .inr none
    | appScope :: .heapRef selfAddr :: rest =>
      if cls == updClsExitAppRef then
        let jh' := st.jvmHeap.writeField selfAddr "receiver" appScope
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
      else .inr none
    | cb :: ws :: .heapRef selfAddr :: rest =>
      if cls == updClsUiGraphArgs then
        let jh1 := st.jvmHeap.writeField selfAddr "windowState" ws
        let jh2 := jh1.writeField selfAddr "clipboard" cb
        .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
      else .inr none
    | _ => .inr none
  else .inr none

private def updAllStepInvokeStatic (updCount : Nat) (st : UpdAllState)
    (_cls method _desc : String) : Option UpdAllState ⊕ Option UpdAllVal :=
  match Jvm.composeStdStaticStep st method with
  | some res => res
  | none =>
    match method, st.stack with
    | "checkNotNullParameter", _ :: .null :: _ => .inl none
    | "checkNotNullParameter", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "application$default", _ :: .i32 mask :: content :: .i32 exitOnExit :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with applicationLaunched := some (exitOnExit, content, mask) } })
    | "createTraceDriver$default", _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .traceDriver :: rest })
    | "DisposableEffect", _ :: _ :: _effect :: _key :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "LaunchedEffect", _ :: _ :: .heapRef blockAddr :: _key :: rest =>
      match st.jvmHeap.get? blockAddr with
      | some (.instance bcls _) =>
        if bcls == updClsAppUpdOuter || bcls == updClsUiUpdOuter then
          let invoke1Prog :=
            if bcls == updClsAppUpdOuter then
              ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
            else
              ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
          let innerFuel := 26 * updCount + 60
          let subSt :=
            updAllInit [(0, .heapRef blockAddr), (1, .ext (.coroutineScope 0)),
              (2, .ext (.continuation 0))] st.jvmHeap st.heap
          match Jvm.runJvmResFast (updOuterHooks innerFuel) 25 invoke1Prog 0 invoke1Prog subSt with
          | some (_, endSub) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := rest
              jvmHeap := endSub.jvmHeap
              heap := endSub.heap })
          | none => .inl none
        else .inl none
      | _ => .inl none
    | "rememberWindowState-Y_qrr4g", _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.windowState st.heap.initialWindowStateId st.heap.initialWindowSize) :: rest })
    | "retainManagedRetainedValuesStore", _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.retainedValuesStore st.heap.initialRetainedStoreId) :: rest })
    | "rememberUpdatedState", _ :: _ :: .heapRef addr :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.stateOfRef addr) :: rest })
    | "_get_lambda__1161379260_$lambda$0$4", .ext (.stateOfRef addr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
    | "rememberComposableLambda", _ :: _ :: .ext (.lambdaFn tag) :: .i32 tracked :: .i32 key :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composableLambda key (tracked != 0) tag) :: rest })
    | "Window",
      _ :: _ :: _ :: _ :: content :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .str title :: _ ::
        winState :: onCloseReq :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with windowOpened := some (onCloseReq, title, winState, content) } })
    | "getLocalClipboard", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .localClipboard :: rest })
    | "shouldUseDarkTheme", _ :: _ :: _ :: rest =>
      let isDark := desktopThemeDark st.heap.prefsRes st.heap.systemDark
      .inl (some { st with pc := st.pc + 1, stack := .bool isDark :: rest })
    | "ComposeLifeTheme", _ :: _ :: content :: .bool isDark :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with themeRendered := some (isDark, content) } })
    | _, _ => .inr none

private def updAllStepInvokeVirtual (st : UpdAllState) (_cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "getEmpty", .ext .composerCompanion :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "getTracer", .ext .traceDriver :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .tracer :: rest })
  | "isCategoryEnabled", .str _ :: .ext .tracer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.traceEnabled :: rest })
  | "beginSectionWithMetadata", _ :: _ :: .str name :: .str cat :: .ext .tracer :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.eventMetadataCloseable cat name) :: rest })
  | "dispatchToTraceSink", .ext (.eventMetadata _ _) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getLambda$-1161379260$ComposeLife_desktop_app", _ :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.composableLambda 3133588036 false .appEntry) :: rest })
  | _, _ => .inr none

private def updAllStepInvokeInterface (st : UpdAllState) (_cls method _desc : String) :
    Option UpdAllState ⊕ Option UpdAllVal :=
  match method, st.stack with
  | "shouldExecute", _ :: paramChanged :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := paramChanged :: rest })
  | "changed", _ :: .ext .composer :: rest
  | "changedInstance", _ :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
  | "rememberedValue", .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "updateRememberedValue", _ :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "consume", .ext .localClipboard :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.clipboard st.heap.clipboardId) :: rest })
  | "create", _ :: .ext .tracer :: .ext .desktopAppGraphCompanion :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.applicationGraph st.heap.initialAppGraphId) :: rest })
  | "create", _ :: .ext (.applicationGraph id) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uiGraph id) :: rest })
  | "close", .ext (.traceCloseable _) :: rest
  | "close", .ext .emptyCloseable :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getAppUpdatables", .ext (.applicationGraph _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.updatablesSet st.heap.appUpdatables) :: rest })
  | "getUiUpdatables", .ext (.uiGraph _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.updatablesSet st.heap.uiUpdatables) :: rest })
  | _, _ => .inr none

/-- Single unified, real-bytecode-chaining hook for `:desktop-app` updatables execution.
    Parameter `updCount` sizes the inner `supervisorScope` loop fuel (`26 * updCount + 60`). -/
def updAllHooks (updCount : Nat) : Jvm.JvmHooks UpdAllExt UpdAllHeap where
  beqRefExt := updBeqRefExt
  extDisjointFromHeap := updExtDisjointFromHeap
  stepNewClass := updStepNewClass
  checkCast := Jvm.defaultCheckCast updExtCheckCast
  isSubtypeOf := updIsSubtypeOf
  resolveStatic := updResolveStatic
  stepGetField := updAllStepGetField
  stepInvokeDynamic := updAllStepInvokeDynamic
  stepInvokeSpecial := updAllStepInvokeSpecial
  stepInvokeStatic := updAllStepInvokeStatic updCount
  stepInvokeVirtual := updAllStepInvokeVirtual
  stepInvokeInterface := updAllStepInvokeInterface

local instance (n : Nat) : Jvm.HasDefaultIsZero (updAllHooks n) := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero updInnerInitHooks := ⟨rfl⟩


/-! ### Heap-Append & Fast One-Step Lemmas -/

private abbrev updSome (st : Jvm.JvmState UpdAllExt UpdAllHeap) :
    Option (Jvm.JvmState UpdAllExt UpdAllHeap) := some st

private theorem updStepInvokeVirtual_inl (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (cls method desc : String) (st : UpdAllState) (res : Option UpdAllState)
    (hnonstd : Jvm.stepInvokeVirtualGeneric hooks st cls method desc =
      hooks.stepInvokeVirtual st cls method desc := by rfl)
    (h : hooks.stepInvokeVirtual st cls method desc = .inl res) :
    Jvm.stepInstr hooks (.invokevirtual cls method desc) st = .inl res := by
  unfold Jvm.stepInstr; dsimp only; rw [hnonstd, h]

private theorem updStepInvokeSpecial_inl (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (cls method desc : String) (st : UpdAllState) (res : Option UpdAllState)
    (hnonstd : Jvm.stepInvokeSpecialGeneric hooks st cls method desc =
      hooks.stepInvokeSpecial st cls method desc := by rfl)
    (h : hooks.stepInvokeSpecial st cls method desc = .inl res) :
    Jvm.stepInstr hooks (.invokespecial cls method desc) st = .inl res := by
  unfold Jvm.stepInstr; dsimp only; rw [hnonstd, h]

private theorem updStepInvokeStatic_inl (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (cls method desc : String) (st : UpdAllState) (res : Option UpdAllState)
    (hnonstd : Jvm.stepInvokeStaticGeneric hooks st cls method desc =
      hooks.stepInvokeStatic st cls method desc := by rfl)
    (h : hooks.stepInvokeStatic st cls method desc = .inl res) :
    Jvm.stepInstr hooks (.invokestatic cls method desc) st = .inl res := by
  unfold Jvm.stepInstr; dsimp only; rw [hnonstd, h]

private theorem updStepInvokeInterface_updatable_inl (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (st : UpdAllState) (res : Option UpdAllState)
    (h : hooks.stepInvokeInterface st "com/alexvanyo/composelife/updatable/Updatable"
      "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = .inl res) :
    Jvm.stepInstr hooks (.invokeinterface "com/alexvanyo/composelife/updatable/Updatable"
      "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") st = .inl res := by
  unfold Jvm.stepInstr; dsimp only; exact h

private theorem updList_getElem?_append_left {α : Type} (xs ys : List α) (x : α) :
    (xs ++ x :: ys)[xs.length]? = some x := by
  induction xs with
  | nil => rfl
  | cons _ tl _ => simp

private theorem updList_set_append_self {α : Type} (xs : List α) (x y : α) :
    (xs ++ [x]).set xs.length y = xs ++ [y] := by
  induction xs with
  | nil => rfl
  | cons _ tl ih => simp [ih]

private theorem updHeap_get?_append_left (xs ys : List (Jvm.HeapObj UpdAllExt))
    (x : Jvm.HeapObj UpdAllExt) :
    ({ objects := Array.mk (xs ++ x :: ys), statics := [] } : Jvm.JvmHeap UpdAllExt).get? xs.length =
      some x := by
  simp [Jvm.JvmHeap.get?]

private theorem updHeap_get?_append_self (xs : List (Jvm.HeapObj UpdAllExt))
    (x : Jvm.HeapObj UpdAllExt) :
    ({ objects := Array.mk (xs ++ [x]), statics := [] } : Jvm.JvmHeap UpdAllExt).get? xs.length =
      some x :=
  updHeap_get?_append_left xs [] x

private theorem updHeap_writeField_append_self (xs : List (Jvm.HeapObj UpdAllExt))
    (cls field : String) (fields : List (String × UpdAllVal)) (v : UpdAllVal) :
    ({ objects := Array.mk (xs ++ [.instance cls fields]), statics := [] } :
        Jvm.JvmHeap UpdAllExt).writeField xs.length field v =
      { objects := Array.mk (xs ++ [.instance cls ((field, v) :: fields.filter (fun p => p.1 != field))]),
        statics := [] } := by
  simp only [Jvm.JvmHeap.writeField, Jvm.JvmHeap.setFast, updList_getElem?_append_left xs [],
    updList_set_append_self]

private theorem updUpdateInstanceFieldInList_append_self
    (isSub : String → String → Bool) (owner field : String) (v : UpdAllVal)
    (xs : List (Jvm.HeapObj UpdAllExt)) (cls : String) (fields : List (String × UpdAllVal))
    (hmatch : (cls == owner || isSub cls owner) = true) :
    Jvm.updateInstanceFieldInList isSub owner field v (xs ++ [.instance cls fields]) xs.length =
      .updated (xs ++ [.instance cls ((field, v) :: fields.filter (fun p => p.1 != field))]) := by
  induction xs with
  | nil => simp [Jvm.updateInstanceFieldInList, hmatch]
  | cons _ tl ih => simp [Jvm.updateInstanceFieldInList, ih]

private theorem updStepFast_getfield_left (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls field desc : String)
    (xs ys : List (Jvm.HeapObj UpdAllExt)) (objCls : String) (fields : List (String × UpdAllVal))
    (restStk : List UpdAllVal) (loc : Nat → UpdAllVal) (hp : UpdAllHeap) (v : UpdAllVal)
    (hsub : (objCls == cls || hooks.isSubtypeOf objCls cls) = true)
    (hf : (fields.find? (fun p => p.1 == field)).map Prod.snd = some v) :
    let jh : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (xs ++ .instance objCls fields :: ys), statics := [] }
    Jvm.runJvmResFast hooks (f + 1) prog pc (.getfield cls field desc :: rest)
      { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := v :: restStk, locals := loc, jvmHeap := jh, heap := hp } := by
  intro jh
  have hget : jh.get? xs.length = some (.instance objCls fields) := updHeap_get?_append_left xs ys _
  have hstep :
      Jvm.stepInstr hooks (.getfield cls field desc)
        { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := v :: restStk, locals := loc, jvmHeap := jh, heap := hp }) := by
    unfold Jvm.stepInstr; dsimp only; rw [hget]; dsimp only; rw [hsub]; rw [hf]; rfl
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]
  rw [hstep]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_putfield_self (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls field desc : String)
    (xs : List (Jvm.HeapObj UpdAllExt)) (objCls : String)
    (fields newFields : List (String × UpdAllVal))
    (v : UpdAllVal) (restStk : List UpdAllVal) (loc : Nat → UpdAllVal) (hp : UpdAllHeap)
    (hsub : (objCls == cls || hooks.isSubtypeOf objCls cls) = true)
    (hnew : (field, Jvm.narrowForFieldDesc desc v) :: fields.filter (fun p => p.1 != field) = newFields) :
    let jh0 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (xs ++ [.instance objCls fields]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (xs ++ [.instance objCls newFields]), statics := [] }
    Jvm.runJvmResFast hooks (f + 1) prog pc (.putfield cls field desc :: rest)
      { pc := pc, stack := v :: .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh0, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := restStk, locals := loc, jvmHeap := jh1, heap := hp } := by
  intro jh0 jh1
  have hupd := updUpdateInstanceFieldInList_append_self hooks.isSubtypeOf cls field
    (Jvm.narrowForFieldDesc desc v) xs objCls fields hsub
  rw [hnew] at hupd
  have hstep :
      Jvm.stepInstr hooks (.putfield cls field desc)
        { pc := pc, stack := v :: .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh0, heap := hp } =
      .inl (some { pc := pc + 1, stack := restStk, locals := loc, jvmHeap := jh1, heap := hp }) := by
    unfold Jvm.stepInstr; dsimp only [jh0]; rw [hupd]
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]
  rw [hstep]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_checkcast_self (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (targetCls : String)
    (xs : List (Jvm.HeapObj UpdAllExt)) (objCls : String) (fields : List (String × UpdAllVal))
    (restStk : List UpdAllVal) (loc : Nat → UpdAllVal) (hp : UpdAllHeap)
    (hmatch : (targetCls == objCls || targetCls == "java/lang/Object" ||
      hooks.isSubtypeOf objCls targetCls) = true) :
    let jh : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (xs ++ [.instance objCls fields]), statics := [] }
    Jvm.runJvmResFast hooks (f + 1) prog pc (.checkcast targetCls :: rest)
      { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } := by
  intro jh
  have hget : jh.get? xs.length = some (.instance objCls fields) := updHeap_get?_append_self xs _
  have hcc : Jvm.evalCheckCast hooks jh targetCls (.heapRef xs.length) = some (.heapRef xs.length) := by
    unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hget]; simp only [Jvm.HeapObj.matchesType, hmatch, ↓reduceIte]
  have hstep :
      Jvm.stepInstr hooks (.checkcast targetCls)
        { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp }) := by
    unfold Jvm.stepInstr; dsimp only; rw [hcc]
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]
  rw [hstep]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepWH_checkcast_self (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (handlers : List Jvm.JvmExceptionHandler)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (targetCls : String)
    (xs : List (Jvm.HeapObj UpdAllExt)) (objCls : String) (fields : List (String × UpdAllVal))
    (restStk : List UpdAllVal) (loc : Nat → UpdAllVal) (hp : UpdAllHeap)
    (hmatch : (targetCls == objCls || targetCls == "java/lang/Object" ||
      hooks.isSubtypeOf objCls targetCls) = true) :
    let jh : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (xs ++ [.instance objCls fields]), statics := [] }
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (f + 1) prog pc
      (.checkcast targetCls :: rest)
      { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) f prog (pc + 1) rest
      { pc := pc + 1, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } := by
  intro jh
  have hget : jh.get? xs.length = some (.instance objCls fields) := updHeap_get?_append_self xs _
  have hcc : Jvm.evalCheckCast hooks jh targetCls (.heapRef xs.length) = some (.heapRef xs.length) := by
    unfold Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
    dsimp only; rw [hget]; simp only [Jvm.HeapObj.matchesType, hmatch, ↓reduceIte]
  have hstep :
      Jvm.stepInstr hooks (.checkcast targetCls)
        { pc := pc, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := .heapRef xs.length :: restStk, locals := loc, jvmHeap := jh, heap := hp }) := by
    unfold Jvm.stepInstr; dsimp only; rw [hcc]
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  dsimp only [Jvm.isBranchInstr, Jvm.canThrowInstr]
  rw [hstep]
  simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_invokespecial (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokespecial cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokespecial cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_invokestatic (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokestatic cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_invokevirtual (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokevirtual cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokevirtual cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepFast_invokeinterface (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokeinterface cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResFast hooks (f + 1) prog pc (.invokeinterface cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResFast hooks f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResFast
  dsimp only [Jvm.isBranchInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepWH_invokespecial (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (handlers : List Jvm.JvmExceptionHandler)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokespecial cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (f + 1) prog pc
      (.invokespecial cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  dsimp only [Jvm.isBranchInstr, Jvm.canThrowInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

private theorem updStepWH_invokestatic (hooks : Jvm.JvmHooks UpdAllExt UpdAllHeap)
    (handlers : List Jvm.JvmExceptionHandler)
    (f pc : Nat) (prog rest : List Jvm.JvmInstr) (cls method desc : String)
    (stk stk' : List UpdAllVal) (loc : Nat → UpdAllVal) (jh jh' : Jvm.JvmHeap UpdAllExt)
    (hp hp' : UpdAllHeap)
    (hstep : Jvm.stepInstr hooks (.invokestatic cls method desc)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
      .inl (some { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' })) :
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) (f + 1) prog pc
      (.invokestatic cls method desc :: rest)
      { pc := pc, stack := stk, locals := loc, jvmHeap := jh, heap := hp } =
    Jvm.runJvmResWithHandlersFast hooks handlers (fun _ _ => none) f prog (pc + 1) rest
      { pc := pc + 1, stack := stk', locals := loc, jvmHeap := jh', heap := hp' } := by
  conv => lhs; unfold Jvm.runJvmResWithHandlersFast
  dsimp only [Jvm.isBranchInstr, Jvm.canThrowInstr]; rw [hstep]; simp only [Bool.false_eq_true, ↓reduceIte]

/-! ### Layer 4 Proofs: App & UI Launcher Coroutines on Symbolic Heap Prefix `objs` -/

private theorem updLeaf_appLauncher_init_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (cont : UpdAllVal) (hp : UpdAllHeap) :
    let jh0 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (objs ++ [.instance updClsAppUpdLauncher []]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (objs ++ [.instance updClsAppUpdLauncher
          [("label", .i32 0), ("$updatable", .ext (.updatable uid))]]), statics := [] }
    Jvm.runJvmResFast updLeafHooks 15
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
      0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
      (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp) =
      some (.unit, {
        pc := 7, stack := [],
        locals := (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp).locals,
        jvmHeap := jh1, heap := hp }) := by
  intro jh0 jh1
  let loc := (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp).locals
  let jhMid : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs ++ [.instance updClsAppUpdLauncher [("$updatable", .ext (.updatable uid))]]),
      statics := [] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp) =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        2 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 2)
        { pc := 2, stack := [.ext (.updatable uid), .heapRef objs.length],
          locals := loc, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  rw [hp0 13]
  have hd2 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 2 =
      .putfield updClsAppUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 3 := rfl
  rw [hd2, updStepFast_putfield_self updLeafHooks 12 2 _ _ updClsAppUpdLauncher "$updatable" _ objs
    updClsAppUpdLauncher [] [("$updatable", .ext (.updatable uid))] (.ext (.updatable uid)) [] loc hp
    (by decide) rfl]
  have hp3 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 3)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        3 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 3)
        { pc := 3, stack := [], locals := loc, jvmHeap := jhMid, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 6)
        { pc := 6, stack := [cont, .i32 2, .heapRef objs.length],
          locals := loc, jvmHeap := jhMid, heap := hp } := by
    dsimp only [loc, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  rw [hp3 9]
  have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 6 =
      .invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>" "(ILkotlin/coroutines/Continuation;)V" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog.drop 7 := rfl
  have hspec6 :
      Jvm.stepInstr updLeafHooks
        (.invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>" "(ILkotlin/coroutines/Continuation;)V")
        { pc := 6, stack := [cont, .i32 2, .heapRef objs.length],
          locals := loc, jvmHeap := jhMid, heap := hp } =
      .inl (some { pc := 7, stack := [], locals := loc, jvmHeap := jh1, heap := hp }) := by
    apply updStepInvokeSpecial_inl (hnonstd := rfl)
    change Sum.inl (updSome
      { pc := 7, stack := [], locals := loc,
        jvmHeap := jhMid.writeField objs.length "label" (.i32 0), heap := hp }) = _
    rw [updHeap_writeField_append_self]
    rfl
  rw [hd6, updStepFast_invokespecial updLeafHooks 8 6 _ _ _ _ _ _ _ _ _ _ _ _ hspec6]
  rfl

private theorem updLeaf_appLauncher_invokeSuspend_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsAppUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let obj1 : Jvm.HeapObj UpdAllExt :=
      .instance updClsAppUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj1]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLeafHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap = jh1 ∧
      endSt.heap = { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] } := by
  intro obj0 obj1 jh0 jh1
  let loc2 := Jvm.setLocal
    (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp).locals 2 (.ext .coroSuspended)
  let hp' : UpdAllHeap := { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp) =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 5)
        { pc := 5, stack := [.heapRef objs.length], locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 5 =
      .getfield updClsAppUpdLauncher "label" "I" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 6 := rfl
  have hp6 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6, stack := [.i32 0], locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        8 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 8)
        { pc := 8, stack := [.heapRef objs.length], locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd8 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 8 =
      .getfield updClsAppUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 9 := rfl
  have hp9 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 1)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        9 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 9)
        { pc := 9, stack := [.ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        10 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 10)
        { pc := 10, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd10 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 10 =
      .checkcast "kotlin/coroutines/Continuation" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 11 := rfl
  have hp11 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        11 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 11)
        { pc := 11, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        13 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 13)
        { pc := 13, stack := [.i32 1, .heapRef objs.length, .heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd13 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 13 =
      .putfield updClsAppUpdLauncher "label" "I" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 14 := rfl
  have hd14 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 14 =
      .invokeinterface "com/alexvanyo/composelife/updatable/Updatable" "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 15 := rfl
  have hupd14 :
      Jvm.stepInstr updLeafHooks
        (.invokeinterface "com/alexvanyo/composelife/updatable/Updatable" "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 14, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh1, heap := hp } =
      .inl (some { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1, heap := hp' }) := by
    apply updStepInvokeInterface_updatable_inl
    change (match jh1.get? objs.length with
      | some (.instance cls _) =>
        if cls == updClsAppUpdLauncher then
          Sum.inl (updSome
            { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1,
              heap := { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] } })
        else if cls == updClsUiUpdLauncher then
          Sum.inl (updSome
            { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1,
              heap := { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] } })
        else Sum.inl none
      | _ => Sum.inl none) = _
    dsimp only [jh1, obj1]
    rw [updHeap_get?_append_self]
    rfl
  have hp15 :
      Jvm.runJvmResFast updLeafHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        15 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog.drop 15)
        { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1, heap := hp' } =
      some (.ext .coroSuspended,
        { pc := 19, stack := [.ext .coroSuspended, .ext .coroSuspended],
          locals := loc2, jvmHeap := jh1, heap := hp' }) := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; jvm_rfl
  refine ⟨
    { pc := 19, stack := [.ext .coroSuspended, .ext .coroSuspended],
      locals := loc2, jvmHeap := jh1, heap := hp' }, ?_, rfl, rfl⟩
  rw [hp0 30, hd5]
  dsimp only [jh0, obj0]
  rw [updStepFast_getfield_left updLeafHooks 29 5 _ _ updClsAppUpdLauncher "label" "I" objs []
      updClsAppUpdLauncher _ [] loc2 hp (.i32 0) (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 29 _ 6 _ { pc := 6, stack := [.i32 0], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp6 27, hd8]
  dsimp only [jh0, obj0]
  rw [updStepFast_getfield_left updLeafHooks 26 8 _ _ updClsAppUpdLauncher "$updatable" _ objs []
      updClsAppUpdLauncher _ [] loc2 hp (.ext (.updatable uid)) (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 26 _ 9 _ { pc := 9, stack := [.ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp9 25, hd10]
  dsimp only [jh0, obj0]
  rw [updStepFast_checkcast_self updLeafHooks 24 10 _ _ "kotlin/coroutines/Continuation" objs
      updClsAppUpdLauncher _ [.ext (.updatable uid)] loc2 hp (by decide)]
  change Jvm.runJvmResFast updLeafHooks 24 _ 11 _ { pc := 11, stack := [.heapRef objs.length, .ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp11 22, hd13]
  dsimp only [jh0, obj0]
  rw [updStepFast_putfield_self updLeafHooks 21 13 _ _ updClsAppUpdLauncher "label" "I" objs
      updClsAppUpdLauncher _ [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
      (.i32 1) [.heapRef objs.length, .ext (.updatable uid)] loc2 hp (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 21 _ 14 _ { pc := 14, stack := [.heapRef objs.length, .ext (.updatable uid)], locals := loc2, jvmHeap := jh1, heap := hp } = _
  rw [hd14, updStepFast_invokeinterface updLeafHooks 20 14 _ _ _ _ _ _ _ _ _ _ _ _ hupd14, hp15]

private theorem updLauncher_app_create_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (arg cont : UpdAllVal) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsAppUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0, obj0]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLauncherInitHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp) =
        some (.heapRef (objs.length + 1), endSt) ∧
      endSt.jvmHeap = jh1 ∧
      endSt.heap = hp := by
  intro obj0 jh0 jh1
  let loc0 := (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp).locals
  let objs' := objs ++ [obj0]
  have hlen : objs'.length = objs.length + 1 := by simp [objs']
  let jhAlloc : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs' ++ [.instance updClsAppUpdLauncher []]), statics := [] }
  let jhClone : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs' ++ [obj0]), statics := [] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLauncherInitHooks (f + 3)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp) =
      Jvm.runJvmResFast updLauncherInitHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        3 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 3)
        { pc := 3, stack := [.heapRef objs.length, .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } := by
    dsimp only [loc0, objs', jhAlloc, jh0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hjhAllocEq : jhAlloc =
      { objects := Array.mk (objs ++ obj0 :: [.instance updClsAppUpdLauncher []]), statics := [] } := by
    simp [jhAlloc, objs', List.append_assoc]
  have hd3 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 3 =
      .getfield updClsAppUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 4 := rfl
  have hp4 (f : Nat) :
      Jvm.runJvmResFast updLauncherInitHooks (f + 1)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        4 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 4)
        { pc := 4, stack := [.ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } =
      Jvm.runJvmResFast updLauncherInitHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 5)
        { pc := 5, stack := [cont, .ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } := by
    dsimp only [loc0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 5 =
      .invokespecial updClsAppUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 6 := rfl
  have hinit5 :
      Jvm.stepInstr updLauncherInitHooks
        (.invokespecial updClsAppUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V")
        { pc := 5, stack := [cont, .ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } =
      .inl (some { pc := 6, stack := [.heapRef objs'.length], locals := loc0, jvmHeap := jhClone, heap := hp }) := by
    apply updStepInvokeSpecial_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast updLeafHooks 15
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
      (updAllInit [(0, .heapRef objs'.length), (1, .ext (.updatable uid)), (2, cont)] jhAlloc hp) with
      | some (_, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [.heapRef objs'.length], locals := loc0,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [updLeaf_appLauncher_init_append objs' uid cont hp]
  have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 6 =
      .checkcast "kotlin/coroutines/Continuation" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog.drop 7 := rfl
  have hjh1Eq : jhClone = jh1 := by simp [jhClone, jh1, objs', List.append_assoc]
  refine ⟨{ pc := 7, stack := [.heapRef objs'.length], locals := loc0, jvmHeap := jhClone, heap := hp },
    ?_, hjh1Eq, rfl⟩
  rw [hp0 17, hjhAllocEq, hd3]
  dsimp only [obj0]
  rw [updStepFast_getfield_left updLauncherInitHooks 16 3 _ _ updClsAppUpdLauncher "$updatable" _ objs
      [.instance updClsAppUpdLauncher []] updClsAppUpdLauncher _
      [.heapRef objs'.length, .heapRef objs'.length] loc0 hp (.ext (.updatable uid)) (by decide) rfl]
  rw [← hjhAllocEq, hp4 15, hd5,
    updStepFast_invokespecial updLauncherInitHooks 14 5 _ _ _ _ _ _ _ _ _ _ _ _ hinit5,
    hd6]
  dsimp only [jhClone, obj0]
  rw [updStepFast_checkcast_self updLauncherInitHooks 13 6 _ _ "kotlin/coroutines/Continuation" objs'
      updClsAppUpdLauncher _ [] loc0 hp (by decide)]
  rw [← hlen]; rfl

private theorem updLauncher_app_invoke_1_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (scopeId contId : Nat) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsAppUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let obj1 : Jvm.HeapObj UpdAllExt :=
      .instance updClsAppUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh2 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0, obj1]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLauncherHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap = jh2 ∧
      endSt.heap = { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] } := by
  intro obj0 obj1 jh0 jh2
  let objs' := objs ++ [obj0]
  let hp' : UpdAllHeap := { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] }
  let jhClone : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs' ++ [obj0]), statics := [] }
  have hlen : objs.length + 1 = objs'.length := by simp [objs']
  obtain ⟨stCr, hCrRun, hCrJh, hCrHp⟩ :=
    updLauncher_app_create_append objs uid (.ext (.coroutineScope scopeId)) (.ext (.continuation contId)) hp
  obtain ⟨stSu, hSuRun, hSuJh, hSuHp⟩ :=
    updLeaf_appLauncher_invokeSuspend_append objs' uid hp
  have hjhCrEq : stCr.jvmHeap = jhClone := by rw [hCrJh]; simp [jhClone, objs', obj0, List.append_assoc]
  have hjh2Eq : ({ objects := Array.mk (objs' ++ [obj1]), statics := [] } : Jvm.JvmHeap UpdAllExt) = jh2 := by
    simp [jh2, objs', List.append_assoc]
  have hInvoke :
      ∃ endInv,
        Jvm.runJvmResFast updLauncherInvokeHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation contId))] jh0 hp) =
          some (.ext .coroSuspended, endInv) ∧
        endInv.jvmHeap = jh2 ∧
        endInv.heap = hp' := by
    let locI := (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
      (2, .ext (.continuation contId))] jh0 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast updLauncherInvokeHooks (f + 3)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation contId))] jh0 hp) =
        Jvm.runJvmResFast updLauncherInvokeHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          3 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 3)
          { pc := 3, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
            locals := locI, jvmHeap := jh0, heap := hp } := by
      dsimp only [locI, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd3 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 3 =
        .invokevirtual updClsAppUpdLauncher "create" "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 4 := rfl
    have hstep3 :
        Jvm.stepInstr updLauncherInvokeHooks
          (.invokevirtual updClsAppUpdLauncher "create" "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
          { pc := 3, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
            locals := locI, jvmHeap := jh0, heap := hp } =
        .inl (some { pc := 4, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast updLauncherInitHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 4, stack := [retVal], locals := locI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hCrRun]; dsimp only; rw [hlen, hjhCrEq, hCrHp]
    have hd4 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 4 =
        .checkcast updClsAppUpdLauncher ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 5 := rfl
    have hp5 (f : Nat) :
        Jvm.runJvmResFast updLauncherInvokeHooks (f + 1)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 5)
          { pc := 5, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } =
        Jvm.runJvmResFast updLauncherInvokeHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 6)
          { pc := 6, stack := [.unit, .heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } := by
      rfl
    have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 6 =
        .invokevirtual updClsAppUpdLauncher "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog.drop 7 := rfl
    have hstep6 :
        Jvm.stepInstr updLauncherInvokeHooks
          (.invokevirtual updClsAppUpdLauncher "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.unit, .heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } =
        .inl (some { pc := 7, stack := [.ext .coroSuspended], locals := locI, jvmHeap := jh2, heap := hp' }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast updLeafHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs'.length), (1, .unit)] jhClone hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 7, stack := [retVal], locals := locI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hSuRun]; dsimp only; rw [hSuJh, hjh2Eq, hSuHp]
    refine ⟨{ pc := 7, stack := [.ext .coroSuspended], locals := locI, jvmHeap := jh2, heap := hp' },
      ?_, rfl, rfl⟩
    rw [hp0 22, hd3, updStepFast_invokevirtual updLauncherInvokeHooks 21 3 _ _ _ _ _ _ _ _ _ _ _ _ hstep3,
      hd4]
    dsimp only [jhClone, obj0]
    rw [updStepFast_checkcast_self updLauncherInvokeHooks 20 4 _ _ updClsAppUpdLauncher objs'
        updClsAppUpdLauncher _ [] locI hp (by decide)]
    change Jvm.runJvmResFast updLauncherInvokeHooks 20 _ 5 _ { pc := 5, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } = _
    rw [hp5 19, hd6, updStepFast_invokevirtual updLauncherInvokeHooks 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
    rfl
  obtain ⟨endInv, hInvRun, hInvJh, hInvHp⟩ := hInvoke
  let loc1 := (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
    (2, .ext (.continuation contId))] jh0 hp).locals
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLauncherHooks (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) =
      Jvm.runJvmResFast updLauncherHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog.drop 5)
        { pc := 5, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
          locals := loc1, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc1, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog.drop 5 =
      .invokevirtual updClsAppUpdLauncher "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog.drop 6 := rfl
  have hstep5 :
      Jvm.stepInstr updLauncherHooks
        (.invokevirtual updClsAppUpdLauncher "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 5, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
          locals := loc1, jvmHeap := jh0, heap := hp } =
      .inl (some { pc := 6, stack := [.ext .coroSuspended], locals := loc1, jvmHeap := jh2, heap := hp' }) := by
    apply updStepInvokeVirtual_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast updLauncherInvokeHooks 25
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
      (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] jh0 hp) with
      | some (retVal, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [retVal], locals := loc1,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hInvRun]; dsimp only; rw [hInvJh, hInvHp]
  refine ⟨{ pc := 6, stack := [.ext .coroSuspended], locals := loc1, jvmHeap := jh2, heap := hp' },
    ?_, rfl, rfl⟩
  rw [hp0 20, hd5, updStepFast_invokevirtual updLauncherHooks 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
  rfl

/-! #### Exact Mirror for UI Launcher Coroutine (`$1$3$1$1$2$1$1$1$1`) -/

private theorem updLeaf_uiLauncher_init_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (cont : UpdAllVal) (hp : UpdAllHeap) :
    let jh0 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (objs ++ [.instance updClsUiUpdLauncher []]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (objs ++ [.instance updClsUiUpdLauncher
          [("label", .i32 0), ("$updatable", .ext (.updatable uid))]]), statics := [] }
    Jvm.runJvmResFast updLeafHooks 15
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
      0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
      (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp) =
      some (.unit, {
        pc := 7, stack := [],
        locals := (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp).locals,
        jvmHeap := jh1, heap := hp }) := by
  intro jh0 jh1
  let loc := (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp).locals
  let jhMid : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs ++ [.instance updClsUiUpdLauncher [("$updatable", .ext (.updatable uid))]]),
      statics := [] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable uid)), (2, cont)] jh0 hp) =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        2 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 2)
        { pc := 2, stack := [.ext (.updatable uid), .heapRef objs.length],
          locals := loc, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  rw [hp0 13]
  have hd2 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 2 =
      .putfield updClsUiUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 3 := rfl
  rw [hd2, updStepFast_putfield_self updLeafHooks 12 2 _ _ updClsUiUpdLauncher "$updatable" _ objs
    updClsUiUpdLauncher [] [("$updatable", .ext (.updatable uid))] (.ext (.updatable uid)) [] loc hp
    (by decide) rfl]
  have hp3 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 3)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        3 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 3)
        { pc := 3, stack := [], locals := loc, jvmHeap := jhMid, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 6)
        { pc := 6, stack := [cont, .i32 2, .heapRef objs.length],
          locals := loc, jvmHeap := jhMid, heap := hp } := by
    dsimp only [loc, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  rw [hp3 9]
  have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 6 =
      .invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>" "(ILkotlin/coroutines/Continuation;)V" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog.drop 7 := rfl
  have hspec6 :
      Jvm.stepInstr updLeafHooks
        (.invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>" "(ILkotlin/coroutines/Continuation;)V")
        { pc := 6, stack := [cont, .i32 2, .heapRef objs.length],
          locals := loc, jvmHeap := jhMid, heap := hp } =
      .inl (some { pc := 7, stack := [], locals := loc, jvmHeap := jh1, heap := hp }) := by
    apply updStepInvokeSpecial_inl (hnonstd := rfl)
    change Sum.inl (updSome
      { pc := 7, stack := [], locals := loc,
        jvmHeap := jhMid.writeField objs.length "label" (.i32 0), heap := hp }) = _
    rw [updHeap_writeField_append_self]
    rfl
  rw [hd6, updStepFast_invokespecial updLeafHooks 8 6 _ _ _ _ _ _ _ _ _ _ _ _ hspec6]
  rfl

private theorem updLeaf_uiLauncher_invokeSuspend_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let obj1 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj1]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLeafHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap = jh1 ∧
      endSt.heap = { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] } := by
  intro obj0 obj1 jh0 jh1
  let loc2 := Jvm.setLocal
    (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp).locals 2 (.ext .coroSuspended)
  let hp' : UpdAllHeap := { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs.length), (1, .unit)] jh0 hp) =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 5)
        { pc := 5, stack := [.heapRef objs.length], locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 5 =
      .getfield updClsUiUpdLauncher "label" "I" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 6 := rfl
  have hp6 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 6)
        { pc := 6, stack := [.i32 0], locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        8 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 8)
        { pc := 8, stack := [.heapRef objs.length], locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd8 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 8 =
      .getfield updClsUiUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 9 := rfl
  have hp9 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 1)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        9 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 9)
        { pc := 9, stack := [.ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        10 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 10)
        { pc := 10, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd10 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 10 =
      .checkcast "kotlin/coroutines/Continuation" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 11 := rfl
  have hp11 (f : Nat) :
      Jvm.runJvmResFast updLeafHooks (f + 2)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        11 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 11)
        { pc := 11, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } =
      Jvm.runJvmResFast updLeafHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        13 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 13)
        { pc := 13, stack := [.i32 1, .heapRef objs.length, .heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd13 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 13 =
      .putfield updClsUiUpdLauncher "label" "I" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 14 := rfl
  have hd14 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 14 =
      .invokeinterface "com/alexvanyo/composelife/updatable/Updatable" "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 15 := rfl
  have hupd14 :
      Jvm.stepInstr updLeafHooks
        (.invokeinterface "com/alexvanyo/composelife/updatable/Updatable" "update" "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 14, stack := [.heapRef objs.length, .ext (.updatable uid)],
          locals := loc2, jvmHeap := jh1, heap := hp } =
      .inl (some { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1, heap := hp' }) := by
    apply updStepInvokeInterface_updatable_inl
    change (match jh1.get? objs.length with
      | some (.instance cls _) =>
        if cls == updClsAppUpdLauncher then
          Sum.inl (updSome
            { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1,
              heap := { hp with updatedAppUpdatables := hp.updatedAppUpdatables ++ [uid] } })
        else if cls == updClsUiUpdLauncher then
          Sum.inl (updSome
            { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1,
              heap := { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] } })
        else Sum.inl none
      | _ => Sum.inl none) = _
    dsimp only [jh1, obj1]
    rw [updHeap_get?_append_self]
    rfl
  have hp15 :
      Jvm.runJvmResFast updLeafHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        15 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog.drop 15)
        { pc := 15, stack := [.ext .coroSuspended], locals := loc2, jvmHeap := jh1, heap := hp' } =
      some (.ext .coroSuspended,
        { pc := 19, stack := [.ext .coroSuspended, .ext .coroSuspended],
          locals := loc2, jvmHeap := jh1, heap := hp' }) := by
    dsimp only [loc2, updAllInit, Jvm.initJvmState, List.foldl]; jvm_rfl
  refine ⟨
    { pc := 19, stack := [.ext .coroSuspended, .ext .coroSuspended],
      locals := loc2, jvmHeap := jh1, heap := hp' }, ?_, rfl, rfl⟩
  rw [hp0 30, hd5]
  dsimp only [jh0, obj0]
  rw [updStepFast_getfield_left updLeafHooks 29 5 _ _ updClsUiUpdLauncher "label" "I" objs []
      updClsUiUpdLauncher _ [] loc2 hp (.i32 0) (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 29 _ 6 _ { pc := 6, stack := [.i32 0], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp6 27, hd8]
  dsimp only [jh0, obj0]
  rw [updStepFast_getfield_left updLeafHooks 26 8 _ _ updClsUiUpdLauncher "$updatable" _ objs []
      updClsUiUpdLauncher _ [] loc2 hp (.ext (.updatable uid)) (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 26 _ 9 _ { pc := 9, stack := [.ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp9 25, hd10]
  dsimp only [jh0, obj0]
  rw [updStepFast_checkcast_self updLeafHooks 24 10 _ _ "kotlin/coroutines/Continuation" objs
      updClsUiUpdLauncher _ [.ext (.updatable uid)] loc2 hp (by decide)]
  change Jvm.runJvmResFast updLeafHooks 24 _ 11 _ { pc := 11, stack := [.heapRef objs.length, .ext (.updatable uid)], locals := loc2, jvmHeap := jh0, heap := hp } = _
  rw [hp11 22, hd13]
  dsimp only [jh0, obj0]
  rw [updStepFast_putfield_self updLeafHooks 21 13 _ _ updClsUiUpdLauncher "label" "I" objs
      updClsUiUpdLauncher _ [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
      (.i32 1) [.heapRef objs.length, .ext (.updatable uid)] loc2 hp (by decide) rfl]
  change Jvm.runJvmResFast updLeafHooks 21 _ 14 _ { pc := 14, stack := [.heapRef objs.length, .ext (.updatable uid)], locals := loc2, jvmHeap := jh1, heap := hp } = _
  rw [hd14, updStepFast_invokeinterface updLeafHooks 20 14 _ _ _ _ _ _ _ _ _ _ _ _ hupd14, hp15]

private theorem updLauncher_ui_create_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (arg cont : UpdAllVal) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh1 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0, obj0]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLauncherInitHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp) =
        some (.heapRef (objs.length + 1), endSt) ∧
      endSt.jvmHeap = jh1 ∧
      endSt.heap = hp := by
  intro obj0 jh0 jh1
  let loc0 := (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp).locals
  let objs' := objs ++ [obj0]
  have hlen : objs'.length = objs.length + 1 := by simp [objs']
  let jhAlloc : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs' ++ [.instance updClsUiUpdLauncher []]), statics := [] }
  let jhClone : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk (objs' ++ [obj0]), statics := [] }
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLauncherInitHooks (f + 3)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, arg), (2, cont)] jh0 hp) =
      Jvm.runJvmResFast updLauncherInitHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        3 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 3)
        { pc := 3, stack := [.heapRef objs.length, .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } := by
    dsimp only [loc0, objs', jhAlloc, jh0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hjhAllocEq : jhAlloc =
      { objects := Array.mk (objs ++ obj0 :: [.instance updClsUiUpdLauncher []]), statics := [] } := by
    simp [jhAlloc, objs', List.append_assoc]
  have hd3 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 3 =
      .getfield updClsUiUpdLauncher "$updatable" "Lcom/alexvanyo/composelife/updatable/Updatable;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 4 := rfl
  have hp4 (f : Nat) :
      Jvm.runJvmResFast updLauncherInitHooks (f + 1)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        4 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 4)
        { pc := 4, stack := [.ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } =
      Jvm.runJvmResFast updLauncherInitHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 5)
        { pc := 5, stack := [cont, .ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } := by
    dsimp only [loc0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 5 =
      .invokespecial updClsUiUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 6 := rfl
  have hinit5 :
      Jvm.stepInstr updLauncherInitHooks
        (.invokespecial updClsUiUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V")
        { pc := 5, stack := [cont, .ext (.updatable uid), .heapRef objs'.length, .heapRef objs'.length],
          locals := loc0, jvmHeap := jhAlloc, heap := hp } =
      .inl (some { pc := 6, stack := [.heapRef objs'.length], locals := loc0, jvmHeap := jhClone, heap := hp }) := by
    apply updStepInvokeSpecial_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast updLeafHooks 15
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
      (updAllInit [(0, .heapRef objs'.length), (1, .ext (.updatable uid)), (2, cont)] jhAlloc hp) with
      | some (_, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [.heapRef objs'.length], locals := loc0,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [updLeaf_uiLauncher_init_append objs' uid cont hp]
  have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 6 =
      .checkcast "kotlin/coroutines/Continuation" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog.drop 7 := rfl
  have hjh1Eq : jhClone = jh1 := by simp [jhClone, jh1, objs', List.append_assoc]
  refine ⟨{ pc := 7, stack := [.heapRef objs'.length], locals := loc0, jvmHeap := jhClone, heap := hp },
    ?_, hjh1Eq, rfl⟩
  rw [hp0 17, hjhAllocEq, hd3]
  dsimp only [obj0]
  rw [updStepFast_getfield_left updLauncherInitHooks 16 3 _ _ updClsUiUpdLauncher "$updatable" _ objs
      [.instance updClsUiUpdLauncher []] updClsUiUpdLauncher _
      [.heapRef objs'.length, .heapRef objs'.length] loc0 hp (.ext (.updatable uid)) (by decide) rfl]
  rw [← hjhAllocEq, hp4 15, hd5,
    updStepFast_invokespecial updLauncherInitHooks 14 5 _ _ _ _ _ _ _ _ _ _ _ _ hinit5,
    hd6]
  dsimp only [jhClone, obj0]
  rw [updStepFast_checkcast_self updLauncherInitHooks 13 6 _ _ "kotlin/coroutines/Continuation" objs'
      updClsUiUpdLauncher _ [] loc0 hp (by decide)]
  rw [← hlen]; rfl

private theorem updLauncher_ui_invoke_1_append (objs : List (Jvm.HeapObj UpdAllExt))
    (uid : Nat) (scopeId contId : Nat) (hp : UpdAllHeap) :
    let obj0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable uid))]
    let obj1 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable uid))]
    let jh0 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0]), statics := [] }
    let jh2 : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs ++ [obj0, obj1]), statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast updLauncherHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) =
        some (.ext .coroSuspended, endSt) ∧
      endSt.jvmHeap = jh2 ∧
      endSt.heap = { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] } := by
  intro obj0 obj1 jh0 jh2
  let objs' := objs ++ [obj0]
  let hp' : UpdAllHeap := { hp with updatedUiUpdatables := hp.updatedUiUpdatables ++ [uid] }
  let jhClone : Jvm.JvmHeap UpdAllExt := { objects := Array.mk (objs' ++ [obj0]), statics := [] }
  have hlen : objs.length + 1 = objs'.length := by simp [objs']
  obtain ⟨stCr, hCrRun, hCrJh, hCrHp⟩ :=
    updLauncher_ui_create_append objs uid (.ext (.coroutineScope scopeId)) (.ext (.continuation contId)) hp
  obtain ⟨stSu, hSuRun, hSuJh, hSuHp⟩ :=
    updLeaf_uiLauncher_invokeSuspend_append objs' uid hp
  have hjhCrEq : stCr.jvmHeap = jhClone := by rw [hCrJh]; simp [jhClone, objs', obj0, List.append_assoc]
  have hjh2Eq : ({ objects := Array.mk (objs' ++ [obj1]), statics := [] } : Jvm.JvmHeap UpdAllExt) = jh2 := by
    simp [jh2, objs', List.append_assoc]
  have hInvoke :
      ∃ endInv,
        Jvm.runJvmResFast updLauncherInvokeHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation contId))] jh0 hp) =
          some (.ext .coroSuspended, endInv) ∧
        endInv.jvmHeap = jh2 ∧
        endInv.heap = hp' := by
    let locI := (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
      (2, .ext (.continuation contId))] jh0 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast updLauncherInvokeHooks (f + 3)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation contId))] jh0 hp) =
        Jvm.runJvmResFast updLauncherInvokeHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          3 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 3)
          { pc := 3, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
            locals := locI, jvmHeap := jh0, heap := hp } := by
      dsimp only [locI, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd3 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 3 =
        .invokevirtual updClsUiUpdLauncher "create" "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 4 := rfl
    have hstep3 :
        Jvm.stepInstr updLauncherInvokeHooks
          (.invokevirtual updClsUiUpdLauncher "create" "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
          { pc := 3, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
            locals := locI, jvmHeap := jh0, heap := hp } =
        .inl (some { pc := 4, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast updLauncherInitHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_create_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 4, stack := [retVal], locals := locI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hCrRun]; dsimp only; rw [hlen, hjhCrEq, hCrHp]
    have hd4 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 4 =
        .checkcast updClsUiUpdLauncher ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 5 := rfl
    have hp5 (f : Nat) :
        Jvm.runJvmResFast updLauncherInvokeHooks (f + 1)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 5)
          { pc := 5, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } =
        Jvm.runJvmResFast updLauncherInvokeHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 6)
          { pc := 6, stack := [.unit, .heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } := by
      rfl
    have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 6 =
        .invokevirtual updClsUiUpdLauncher "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog.drop 7 := rfl
    have hstep6 :
        Jvm.stepInstr updLauncherInvokeHooks
          (.invokevirtual updClsUiUpdLauncher "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.unit, .heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } =
        .inl (some { pc := 7, stack := [.ext .coroSuspended], locals := locI, jvmHeap := jh2, heap := hp' }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast updLeafHooks 35
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef objs'.length), (1, .unit)] jhClone hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 7, stack := [retVal], locals := locI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hSuRun]; dsimp only; rw [hSuJh, hjh2Eq, hSuHp]
    refine ⟨{ pc := 7, stack := [.ext .coroSuspended], locals := locI, jvmHeap := jh2, heap := hp' },
      ?_, rfl, rfl⟩
    rw [hp0 22, hd3, updStepFast_invokevirtual updLauncherInvokeHooks 21 3 _ _ _ _ _ _ _ _ _ _ _ _ hstep3,
      hd4]
    dsimp only [jhClone, obj0]
    rw [updStepFast_checkcast_self updLauncherInvokeHooks 20 4 _ _ updClsUiUpdLauncher objs'
        updClsUiUpdLauncher _ [] locI hp (by decide)]
    change Jvm.runJvmResFast updLauncherInvokeHooks 20 _ 5 _ { pc := 5, stack := [.heapRef objs'.length], locals := locI, jvmHeap := jhClone, heap := hp } = _
    rw [hp5 19, hd6, updStepFast_invokevirtual updLauncherInvokeHooks 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
    rfl
  obtain ⟨endInv, hInvRun, hInvJh, hInvHp⟩ := hInvoke
  let loc1 := (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
    (2, .ext (.continuation contId))] jh0 hp).locals
  have hp0 (f : Nat) :
      Jvm.runJvmResFast updLauncherHooks (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
          (2, .ext (.continuation contId))] jh0 hp) =
      Jvm.runJvmResFast updLauncherHooks f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog.drop 5)
        { pc := 5, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
          locals := loc1, jvmHeap := jh0, heap := hp } := by
    dsimp only [loc1, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog.drop 5 =
      .invokevirtual updClsUiUpdLauncher "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog.drop 6 := rfl
  have hstep5 :
      Jvm.stepInstr updLauncherHooks
        (.invokevirtual updClsUiUpdLauncher "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 5, stack := [.ext (.continuation contId), .ext (.coroutineScope scopeId), .heapRef objs.length],
          locals := loc1, jvmHeap := jh0, heap := hp } =
      .inl (some { pc := 6, stack := [.ext .coroSuspended], locals := loc1, jvmHeap := jh2, heap := hp' }) := by
    apply updStepInvokeVirtual_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast updLauncherInvokeHooks 25
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
      (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
        (2, .ext (.continuation contId))] jh0 hp) with
      | some (retVal, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [retVal], locals := loc1,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hInvRun]; dsimp only; rw [hInvJh, hInvHp]
  refine ⟨{ pc := 6, stack := [.ext .coroSuspended], locals := loc1, jvmHeap := jh2, heap := hp' },
    ?_, rfl, rfl⟩
  rw [hp0 20, hd5, updStepFast_invokevirtual updLauncherHooks 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
  rfl

/-! ### Layer 3 Proofs: Inner `supervisorScope` `forEach` Loops (Arbitrary `List Nat`) -/

private def updInnerLoopLocals (scopeId : Nat) (l0 l1 l3 l4 l6 l7 l8 : UpdAllVal) : Nat → UpdAllVal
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

private theorem updInnerLoopLocals_entry (selfAddr scopeId : Nat) (upds : List Nat) :
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef selfAddr)) 1 .unit)
      2 (.ext (.coroutineScope scopeId)))
      3 (.ext (.updatablesSet upds)))
      4 (.i32 0))
      5 (.ext .updatableIter) =
    updInnerLoopLocals scopeId (.heapRef selfAddr) .unit (.ext (.updatablesSet upds)) (.i32 0)
      .null .null .null := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

private theorem updInnerLoopLocals_step (scopeId : Nat) (l0 l1 l3 l4 l6 l7 l8 v6 v7 v8 : UpdAllVal) :
    Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
      (updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8) 6 v6) 7 v7) 8 v8 =
    updInnerLoopLocals scopeId l0 l1 l3 l4 v6 v7 v8 := by
  funext i
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> rfl

private theorem updInner_appLoop (scopeId : Nat) (upds : List Nat)
    (l0 l1 l3 l4 l6 l7 l8 : UpdAllVal) (objs : List (Jvm.HeapObj UpdAllExt))
    (hp : UpdAllHeap) (hrem : hp.iterRemaining = upds) :
    ∃ endSt endObjs,
      Jvm.runJvmResFast updInnerInitHooks (26 * upds.length + 40)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := Array.mk objs, statics := [] },
          heap := hp } =
        some (.unit, endSt) ∧
      endSt.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
      endSt.heap = { hp with
        iterRemaining := []
        updatedAppUpdatables := hp.updatedAppUpdatables ++ upds } := by
  induction upds generalizing l6 l7 l8 objs hp with
  | nil =>
    cases hp with
    | mk a u rem uapp uui pr sd te cc cb iag iws iwzs irs al tr wo =>
      simp only at hrem; subst hrem
      refine ⟨
        { pc := 48, stack := [.unit],
          locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := Array.mk objs, statics := [] },
          heap := ⟨a, u, [], uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩ },
        objs, ?_, rfl, by simp⟩
      jvm_rfl
  | cons u us ih =>
    cases hp with
    | mk a u_ rem uapp uui pr sd te cc cb iag iws iwzs irs al tr wo =>
      simp only at hrem; subst hrem
      let hp1 : UpdAllHeap := ⟨a, u_, us, uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩
      let hp2 : UpdAllHeap := { hp1 with updatedAppUpdatables := uapp ++ [u] }
      let locNext := updInnerLoopLocals scopeId l0 l1 l3 l4
        (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0)
      let obj0 : Jvm.HeapObj UpdAllExt :=
        .instance updClsAppUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable u))]
      let obj1 : Jvm.HeapObj UpdAllExt :=
        .instance updClsAppUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable u))]
      let jhAlloc : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [.instance updClsAppUpdLauncher []]), statics := [] }
      let jhInit : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [obj0]), statics := [] }
      let jhLaunched : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [obj0, obj1]), statics := [] }
      have hfuel : 26 * (u :: us).length + 40 = (26 * us.length + 40) + 26 := by simp; omega
      rw [hfuel]
      have hp20 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 18)
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
            { pc := 20, stack := [],
              locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
              jvmHeap := { objects := Array.mk objs, statics := [] },
              heap := ⟨a, u_, u :: us, uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩ } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            38 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 38)
            { pc := 38,
              stack := [.null, .ext (.updatable u), .heapRef objs.length, .heapRef objs.length,
                .null, .null, .ext (.coroutineScope scopeId)],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8)
                6 (.ext (.updatable u))) 7 (.ext (.updatable u))) 8 (.i32 0),
              jvmHeap := jhAlloc, heap := hp1 } := by
        rfl
      rw [hp20 ((26 * us.length + 40) + 8), updInnerLoopLocals_step]
      have hd38 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 38 =
          .invokespecial updClsAppUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 39 := rfl
      have hstep38 :
          Jvm.stepInstr updInnerInitHooks
            (.invokespecial updClsAppUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V")
            { pc := 38,
              stack := [.null, .ext (.updatable u), .heapRef objs.length, .heapRef objs.length,
                .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhAlloc, heap := hp1 } =
          .inl (some
            { pc := 39,
              stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 }) := by
        apply updStepInvokeSpecial_inl (hnonstd := rfl)
        change (match Jvm.runJvmResFast updLeafHooks 15
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_init_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable u)), (2, .null)] jhAlloc hp1) with
          | some (_, endSub) =>
            Sum.inl (updSome
              { pc := 39,
                stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
                locals := locNext, jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [updLeaf_appLauncher_init_append objs u .null hp1]
      rw [hd38, updStepFast_invokespecial updInnerInitHooks ((26 * us.length + 40) + 7) 38 _ _ _ _ _ _ _ _ _ _ _ _ hstep38]
      have hd39 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 39 =
          .checkcast "kotlin/jvm/functions/Function2" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 40 := rfl
      rw [hd39]
      dsimp only [jhInit, obj0]
      rw [updStepFast_checkcast_self updInnerInitHooks ((26 * us.length + 40) + 6) 39 _ _
        "kotlin/jvm/functions/Function2" objs updClsAppUpdLauncher _
        [.null, .null, .ext (.coroutineScope scopeId)] locNext hp1 (by decide)]
      rw [show ({ objects := Array.mk (objs ++ [.instance updClsAppUpdLauncher
          [("label", .i32 0), ("$updatable", .ext (.updatable u))]]), statics := [] } : Jvm.JvmHeap UpdAllExt) =
          jhInit from rfl]
      have hp40 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 2)
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            40 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 40)
            { pc := 40, stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            42 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 42)
            { pc := 42,
              stack := [.null, .i32 3, .heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } := by
        rfl
      rw [hp40 ((26 * us.length + 40) + 4)]
      have hd42 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 42 =
          .invokestatic "kotlinx/coroutines/BuildersKt" "launch$default"
            "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 43 := rfl
      obtain ⟨stL, hLRun, hLJh, hLHp⟩ := updLauncher_app_invoke_1_append objs u scopeId 2 hp1
      have hstep42 :
          Jvm.stepInstr updInnerInitHooks
            (.invokestatic "kotlinx/coroutines/BuildersKt" "launch$default"
              "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;")
            { pc := 42,
              stack := [.null, .i32 3, .heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } =
          .inl (some { pc := 43, stack := [.ext .job], locals := locNext, jvmHeap := jhLaunched, heap := hp2 }) := by
        apply updStepInvokeStatic_inl (hnonstd := rfl)
        change (match jhInit.get? objs.length with
          | some (.instance bcls _) =>
            if bcls == updClsAppUpdLauncher || bcls == updClsUiUpdLauncher then
              let invoke1Prog :=
                if bcls == updClsAppUpdLauncher then
                  ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
                else
                  ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
              match Jvm.runJvmResFast updLauncherHooks 25 invoke1Prog 0 invoke1Prog
                (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation 2))] jhInit hp1) with
              | some (_, endSub) =>
                Sum.inl (updSome
                  { pc := 43, stack := [.ext .job], locals := locNext,
                    jvmHeap := endSub.jvmHeap, heap := endSub.heap })
              | none => Sum.inl none
            else Sum.inl none
          | _ => Sum.inl none) = _
        have hget : jhInit.get? objs.length = some obj0 := updHeap_get?_append_self objs obj0
        rw [hget]
        dsimp only [obj0]
        change (match Jvm.runJvmResFast updLauncherHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation 2))] jhInit hp1) with
          | some (_, endSub) =>
            Sum.inl (updSome
              { pc := 43, stack := [.ext .job], locals := locNext,
                jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [hLRun]; dsimp only; rw [hLJh, hLHp]
      rw [hd42, updStepFast_invokestatic updInnerInitHooks ((26 * us.length + 40) + 3) 42 _ _ _ _ _ _ _ _ _ _ _ _ hstep42]
      have hp43 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 3)
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            43 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 43)
            { pc := 43, stack := [.ext .job], locals := locNext, jvmHeap := jhLaunched, heap := hp2 } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
            20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
            { pc := 20, stack := [], locals := locNext, jvmHeap := jhLaunched, heap := hp2 } := by
        rfl
      rw [hp43 (26 * us.length + 40)]
      obtain ⟨endSt, endObjs, hrun, hjh, hhp⟩ := ih
        (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0)
        (objs ++ [obj0, obj1]) hp2 rfl
      exact ⟨endSt, endObjs, hrun, hjh, by simpa [hp1, hp2, List.append_assoc] using hhp⟩

private theorem updInner_uiLoop (scopeId : Nat) (upds : List Nat)
    (l0 l1 l3 l4 l6 l7 l8 : UpdAllVal) (objs : List (Jvm.HeapObj UpdAllExt))
    (hp : UpdAllHeap) (hrem : hp.iterRemaining = upds) :
    ∃ endSt endObjs,
      Jvm.runJvmResFast updInnerInitHooks (26 * upds.length + 40)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
        20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
        { pc := 20, stack := [],
          locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := Array.mk objs, statics := [] },
          heap := hp } =
        some (.unit, endSt) ∧
      endSt.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
      endSt.heap = { hp with
        iterRemaining := []
        updatedUiUpdatables := hp.updatedUiUpdatables ++ upds } := by
  induction upds generalizing l6 l7 l8 objs hp with
  | nil =>
    cases hp with
    | mk a u rem uapp uui pr sd te cc cb iag iws iwzs irs al tr wo =>
      simp only at hrem; subst hrem
      refine ⟨
        { pc := 48, stack := [.unit],
          locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
          jvmHeap := { objects := Array.mk objs, statics := [] },
          heap := ⟨a, u, [], uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩ },
        objs, ?_, rfl, by simp⟩
      jvm_rfl
  | cons u us ih =>
    cases hp with
    | mk a u_ rem uapp uui pr sd te cc cb iag iws iwzs irs al tr wo =>
      simp only at hrem; subst hrem
      let hp1 : UpdAllHeap := ⟨a, u_, us, uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩
      let hp2 : UpdAllHeap := { hp1 with updatedUiUpdatables := uui ++ [u] }
      let locNext := updInnerLoopLocals scopeId l0 l1 l3 l4
        (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0)
      let obj0 : Jvm.HeapObj UpdAllExt :=
        .instance updClsUiUpdLauncher [("label", .i32 0), ("$updatable", .ext (.updatable u))]
      let obj1 : Jvm.HeapObj UpdAllExt :=
        .instance updClsUiUpdLauncher [("label", .i32 1), ("$updatable", .ext (.updatable u))]
      let jhAlloc : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [.instance updClsUiUpdLauncher []]), statics := [] }
      let jhInit : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [obj0]), statics := [] }
      let jhLaunched : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk (objs ++ [obj0, obj1]), statics := [] }
      have hfuel : 26 * (u :: us).length + 40 = (26 * us.length + 40) + 26 := by simp; omega
      rw [hfuel]
      have hp20 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 18)
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
            { pc := 20, stack := [],
              locals := updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8,
              jvmHeap := { objects := Array.mk objs, statics := [] },
              heap := ⟨a, u_, u :: us, uapp, uui, pr, sd, te, cc, cb, iag, iws, iwzs, irs, al, tr, wo⟩ } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            38 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 38)
            { pc := 38,
              stack := [.null, .ext (.updatable u), .heapRef objs.length, .heapRef objs.length,
                .null, .null, .ext (.coroutineScope scopeId)],
              locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
                (updInnerLoopLocals scopeId l0 l1 l3 l4 l6 l7 l8)
                6 (.ext (.updatable u))) 7 (.ext (.updatable u))) 8 (.i32 0),
              jvmHeap := jhAlloc, heap := hp1 } := by
        rfl
      rw [hp20 ((26 * us.length + 40) + 8), updInnerLoopLocals_step]
      have hd38 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 38 =
          .invokespecial updClsUiUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 39 := rfl
      have hstep38 :
          Jvm.stepInstr updInnerInitHooks
            (.invokespecial updClsUiUpdLauncher "<init>" "(Lcom/alexvanyo/composelife/updatable/Updatable;Lkotlin/coroutines/Continuation;)V")
            { pc := 38,
              stack := [.null, .ext (.updatable u), .heapRef objs.length, .heapRef objs.length,
                .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhAlloc, heap := hp1 } =
          .inl (some
            { pc := 39,
              stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 }) := by
        apply updStepInvokeSpecial_inl (hnonstd := rfl)
        change (match Jvm.runJvmResFast updLeafHooks 15
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_init_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.updatable u)), (2, .null)] jhAlloc hp1) with
          | some (_, endSub) =>
            Sum.inl (updSome
              { pc := 39,
                stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
                locals := locNext, jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [updLeaf_uiLauncher_init_append objs u .null hp1]
      rw [hd38, updStepFast_invokespecial updInnerInitHooks ((26 * us.length + 40) + 7) 38 _ _ _ _ _ _ _ _ _ _ _ _ hstep38]
      have hd39 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 39 =
          .checkcast "kotlin/jvm/functions/Function2" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 40 := rfl
      rw [hd39]
      dsimp only [jhInit, obj0]
      rw [updStepFast_checkcast_self updInnerInitHooks ((26 * us.length + 40) + 6) 39 _ _
        "kotlin/jvm/functions/Function2" objs updClsUiUpdLauncher _
        [.null, .null, .ext (.coroutineScope scopeId)] locNext hp1 (by decide)]
      rw [show ({ objects := Array.mk (objs ++ [.instance updClsUiUpdLauncher
          [("label", .i32 0), ("$updatable", .ext (.updatable u))]]), statics := [] } : Jvm.JvmHeap UpdAllExt) =
          jhInit from rfl]
      have hp40 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 2)
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            40 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 40)
            { pc := 40, stack := [.heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            42 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 42)
            { pc := 42,
              stack := [.null, .i32 3, .heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } := by
        rfl
      rw [hp40 ((26 * us.length + 40) + 4)]
      have hd42 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 42 =
          .invokestatic "kotlinx/coroutines/BuildersKt" "launch$default"
            "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 43 := rfl
      obtain ⟨stL, hLRun, hLJh, hLHp⟩ := updLauncher_ui_invoke_1_append objs u scopeId 2 hp1
      have hstep42 :
          Jvm.stepInstr updInnerInitHooks
            (.invokestatic "kotlinx/coroutines/BuildersKt" "launch$default"
              "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/CoroutineContext;Lkotlinx/coroutines/CoroutineStart;Lkotlin/jvm/functions/Function2;ILjava/lang/Object;)Lkotlinx/coroutines/Job;")
            { pc := 42,
              stack := [.null, .i32 3, .heapRef objs.length, .null, .null, .ext (.coroutineScope scopeId)],
              locals := locNext, jvmHeap := jhInit, heap := hp1 } =
          .inl (some { pc := 43, stack := [.ext .job], locals := locNext, jvmHeap := jhLaunched, heap := hp2 }) := by
        apply updStepInvokeStatic_inl (hnonstd := rfl)
        change (match jhInit.get? objs.length with
          | some (.instance bcls _) =>
            if bcls == updClsAppUpdLauncher || bcls == updClsUiUpdLauncher then
              let invoke1Prog :=
                if bcls == updClsAppUpdLauncher then
                  ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_1_prog
                else
                  ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
              match Jvm.runJvmResFast updLauncherHooks 25 invoke1Prog 0 invoke1Prog
                (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
                  (2, .ext (.continuation 2))] jhInit hp1) with
              | some (_, endSub) =>
                Sum.inl (updSome
                  { pc := 43, stack := [.ext .job], locals := locNext,
                    jvmHeap := endSub.jvmHeap, heap := endSub.heap })
              | none => Sum.inl none
            else Sum.inl none
          | _ => Sum.inl none) = _
        have hget : jhInit.get? objs.length = some obj0 := updHeap_get?_append_self objs obj0
        rw [hget]
        dsimp only [obj0]
        change (match Jvm.runJvmResFast updLauncherHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef objs.length), (1, .ext (.coroutineScope scopeId)),
            (2, .ext (.continuation 2))] jhInit hp1) with
          | some (_, endSub) =>
            Sum.inl (updSome
              { pc := 43, stack := [.ext .job], locals := locNext,
                jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [hLRun]; dsimp only; rw [hLJh, hLHp]
      rw [hd42, updStepFast_invokestatic updInnerInitHooks ((26 * us.length + 40) + 3) 42 _ _ _ _ _ _ _ _ _ _ _ _ hstep42]
      have hp43 (f : Nat) :
          Jvm.runJvmResFast updInnerInitHooks (f + 3)
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            43 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 43)
            { pc := 43, stack := [.ext .job], locals := locNext, jvmHeap := jhLaunched, heap := hp2 } =
          Jvm.runJvmResFast updInnerInitHooks f
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
            20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
            { pc := 20, stack := [], locals := locNext, jvmHeap := jhLaunched, heap := hp2 } := by
        rfl
      rw [hp43 (26 * us.length + 40)]
      obtain ⟨endSt, endObjs, hrun, hjh, hhp⟩ := ih
        (.ext (.updatable u)) (.ext (.updatable u)) (.i32 0)
        (objs ++ [obj0, obj1]) hp2 rfl
      exact ⟨endSt, endObjs, hrun, hjh, by simpa [hp1, hp2, List.append_assoc] using hhp⟩

/-! ### Layer 2 & 3 Composition: Outer `LaunchedEffect` -> `supervisorScope` -> `forEach` Loop -/

private theorem updOuter_app_chain (appUpds : List Nat) (hp : UpdAllHeap)
    (hinit : hp.updatedAppUpdatables = [])
    (o0 : Jvm.HeapObj UpdAllExt) :
    let jh0 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
        statics := [] }
    ∃ endSt endObjs,
      Jvm.runJvmResFast (updOuterHooks (26 * appUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
      endSt.heap = { hp with iterRemaining := [], updatedAppUpdatables := appUpds } := by
  intro jh0
  let hpDone : UpdAllHeap := { hp with iterRemaining := [], updatedAppUpdatables := appUpds }
  let jhInner4 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk [o0,
        .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))],
        .instance updClsAppUpdOuter [("label", .i32 1), ("$appUpdatables", .ext (.updatablesSet appUpds))],
        .instance updClsAppUpdInner [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))],
        .instance updClsAppUpdInner [("L$0", .ext (.coroutineScope 1)), ("label", .i32 0),
          ("$appUpdatables", .ext (.updatablesSet appUpds))]],
      statics := [] }
  have hInnerSusp :
      ∃ stIS endObjs,
        Jvm.runJvmResFast updInnerInitHooks (26 * appUpds.length + 60)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) =
          some (.unit, stIS) ∧
        stIS.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
        stIS.heap = hpDone := by
    have hfuel : 26 * appUpds.length + 60 = (26 * appUpds.length + 40) + 20 := by omega
    rw [hfuel]
    have hentry (f : Nat) :
        Jvm.runJvmResFast updInnerInitHooks (f + 20)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) =
        Jvm.runJvmResFast updInnerInitHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 4)) 1 .unit)
              2 (.ext (.coroutineScope 1)))
              3 (.ext (.updatablesSet appUpds)))
              4 (.i32 0))
              5 (.ext .updatableIter),
            jvmHeap := jhInner4,
            heap := { hp with iterRemaining := appUpds } } := by
      dsimp only [updAllInit, Jvm.initJvmState, List.foldl, jhInner4]; rfl
    rw [hentry (26 * appUpds.length + 40), updInnerLoopLocals_entry]
    obtain ⟨stIS, endObjs, hrun, hjh, hhp⟩ :=
      updInner_appLoop 1 appUpds (.heapRef 4) .unit (.ext (.updatablesSet appUpds)) (.i32 0)
        .null .null .null jhInner4.objects.toList { hp with iterRemaining := appUpds } rfl
    refine ⟨stIS, endObjs, hrun, hjh, ?_⟩
    simpa [hpDone, hinit] using hhp
  obtain ⟨stIS, endObjs, hISRun, hISJh, hISHp⟩ := hInnerSusp
  let jhEnd : Jvm.JvmHeap UpdAllExt := { objects := Array.mk endObjs, statics := [] }
  have hInnerInvoke1 :
      let jh3 : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk [o0,
            .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))],
            .instance updClsAppUpdOuter [("label", .i32 1), ("$appUpdatables", .ext (.updatablesSet appUpds))],
            .instance updClsAppUpdInner [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
          statics := [] }
      ∃ stI1,
        Jvm.runJvmResFast (updInnerHooks (26 * appUpds.length + 60)) 25
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
          some (.unit, stI1) ∧
        stI1.jvmHeap = jhEnd ∧
        stI1.heap = hpDone := by
    intro jh3
    have hInnerInv :
        ∃ stII,
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * appUpds.length + 60)) 25
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
            some (.unit, stII) ∧
          stII.jvmHeap = jhEnd ∧
          stII.heap = hpDone := by
      let locII := (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp).locals
      have hp0 (f : Nat) :
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * appUpds.length + 60)) (f + 6)
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * appUpds.length + 60)) f
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
            6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog.drop 6)
            { pc := 6, stack := [.unit, .heapRef 4], locals := locII, jvmHeap := jhInner4, heap := hp } := by
        dsimp only [locII, jh3, jhInner4, updAllInit, Jvm.initJvmState, List.foldl]; rfl
      have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog.drop 6 =
          .invokevirtual updClsAppUpdInner "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog.drop 7 := rfl
      have hstep6 :
          Jvm.stepInstr (updInnerInvokeHooks (26 * appUpds.length + 60))
            (.invokevirtual updClsAppUpdInner "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.unit, .heapRef 4], locals := locII, jvmHeap := jhInner4, heap := hp } =
          .inl (some { pc := 7, stack := [.unit], locals := locII, jvmHeap := jhEnd, heap := hpDone }) := by
        apply updStepInvokeVirtual_inl (hnonstd := rfl)
        change (match Jvm.runJvmResFast updInnerInitHooks (26 * appUpds.length + 60)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) with
          | some (retVal, endSub) =>
            Sum.inl (updSome
              { pc := 7, stack := [retVal], locals := locII,
                jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [hISRun]; dsimp only; rw [hISJh, hISHp]
      refine ⟨{ pc := 7, stack := [.unit], locals := locII, jvmHeap := jhEnd, heap := hpDone },
        ?_, rfl, rfl⟩
      rw [hp0 19, hd6, updStepFast_invokevirtual (updInnerInvokeHooks _) 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
      rfl
    obtain ⟨stII, hIIRun, hIIJh, hIIHp⟩ := hInnerInv
    let locI1 := (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updInnerHooks (26 * appUpds.length + 60)) (f + 5)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
        Jvm.runJvmResFast (updInnerHooks (26 * appUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
          5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog.drop 5)
          { pc := 5, stack := [.heapRef 2, .ext (.coroutineScope 1), .heapRef 3],
            locals := locI1, jvmHeap := jh3, heap := hp } := by
      dsimp only [locI1, jh3, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog.drop 5 =
        .invokevirtual updClsAppUpdInner "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog.drop 6 := rfl
    have hstep5 :
        Jvm.stepInstr (updInnerHooks (26 * appUpds.length + 60))
          (.invokevirtual updClsAppUpdInner "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.heapRef 2, .ext (.coroutineScope 1), .heapRef 3],
            locals := locI1, jvmHeap := jh3, heap := hp } =
        .inl (some { pc := 6, stack := [.unit], locals := locI1, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updInnerInvokeHooks (26 * appUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_prog
        (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 6, stack := [retVal], locals := locI1,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hIIRun]; dsimp only; rw [hIIJh, hIIHp]
    refine ⟨{ pc := 6, stack := [.unit], locals := locI1, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 20, hd5, updStepFast_invokevirtual (updInnerHooks _) 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
    rfl
  obtain ⟨stI1, hI1Run, hI1Jh, hI1Hp⟩ := hInnerInvoke1
  let jh2 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk [o0,
        .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))],
        .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
      statics := [] }
  have hOuterSusp :
      ∃ stOS,
        Jvm.runJvmResFast (updOuterInitHooks (26 * appUpds.length + 60)) 40
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) =
          some (.unit, stOS) ∧
        stOS.jvmHeap = jhEnd ∧
        stOS.heap = hpDone := by
    let locOS := Jvm.setLocal (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp).locals 2 (.ext .coroSuspended)
    let jh3 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))],
          .instance updClsAppUpdOuter [("label", .i32 1), ("$appUpdatables", .ext (.updatablesSet appUpds))],
          .instance updClsAppUpdInner [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
        statics := [] }
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updOuterInitHooks (26 * appUpds.length + 60)) (f + 19)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) =
        Jvm.runJvmResFast (updOuterInitHooks (26 * appUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          19 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog.drop 19)
          { pc := 19, stack := [.heapRef 2, .heapRef 3], locals := locOS, jvmHeap := jh3, heap := hp } := by
      dsimp only [locOS, jh2, jh3, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd19 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog.drop 19 =
        .invokestatic "kotlinx/coroutines/SupervisorKt" "supervisorScope"
          "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog.drop 20 := rfl
    have hstep19 :
        Jvm.stepInstr (updOuterInitHooks (26 * appUpds.length + 60))
          (.invokestatic "kotlinx/coroutines/SupervisorKt" "supervisorScope"
            "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 19, stack := [.heapRef 2, .heapRef 3], locals := locOS, jvmHeap := jh3, heap := hp } =
        .inl (some { pc := 20, stack := [.ext .coroCompleted], locals := locOS, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeStatic_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updInnerHooks (26 * appUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 20,
              stack := [(match retVal with | .unit => .ext .coroCompleted | v => v)],
              locals := locOS, jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hI1Run]; dsimp only; rw [hI1Jh, hI1Hp]
    have hp20 :
        Jvm.runJvmResFast (updOuterInitHooks (26 * appUpds.length + 60)) 20
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [.ext .coroCompleted], locals := locOS, jvmHeap := jhEnd, heap := hpDone } =
        some (.unit, { pc := 28, stack := [.unit], locals := locOS, jvmHeap := jhEnd, heap := hpDone }) := by
      dsimp only [locOS, updAllInit, Jvm.initJvmState, List.foldl]; jvm_rfl
    refine ⟨{ pc := 28, stack := [.unit], locals := locOS, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 21, hd19, updStepFast_invokestatic (updOuterInitHooks _) 20 19 _ _ _ _ _ _ _ _ _ _ _ _ hstep19, hp20]
  obtain ⟨stOS, hOSRun, hOSJh, hOSHp⟩ := hOuterSusp
  have hOuterInv :
      ∃ stOI,
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * appUpds.length + 60)) 25
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
          (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
          some (.unit, stOI) ∧
        stOI.jvmHeap = jhEnd ∧
        stOI.heap = hpDone := by
    let locOI := (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * appUpds.length + 60)) (f + 6)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
          (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * appUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
          6 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog.drop 6)
          { pc := 6, stack := [.unit, .heapRef 2], locals := locOI, jvmHeap := jh2, heap := hp } := by
      dsimp only [locOI, jh0, jh2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog.drop 6 =
        .invokevirtual updClsAppUpdOuter "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog.drop 7 := rfl
    have hstep6 :
        Jvm.stepInstr (updOuterInvokeHooks (26 * appUpds.length + 60))
          (.invokevirtual updClsAppUpdOuter "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.unit, .heapRef 2], locals := locOI, jvmHeap := jh2, heap := hp } =
        .inl (some { pc := 7, stack := [.unit], locals := locOI, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updOuterInitHooks (26 * appUpds.length + 60)) 40
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 7, stack := [retVal], locals := locOI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hOSRun]; dsimp only; rw [hOSJh, hOSHp]
    refine ⟨{ pc := 7, stack := [.unit], locals := locOI, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 19, hd6, updStepFast_invokevirtual (updOuterInvokeHooks _) 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
    rfl
  obtain ⟨stOI, hOIRun, hOIJh, hOIHp⟩ := hOuterInv
  let locO1 := (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp).locals
  have hp0 (f : Nat) :
      Jvm.runJvmResFast (updOuterHooks (26 * appUpds.length + 60)) (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
      Jvm.runJvmResFast (updOuterHooks (26 * appUpds.length + 60)) f
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog.drop 5)
        { pc := 5, stack := [.ext (.continuation 0), .ext (.coroutineScope 0), .heapRef 1],
          locals := locO1, jvmHeap := jh0, heap := hp } := by
    dsimp only [locO1, jh0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog.drop 5 =
      .invokevirtual updClsAppUpdOuter "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog.drop 6 := rfl
  have hstep5 :
      Jvm.stepInstr (updOuterHooks (26 * appUpds.length + 60))
        (.invokevirtual updClsAppUpdOuter "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 5, stack := [.ext (.continuation 0), .ext (.coroutineScope 0), .heapRef 1],
          locals := locO1, jvmHeap := jh0, heap := hp } =
      .inl (some { pc := 6, stack := [.unit], locals := locO1, jvmHeap := jhEnd, heap := hpDone }) := by
    apply updStepInvokeVirtual_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast (updOuterInvokeHooks (26 * appUpds.length + 60)) 25
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_prog
      (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) with
      | some (retVal, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [retVal], locals := locO1,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hOIRun]; dsimp only; rw [hOIJh, hOIHp]
  refine ⟨{ pc := 6, stack := [.unit], locals := locO1, jvmHeap := jhEnd, heap := hpDone },
    endObjs, ?_, rfl, rfl⟩
  rw [hp0 20, hd5, updStepFast_invokevirtual (updOuterHooks _) 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
  rfl

private theorem updOuter_ui_chain (uiUpds : List Nat) (hp : UpdAllHeap)
    (hinit : hp.updatedUiUpdatables = [])
    (o0 : Jvm.HeapObj UpdAllExt) :
    let jh0 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
        statics := [] }
    ∃ endSt endObjs,
      Jvm.runJvmResFast (updOuterHooks (26 * uiUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
      endSt.heap = { hp with iterRemaining := [], updatedUiUpdatables := uiUpds } := by
  intro jh0
  let hpDone : UpdAllHeap := { hp with iterRemaining := [], updatedUiUpdatables := uiUpds }
  let jhInner4 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk [o0,
        .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
        .instance updClsUiUpdOuter [("label", .i32 1), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
        .instance updClsUiUpdInner [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
        .instance updClsUiUpdInner [("L$0", .ext (.coroutineScope 1)), ("label", .i32 0),
          ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
      statics := [] }
  have hInnerSusp :
      ∃ stIS endObjs,
        Jvm.runJvmResFast updInnerInitHooks (26 * uiUpds.length + 60)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) =
          some (.unit, stIS) ∧
        stIS.jvmHeap = { objects := Array.mk endObjs, statics := [] } ∧
        stIS.heap = hpDone := by
    have hfuel : 26 * uiUpds.length + 60 = (26 * uiUpds.length + 40) + 20 := by omega
    rw [hfuel]
    have hentry (f : Nat) :
        Jvm.runJvmResFast updInnerInitHooks (f + 20)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) =
        Jvm.runJvmResFast updInnerInitHooks f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [],
            locals := Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (Jvm.setLocal (Jvm.setLocal (fun _ => .null) 0 (.heapRef 4)) 1 .unit)
              2 (.ext (.coroutineScope 1)))
              3 (.ext (.updatablesSet uiUpds)))
              4 (.i32 0))
              5 (.ext .updatableIter),
            jvmHeap := jhInner4,
            heap := { hp with iterRemaining := uiUpds } } := by
      dsimp only [updAllInit, Jvm.initJvmState, List.foldl, jhInner4]; rfl
    rw [hentry (26 * uiUpds.length + 40), updInnerLoopLocals_entry]
    obtain ⟨stIS, endObjs, hrun, hjh, hhp⟩ :=
      updInner_uiLoop 1 uiUpds (.heapRef 4) .unit (.ext (.updatablesSet uiUpds)) (.i32 0)
        .null .null .null jhInner4.objects.toList { hp with iterRemaining := uiUpds } rfl
    refine ⟨stIS, endObjs, hrun, hjh, ?_⟩
    simpa [hpDone, hinit] using hhp
  obtain ⟨stIS, endObjs, hISRun, hISJh, hISHp⟩ := hInnerSusp
  let jhEnd : Jvm.JvmHeap UpdAllExt := { objects := Array.mk endObjs, statics := [] }
  have hInnerInvoke1 :
      let jh3 : Jvm.JvmHeap UpdAllExt :=
        { objects := Array.mk [o0,
            .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
            .instance updClsUiUpdOuter [("label", .i32 1), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
            .instance updClsUiUpdInner [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
          statics := [] }
      ∃ stI1,
        Jvm.runJvmResFast (updInnerHooks (26 * uiUpds.length + 60)) 25
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
          some (.unit, stI1) ∧
        stI1.jvmHeap = jhEnd ∧
        stI1.heap = hpDone := by
    intro jh3
    have hInnerInv :
        ∃ stII,
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * uiUpds.length + 60)) 25
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
            0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
            (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
            some (.unit, stII) ∧
          stII.jvmHeap = jhEnd ∧
          stII.heap = hpDone := by
      let locII := (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp).locals
      have hp0 (f : Nat) :
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * uiUpds.length + 60)) (f + 6)
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
            0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
            (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
          Jvm.runJvmResFast (updInnerInvokeHooks (26 * uiUpds.length + 60)) f
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
            6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog.drop 6)
            { pc := 6, stack := [.unit, .heapRef 4], locals := locII, jvmHeap := jhInner4, heap := hp } := by
        dsimp only [locII, jh3, jhInner4, updAllInit, Jvm.initJvmState, List.foldl]; rfl
      have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog.drop 6 =
          .invokevirtual updClsUiUpdInner "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
            ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog.drop 7 := rfl
      have hstep6 :
          Jvm.stepInstr (updInnerInvokeHooks (26 * uiUpds.length + 60))
            (.invokevirtual updClsUiUpdInner "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
            { pc := 6, stack := [.unit, .heapRef 4], locals := locII, jvmHeap := jhInner4, heap := hp } =
          .inl (some { pc := 7, stack := [.unit], locals := locII, jvmHeap := jhEnd, heap := hpDone }) := by
        apply updStepInvokeVirtual_inl (hnonstd := rfl)
        change (match Jvm.runJvmResFast updInnerInitHooks (26 * uiUpds.length + 60)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog 0
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 4), (1, .unit)] jhInner4 hp) with
          | some (retVal, endSub) =>
            Sum.inl (updSome
              { pc := 7, stack := [retVal], locals := locII,
                jvmHeap := endSub.jvmHeap, heap := endSub.heap })
          | none => Sum.inl none) = _
        rw [hISRun]; dsimp only; rw [hISJh, hISHp]
      refine ⟨{ pc := 7, stack := [.unit], locals := locII, jvmHeap := jhEnd, heap := hpDone },
        ?_, rfl, rfl⟩
      rw [hp0 19, hd6, updStepFast_invokevirtual (updInnerInvokeHooks _) 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
      rfl
    obtain ⟨stII, hIIRun, hIIJh, hIIHp⟩ := hInnerInv
    let locI1 := (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updInnerHooks (26 * uiUpds.length + 60)) (f + 5)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
          (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) =
        Jvm.runJvmResFast (updInnerHooks (26 * uiUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
          5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog.drop 5)
          { pc := 5, stack := [.heapRef 2, .ext (.coroutineScope 1), .heapRef 3],
            locals := locI1, jvmHeap := jh3, heap := hp } := by
      dsimp only [locI1, jh3, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog.drop 5 =
        .invokevirtual updClsUiUpdInner "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog.drop 6 := rfl
    have hstep5 :
        Jvm.stepInstr (updInnerHooks (26 * uiUpds.length + 60))
          (.invokevirtual updClsUiUpdInner "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 5, stack := [.heapRef 2, .ext (.coroutineScope 1), .heapRef 3],
            locals := locI1, jvmHeap := jh3, heap := hp } =
        .inl (some { pc := 6, stack := [.unit], locals := locI1, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updInnerInvokeHooks (26 * uiUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_prog
        (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 6, stack := [retVal], locals := locI1,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hIIRun]; dsimp only; rw [hIIJh, hIIHp]
    refine ⟨{ pc := 6, stack := [.unit], locals := locI1, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 20, hd5, updStepFast_invokevirtual (updInnerHooks _) 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
    rfl
  obtain ⟨stI1, hI1Run, hI1Jh, hI1Hp⟩ := hInnerInvoke1
  let jh2 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk [o0,
        .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
        .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
      statics := [] }
  have hOuterSusp :
      ∃ stOS,
        Jvm.runJvmResFast (updOuterInitHooks (26 * uiUpds.length + 60)) 40
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) =
          some (.unit, stOS) ∧
        stOS.jvmHeap = jhEnd ∧
        stOS.heap = hpDone := by
    let locOS := Jvm.setLocal (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp).locals 2 (.ext .coroSuspended)
    let jh3 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
          .instance updClsUiUpdOuter [("label", .i32 1), ("$uiUpdatables", .ext (.updatablesSet uiUpds))],
          .instance updClsUiUpdInner [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
        statics := [] }
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updOuterInitHooks (26 * uiUpds.length + 60)) (f + 19)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) =
        Jvm.runJvmResFast (updOuterInitHooks (26 * uiUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          19 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog.drop 19)
          { pc := 19, stack := [.heapRef 2, .heapRef 3], locals := locOS, jvmHeap := jh3, heap := hp } := by
      dsimp only [locOS, jh2, jh3, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd19 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog.drop 19 =
        .invokestatic "kotlinx/coroutines/SupervisorKt" "supervisorScope"
          "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog.drop 20 := rfl
    have hstep19 :
        Jvm.stepInstr (updOuterInitHooks (26 * uiUpds.length + 60))
          (.invokestatic "kotlinx/coroutines/SupervisorKt" "supervisorScope"
            "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          { pc := 19, stack := [.heapRef 2, .heapRef 3], locals := locOS, jvmHeap := jh3, heap := hp } =
        .inl (some { pc := 20, stack := [.ext .coroCompleted], locals := locOS, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeStatic_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updInnerHooks (26 * uiUpds.length + 60)) 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invoke_1_prog
        (updAllInit [(0, .heapRef 3), (1, .ext (.coroutineScope 1)), (2, .heapRef 2)] jh3 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 20,
              stack := [(match retVal with | .unit => .ext .coroCompleted | v => v)],
              locals := locOS, jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hI1Run]; dsimp only; rw [hI1Jh, hI1Hp]
    have hp20 :
        Jvm.runJvmResFast (updOuterInitHooks (26 * uiUpds.length + 60)) 20
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
          20 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog.drop 20)
          { pc := 20, stack := [.ext .coroCompleted], locals := locOS, jvmHeap := jhEnd, heap := hpDone } =
        some (.unit, { pc := 28, stack := [.unit], locals := locOS, jvmHeap := jhEnd, heap := hpDone }) := by
      dsimp only [locOS, updAllInit, Jvm.initJvmState, List.foldl]; jvm_rfl
    refine ⟨{ pc := 28, stack := [.unit], locals := locOS, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 21, hd19, updStepFast_invokestatic (updOuterInitHooks _) 20 19 _ _ _ _ _ _ _ _ _ _ _ _ hstep19, hp20]
  obtain ⟨stOS, hOSRun, hOSJh, hOSHp⟩ := hOuterSusp
  have hOuterInv :
      ∃ stOI,
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * uiUpds.length + 60)) 25
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
          some (.unit, stOI) ∧
        stOI.jvmHeap = jhEnd ∧
        stOI.heap = hpDone := by
    let locOI := (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp).locals
    have hp0 (f : Nat) :
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * uiUpds.length + 60)) (f + 6)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
        Jvm.runJvmResFast (updOuterInvokeHooks (26 * uiUpds.length + 60)) f
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
          6 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog.drop 6)
          { pc := 6, stack := [.unit, .heapRef 2], locals := locOI, jvmHeap := jh2, heap := hp } := by
      dsimp only [locOI, jh0, jh2, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hd6 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog.drop 6 =
        .invokevirtual updClsUiUpdOuter "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;" ::
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog.drop 7 := rfl
    have hstep6 :
        Jvm.stepInstr (updOuterInvokeHooks (26 * uiUpds.length + 60))
          (.invokevirtual updClsUiUpdOuter "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
          { pc := 6, stack := [.unit, .heapRef 2], locals := locOI, jvmHeap := jh2, heap := hp } =
        .inl (some { pc := 7, stack := [.unit], locals := locOI, jvmHeap := jhEnd, heap := hpDone }) := by
      apply updStepInvokeVirtual_inl (hnonstd := rfl)
      change (match Jvm.runJvmResFast (updOuterInitHooks (26 * uiUpds.length + 60)) 40
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog 0
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invokeSuspend_prog
        (updAllInit [(0, .heapRef 2), (1, .unit)] jh2 hp) with
        | some (retVal, endSub) =>
          Sum.inl (updSome
            { pc := 7, stack := [retVal], locals := locOI,
              jvmHeap := endSub.jvmHeap, heap := endSub.heap })
        | none => Sum.inl none) = _
      rw [hOSRun]; dsimp only; rw [hOSJh, hOSHp]
    refine ⟨{ pc := 7, stack := [.unit], locals := locOI, jvmHeap := jhEnd, heap := hpDone },
      ?_, rfl, rfl⟩
    rw [hp0 19, hd6, updStepFast_invokevirtual (updOuterInvokeHooks _) 18 6 _ _ _ _ _ _ _ _ _ _ _ _ hstep6]
    rfl
  obtain ⟨stOI, hOIRun, hOIJh, hOIHp⟩ := hOuterInv
  let locO1 := (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp).locals
  have hp0 (f : Nat) :
      Jvm.runJvmResFast (updOuterHooks (26 * uiUpds.length + 60)) (f + 5)
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        0 ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) =
      Jvm.runJvmResFast (updOuterHooks (26 * uiUpds.length + 60)) f
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
        5 (ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog.drop 5)
        { pc := 5, stack := [.ext (.continuation 0), .ext (.coroutineScope 0), .heapRef 1],
          locals := locO1, jvmHeap := jh0, heap := hp } := by
    dsimp only [locO1, jh0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
  have hd5 : ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog.drop 5 =
      .invokevirtual updClsUiUpdOuter "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog.drop 6 := rfl
  have hstep5 :
      Jvm.stepInstr (updOuterHooks (26 * uiUpds.length + 60))
        (.invokevirtual updClsUiUpdOuter "invoke" "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        { pc := 5, stack := [.ext (.continuation 0), .ext (.coroutineScope 0), .heapRef 1],
          locals := locO1, jvmHeap := jh0, heap := hp } =
      .inl (some { pc := 6, stack := [.unit], locals := locO1, jvmHeap := jhEnd, heap := hpDone }) := by
    apply updStepInvokeVirtual_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast (updOuterInvokeHooks (26 * uiUpds.length + 60)) 25
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_prog
      (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh0 hp) with
      | some (retVal, endSub) =>
        Sum.inl (updSome
          { pc := 6, stack := [retVal], locals := locO1,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hOIRun]; dsimp only; rw [hOIJh, hOIHp]
  refine ⟨{ pc := 6, stack := [.unit], locals := locO1, jvmHeap := jhEnd, heap := hpDone },
    endObjs, ?_, rfl, rfl⟩
  rw [hp0 20, hd5, updStepFast_invokevirtual (updOuterHooks _) 19 5 _ _ _ _ _ _ _ _ _ _ _ _ hstep5]
  rfl

/-! ### Layer 1: Single-Trace End-to-End Public Theorems -/

private def updLambda0TailLocals (scopeId appGraphId : Nat) (f : Nat → UpdAllVal) : Nat → UpdAllVal
  | 0 => .ext (.applicationScope scopeId)
  | 1 => .ext .composer
  | 3 => .i32 4
  | 6 => .ext (.applicationGraph appGraphId)
  | n => f n

private theorem updLambda0_suffix (updCount scopeId appGraphId wsId storeId : Nat)
    (winSz : UInt64) (fuel : Nat) (hfuel : 120 ≤ fuel)
    (endObjs : List (Jvm.HeapObj UpdAllExt)) (f : Nat → UpdAllVal)
    (hp : UpdAllHeap)
    (hws : hp.initialWindowStateId = wsId)
    (hsz : hp.initialWindowSize = winSz)
    (hstore : hp.initialRetainedStoreId = storeId) :
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) fuel
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        244 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 244)
        { pc := 244, stack := [],
          locals := updLambda0TailLocals scopeId appGraphId f,
          jvmHeap := { objects := Array.mk endObjs, statics := [] },
          heap := hp } =
        some (.returned .unit, endSt) ∧
      endSt.heap.updatedAppUpdatables = hp.updatedAppUpdatables := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 120 := ⟨fuel - 120, by omega⟩
  cases hp with
  | mk a u rem uapp uui pr sd te cc cb iag iws iwzs irs al tr wo =>
    simp only at hws hsz hstore; rcases hws.symm with rfl; rcases hsz.symm with rfl; rcases hstore.symm with rfl
    let hp0 : UpdAllHeap := ⟨a, u, rem, uapp, uui, pr, sd, te, cc, cb, iag, wsId, winSz, storeId, al, tr, wo⟩
    let loc290 :=
      Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
        (Jvm.setLocal (Jvm.setLocal
          (updLambda0TailLocals scopeId appGraphId f)
          8 (.ext (.windowState wsId winSz)))
          9 (.ext (.retainedValuesStore storeId)))
          12 (.ext .composer))
          13 (.i32 1))
          14 (.i32 0))
          15 (.ext .composerEmpty))
          16 (.i32 0))
          17 (.i32 0)
    let jhAlloc : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (endObjs ++ [.instance updClsExitAppRef []]), statics := [] }
    let jhInit : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk (endObjs ++ [.instance updClsExitAppRef
          [("receiver", .ext (.applicationScope scopeId))]]), statics := [] }
    have hp244 (fl : Nat) :
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (fl + 41)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          244 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 244)
          { pc := 244, stack := [],
            locals := updLambda0TailLocals scopeId appGraphId f,
            jvmHeap := { objects := Array.mk endObjs, statics := [] },
            heap := hp0 } =
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) fl
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          290 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 290)
          { pc := 290,
            stack := [.ext (.applicationScope scopeId), .heapRef endObjs.length, .heapRef endObjs.length],
            locals := loc290, jvmHeap := jhAlloc, heap := hp0 } := by
      dsimp only [loc290, jhAlloc, hp0]; rfl
    have hd290 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 290 =
        .invokespecial updClsExitAppRef "<init>" "(Ljava/lang/Object;)V" ::
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 291 := rfl
    have hstep290 :
        Jvm.stepInstr (updAllHooks updCount)
          (.invokespecial updClsExitAppRef "<init>" "(Ljava/lang/Object;)V")
          { pc := 290,
            stack := [.ext (.applicationScope scopeId), .heapRef endObjs.length, .heapRef endObjs.length],
            locals := loc290, jvmHeap := jhAlloc, heap := hp0 } =
        .inl (some
          { pc := 291, stack := [.heapRef endObjs.length],
            locals := loc290, jvmHeap := jhInit, heap := hp0 }) := by
      apply updStepInvokeSpecial_inl (hnonstd := rfl)
      change Sum.inl (updSome
        { pc := 291, stack := [.heapRef endObjs.length], locals := loc290,
          jvmHeap := jhAlloc.writeField endObjs.length "receiver" (.ext (.applicationScope scopeId)),
          heap := hp0 }) = _
      rw [updHeap_writeField_append_self]
      rfl
    have hd291 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 291 =
        .checkcast "kotlin/reflect/KFunction" ::
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 292 := rfl
    let loc301 := Jvm.setLocal loc290 18 (.heapRef endObjs.length)
    have hp292 (fl : Nat) :
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (fl + 8)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          292 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 292)
          { pc := 292, stack := [.heapRef endObjs.length],
            locals := loc290, jvmHeap := jhInit, heap := hp0 } =
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) fl
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          301 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 301)
          { pc := 301, stack := [.heapRef endObjs.length],
            locals := loc301, jvmHeap := jhInit, heap := hp0 } := by
      dsimp only [loc301, loc290]; rfl
    have hd301 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 301 =
        .checkcast "kotlin/reflect/KFunction" ::
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 302 := rfl
    let loc312 := Jvm.setLocal (Jvm.setLocal loc301 11 (.heapRef endObjs.length))
      10 (.ext (.stateOfRef endObjs.length))
    have hp302 (fl : Nat) :
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (fl + 10)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          302 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 302)
          { pc := 302, stack := [.heapRef endObjs.length],
            locals := loc301, jvmHeap := jhInit, heap := hp0 } =
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) fl
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          312 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 312)
          { pc := 312, stack := [.heapRef endObjs.length],
            locals := loc312, jvmHeap := jhInit, heap := hp0 } := by
      dsimp only [loc312, loc301, loc290]; rfl
    have hd312 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 312 =
        .checkcast "kotlin/jvm/functions/Function0" ::
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 313 := rfl
    let hpFinal : UpdAllHeap :=
      { hp0 with
        windowOpened := some (.heapRef endObjs.length, "ComposeLife",
          .ext (.windowState wsId winSz),
          .ext (.composableLambda 3898529174 true (.windowContent endObjs.length storeId appGraphId wsId))) }
    have hp313 :
        Jvm.runJvmResWithHandlersFast (updAllHooks updCount)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (k + 57)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          313 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 313)
          { pc := 313, stack := [.heapRef endObjs.length],
            locals := loc312, jvmHeap := jhInit, heap := hp0 } =
        some (.returned .unit,
          { pc := 348, stack := [.unit], locals := loc312, jvmHeap := jhInit, heap := hpFinal }) := by
      dsimp only [loc312, loc301, loc290, hp0, hpFinal]; jvm_rfl
    refine ⟨{ pc := 348, stack := [.unit], locals := loc312, jvmHeap := jhInit, heap := hpFinal },
      ?_, rfl⟩
    rw [hp244 (k + 79), hd290,
      updStepWH_invokespecial (updAllHooks updCount) _ (k + 78) 290 _ _ _ _ _ _ _ _ _ _ _ _ hstep290,
      hd291]
    dsimp only [jhInit]
    rw [updStepWH_checkcast_self (updAllHooks updCount) _ (k + 77) 291 _ _ "kotlin/reflect/KFunction"
        endObjs updClsExitAppRef _ [] loc290 hp0 rfl]
    change Jvm.runJvmResWithHandlersFast (updAllHooks updCount) _ _ (k + 77) _ 292 _
      { pc := 292, stack := [.heapRef endObjs.length], locals := loc290, jvmHeap := jhInit, heap := hp0 } = _
    rw [hp292 (k + 69), hd301]
    dsimp only [jhInit]
    rw [updStepWH_checkcast_self (updAllHooks updCount) _ (k + 68) 301 _ _ "kotlin/reflect/KFunction"
        endObjs updClsExitAppRef _ [] loc301 hp0 rfl]
    change Jvm.runJvmResWithHandlersFast (updAllHooks updCount) _ _ (k + 68) _ 302 _
      { pc := 302, stack := [.heapRef endObjs.length], locals := loc301, jvmHeap := jhInit, heap := hp0 } = _
    rw [hp302 (k + 58), hd312]
    dsimp only [jhInit]
    rw [updStepWH_checkcast_self (updAllHooks updCount) _ (k + 57) 312 _ _ "kotlin/jvm/functions/Function0"
        endObjs updClsExitAppRef _ [] loc312 hp0 rfl]
    change Jvm.runJvmResWithHandlersFast (updAllHooks updCount) _ _ (k + 57) _ 313 _
      { pc := 313, stack := [.heapRef endObjs.length], locals := loc312, jvmHeap := jhInit, heap := hp0 } = _
    rw [hp313]

private theorem updLambda0_step243_and_finish (appUpds : List Nat) (scopeId appGraphId wsId storeId : Nat)
    (winSz : UInt64) (traceEnabled : Bool) (fuel : Nat) (hfuel : 121 ≤ fuel)
    (locA : Nat → UpdAllVal) (hloc : locA = updLambda0TailLocals scopeId appGraphId locA) :
    let hp0 : UpdAllHeap := {
      appUpdatables := appUpds
      traceEnabled := traceEnabled
      initialAppGraphId := appGraphId
      initialWindowStateId := wsId
      initialWindowSize := winSz
      initialRetainedStoreId := storeId }
    let o0 : Jvm.HeapObj UpdAllExt := .instance updClsAppGraphArgs []
    let jh243 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
        statics := [] }
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast (updAllHooks appUpds.length)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) fuel
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        243 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 243)
        { pc := 243, stack := [.i32 6, .ext .composer, .heapRef 1, .unit],
          locals := locA, jvmHeap := jh243, heap := hp0 } =
        some (.returned .unit, endSt) ∧
      endSt.heap.updatedAppUpdatables = appUpds ∧
      ∀ uid ∈ appUpds, uid ∈ endSt.heap.updatedAppUpdatables := by
  intro hp0 o0 jh243
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
  obtain ⟨stOuter, endObjs, hOuterRun, hOuterJh, hOuterHp⟩ :=
    updOuter_app_chain appUpds hp0 rfl o0
  let jhEnd : Jvm.JvmHeap UpdAllExt := { objects := Array.mk endObjs, statics := [] }
  let hpDone : UpdAllHeap := { hp0 with iterRemaining := [], updatedAppUpdatables := appUpds }
  have hd243 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 243 =
      .invokestatic "androidx/compose/runtime/EffectsKt" "LaunchedEffect"
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 244 := rfl
  have hstep243 :
      Jvm.stepInstr (updAllHooks appUpds.length)
        (.invokestatic "androidx/compose/runtime/EffectsKt" "LaunchedEffect"
          "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
        { pc := 243, stack := [.i32 6, .ext .composer, .heapRef 1, .unit],
          locals := locA, jvmHeap := jh243, heap := hp0 } =
      .inl (some { pc := 244, stack := [], locals := locA, jvmHeap := jhEnd, heap := hpDone }) := by
    apply updStepInvokeStatic_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast (updOuterHooks (26 * appUpds.length + 60)) 25
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_2_1_invoke_1_prog
      (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh243 hp0) with
      | some (_, endSub) =>
        Sum.inl (updSome
          { pc := 244, stack := [], locals := locA,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hOuterRun]; dsimp only; rw [hOuterJh, hOuterHp]
  obtain ⟨endSt, hSufRun, hSufUpd⟩ :=
    updLambda0_suffix appUpds.length scopeId appGraphId wsId storeId winSz f' (by omega)
      endObjs locA hpDone rfl rfl rfl
  refine ⟨endSt, ?_, hSufUpd, fun uid hmem => by rw [hSufUpd]; exact hmem⟩
  rw [hd243, updStepWH_invokestatic (updAllHooks appUpds.length) _ f' 243 _ _ _ _ _ _ _ _ _ _ _ _ hstep243, hloc]
  exact hSufRun

/-- **Single-trace end-to-end proof (`AppScope` updatables)**:
    Executing `ComposableSingletons$MainKt._get_lambda__1161379260_$lambda$0` with the single
    real-bytecode-chaining hook `updAllHooks appUpds.length` executes ALL 4 layers of lifted
    bytecode (`lambda_0` -> `LaunchedEffect` -> `$1$2$1` -> `supervisorScope` -> `$1$2$1$1`
    `forEach` loop -> `BuildersKt.launch$default` -> `$1$2$1$1$1$1` -> `Updatable.update(this)`)
    with ZERO stubbing between Kotlin methods, and proves that for ANY `appUpds : List Nat`,
    EVERY `uid ∈ appUpds` has its `update()` called (in exact iteration order). -/
theorem all_app_scope_updatables_have_update_called
    (appUpds : List Nat) (scopeId appGraphId wsId storeId : Nat)
    (winSz : UInt64) (traceEnabled : Bool) :
    let hp0 : UpdAllHeap := {
      appUpdatables := appUpds
      traceEnabled := traceEnabled
      initialAppGraphId := appGraphId
      initialWindowStateId := wsId
      initialWindowSize := winSz
      initialRetainedStoreId := storeId }
    ∃ endSt,
      Jvm.runJvmResWithHandlers (updAllHooks appUpds.length)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 500
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (updAllInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {} hp0) =
        some (.returned .unit, endSt) ∧
      endSt.heap.updatedAppUpdatables = appUpds ∧
      ∀ uid ∈ appUpds, uid ∈ endSt.heap.updatedAppUpdatables := by
  intro hp0
  let jh243 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk
        [.instance updClsAppGraphArgs [],
         .instance updClsAppUpdOuter [("label", .i32 0), ("$appUpdatables", .ext (.updatablesSet appUpds))]],
      statics := [] }
  cases traceEnabled
  · let locA := List.foldl (fun l (p : Nat × UpdAllVal) => Jvm.setLocal l p.1 p.2) (fun _ => .null)
      [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0),
       (3, .i32 0), (3, .i32 4), (4, .ext .traceDriver), (5, .ext .tracer),
       (7, .ext .tracer), (8, .str "startup"), (9, .str "createApplicationGraph"),
       (10, .null), (11, .i32 0), (13, .i32 0), (23, .ext .emptyCloseable),
       (21, .i32 0), (14, .ext (.applicationGraph appGraphId)), (6, .ext (.applicationGraph appGraphId)),
       (8, .ext .composer), (9, .bool true), (10, .i32 0), (11, .ext .composerEmpty),
       (12, .i32 0), (24, .ext (.applicationGraph appGraphId)), (13, .i32 0),
       (14, .ext (.lambdaFn (.appGraphDispose appGraphId))), (7, .ext (.lambdaFn (.appGraphDispose appGraphId))),
       (7, .ext (.updatablesSet appUpds)), (9, .ext .composer), (10, .bool true), (11, .i32 0),
       (12, .ext .composerEmpty), (13, .i32 0), (24, .unit), (14, .i32 0), (15, .heapRef 1), (8, .heapRef 1)]
    have hpre (f : Nat) :
        Jvm.runJvmResWithHandlersFast (updAllHooks appUpds.length)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (f + 175)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          0 ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          (updAllInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {} hp0) =
        Jvm.runJvmResWithHandlersFast (updAllHooks appUpds.length)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) f
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          243 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 243)
          { pc := 243, stack := [.i32 6, .ext .composer, .heapRef 1, .unit],
            locals := locA, jvmHeap := jh243, heap := hp0 } := by
      dsimp only [locA, jh243, hp0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hlocA : locA = updLambda0TailLocals scopeId appGraphId locA := by
      funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rfl
    obtain ⟨endSt, hRunFast, hEq, hMem⟩ :=
      updLambda0_step243_and_finish appUpds scopeId appGraphId wsId storeId winSz false 325 (by omega) locA hlocA
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl ((hpre 325).trans hRunFast), hEq, hMem⟩
  · let locA := List.foldl (fun l (p : Nat × UpdAllVal) => Jvm.setLocal l p.1 p.2) (fun _ => .null)
      [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0),
       (3, .i32 0), (3, .i32 4), (4, .ext .traceDriver), (5, .ext .tracer),
       (7, .ext .tracer), (8, .str "startup"), (9, .str "createApplicationGraph"),
       (10, .null), (11, .i32 0), (13, .i32 0), (14, .ext .tracer),
       (15, .str "startup"), (16, .str "createApplicationGraph"), (17, .null), (18, .i32 0), (19, .i32 0),
       (20, .ext (.eventMetadataCloseable "startup" "createApplicationGraph")),
       (21, .ext (.eventMetadata "startup" "createApplicationGraph")), (22, .i32 0),
       (21, .ext (.eventMetadata "startup" "createApplicationGraph")),
       (23, .ext (.traceCloseable "createApplicationGraph")),
       (21, .i32 0), (14, .ext (.applicationGraph appGraphId)), (6, .ext (.applicationGraph appGraphId)),
       (8, .ext .composer), (9, .bool true), (10, .i32 0), (11, .ext .composerEmpty),
       (12, .i32 0), (24, .ext (.applicationGraph appGraphId)), (13, .i32 0),
       (14, .ext (.lambdaFn (.appGraphDispose appGraphId))), (7, .ext (.lambdaFn (.appGraphDispose appGraphId))),
       (7, .ext (.updatablesSet appUpds)), (9, .ext .composer), (10, .bool true), (11, .i32 0),
       (12, .ext .composerEmpty), (13, .i32 0), (24, .unit), (14, .i32 0), (15, .heapRef 1), (8, .heapRef 1)]
    have hpre (f : Nat) :
        Jvm.runJvmResWithHandlersFast (updAllHooks appUpds.length)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) (f + 206)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          0 ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          (updAllInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {} hp0) =
        Jvm.runJvmResWithHandlersFast (updAllHooks appUpds.length)
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
          (fun _ _ => none) f
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
          243 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog.drop 243)
          { pc := 243, stack := [.i32 6, .ext .composer, .heapRef 1, .unit],
            locals := locA, jvmHeap := jh243, heap := hp0 } := by
      dsimp only [locA, jh243, hp0, updAllInit, Jvm.initJvmState, List.foldl]; rfl
    have hlocA : locA = updLambda0TailLocals scopeId appGraphId locA := by
      funext i; rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> rfl
    obtain ⟨endSt, hRunFast, hEq, hMem⟩ :=
      updLambda0_step243_and_finish appUpds scopeId appGraphId wsId storeId winSz true 294 (by omega) locA hlocA
    exact ⟨endSt, Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ rfl ((hpre 294).trans hRunFast), hEq, hMem⟩

private theorem updLambda5_step202_and_finish (uiUpds : List Nat) (appGraphId wsId cbId : Nat)
    (winSz : UInt64) (prefsRes : ResourceState LoadedPreferencesModel) (systemDark : Bool)
    (fuel : Nat) (hfuel : 30 ≤ fuel)
    (locA : Nat → UpdAllVal)
    (hloc1 : locA 1 = .ext (.windowState wsId winSz))
    (hloc2 : locA 2 = .ext .composer)
    (hloc5 : locA 5 = .ext (.uiGraph appGraphId)) :
    let hp0 : UpdAllHeap := {
      uiUpdatables := uiUpds
      prefsRes := prefsRes
      systemDark := systemDark
      clipboardId := cbId }
    let o0 : Jvm.HeapObj UpdAllExt :=
      .instance updClsUiGraphArgs
        [("clipboard", .ext (.clipboard cbId)), ("windowState", .ext (.windowState wsId winSz))]
    let jh202 : Jvm.JvmHeap UpdAllExt :=
      { objects := Array.mk [o0,
          .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
        statics := [] }
    ∃ endSt,
      Jvm.runJvmResFast (updAllHooks uiUpds.length) fuel
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        202 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog.drop 202)
        { pc := 202,
          stack := [.i32 0, .ext .composer, .heapRef 1, .ext (.updatablesSet uiUpds)],
          locals := locA, jvmHeap := jh202, heap := hp0 } =
        some (.unit, endSt) ∧
      endSt.heap.updatedUiUpdatables = uiUpds ∧
      ∀ uid ∈ uiUpds, uid ∈ endSt.heap.updatedUiUpdatables := by
  intro hp0 o0 jh202
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 30 := ⟨fuel - 30, by omega⟩
  obtain ⟨stOuter, endObjs, hOuterRun, hOuterJh, hOuterHp⟩ :=
    updOuter_ui_chain uiUpds hp0 rfl o0
  let jhEnd : Jvm.JvmHeap UpdAllExt := { objects := Array.mk endObjs, statics := [] }
  let hpDone : UpdAllHeap := { hp0 with iterRemaining := [], updatedUiUpdatables := uiUpds }
  have hd202 : ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog.drop 202 =
      .invokestatic "androidx/compose/runtime/EffectsKt" "LaunchedEffect"
        "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V" ::
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog.drop 203 := rfl
  have hstep202 :
      Jvm.stepInstr (updAllHooks uiUpds.length)
        (.invokestatic "androidx/compose/runtime/EffectsKt" "LaunchedEffect"
          "(Ljava/lang/Object;Lkotlin/jvm/functions/Function2;Landroidx/compose/runtime/Composer;I)V")
        { pc := 202,
          stack := [.i32 0, .ext .composer, .heapRef 1, .ext (.updatablesSet uiUpds)],
          locals := locA, jvmHeap := jh202, heap := hp0 } =
      .inl (some { pc := 203, stack := [], locals := locA, jvmHeap := jhEnd, heap := hpDone }) := by
    apply updStepInvokeStatic_inl (hnonstd := rfl)
    change (match Jvm.runJvmResFast (updOuterHooks (26 * uiUpds.length + 60)) 25
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog 0
      ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_invoke_1_prog
      (updAllInit [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))] jh202 hp0) with
      | some (_, endSub) =>
        Sum.inl (updSome
          { pc := 203, stack := [], locals := locA,
            jvmHeap := endSub.jvmHeap, heap := endSub.heap })
      | none => Sum.inl none) = _
    rw [hOuterRun]; dsimp only; rw [hOuterJh, hOuterHp]
  let locSuf : Nat → UpdAllVal := fun
    | 1 => .ext (.windowState wsId winSz)
    | 2 => .ext .composer
    | 5 => .ext (.uiGraph appGraphId)
    | n => locA n
  have hlocSuf : locA = locSuf := by
    funext i
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [locSuf, hloc1, hloc2, hloc5]
  let hpFinal : UpdAllHeap :=
    { hpDone with
      themeRendered := some (desktopThemeDark prefsRes systemDark,
        .ext (.composableLambda 2835513341 true (.themeContent appGraphId wsId))) }
  have hp203 :
      Jvm.runJvmResFast (updAllHooks uiUpds.length) (k + 29)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        203 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog.drop 203)
        { pc := 203, stack := [], locals := locSuf, jvmHeap := jhEnd, heap := hpDone } =
      some (.unit,
        { pc := 232, stack := [.unit],
          locals := Jvm.setLocal (Jvm.setLocal locSuf 7 (.ext (.uiGraph appGraphId))) 8 (.i32 0),
          jvmHeap := jhEnd, heap := hpFinal }) := by
    dsimp only [locSuf, hpDone, hpFinal, hp0]; rfl
  refine ⟨
    { pc := 232, stack := [.unit],
      locals := Jvm.setLocal (Jvm.setLocal locSuf 7 (.ext (.uiGraph appGraphId))) 8 (.i32 0),
      jvmHeap := jhEnd, heap := hpFinal }, ?_, rfl, fun uid hmem => hmem⟩
  rw [hd202, updStepFast_invokestatic (updAllHooks uiUpds.length) (k + 29) 202 _ _ _ _ _ _ _ _ _ _ _ _ hstep202,
    hlocSuf, hp203]

/-- **Single-trace end-to-end proof (`UiScope` updatables)**:
    Executing `ComposableSingletons$MainKt._get_lambda__1161379260_$lambda$0$5$1$0` with the single
    real-bytecode-chaining hook `updAllHooks uiUpds.length` executes ALL 4 layers of lifted
    bytecode (`lambda_0_5_1_0` -> `LaunchedEffect` -> `$1$3$1$1$2$1` -> `supervisorScope` ->
    `$1$3$1$1$2$1$1` `forEach` loop -> `BuildersKt.launch$default` -> `$1$3$1$1$2$1$1$1$1` ->
    `Updatable.update(this)`) with ZERO stubbing between Kotlin methods, and proves that for ANY
    `uiUpds : List Nat`, EVERY `uid ∈ uiUpds` has its `update()` called (in exact iteration order). -/
theorem all_ui_scope_updatables_have_update_called
    (uiUpds : List Nat) (appGraphId wsId cbId : Nat) (winSz : UInt64)
    (prefsRes : ResourceState LoadedPreferencesModel) (systemDark : Bool) :
    let hp0 : UpdAllHeap := {
      uiUpdatables := uiUpds
      prefsRes := prefsRes
      systemDark := systemDark
      clipboardId := cbId }
    ∃ endSt,
      Jvm.runJvmRes (updAllHooks uiUpds.length) 300
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (updAllInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 0)] {} hp0) =
        some (.unit, endSt) ∧
      endSt.heap.updatedUiUpdatables = uiUpds ∧
      ∀ uid ∈ uiUpds, uid ∈ endSt.heap.updatedUiUpdatables := by
  intro hp0
  let jh202 : Jvm.JvmHeap UpdAllExt :=
    { objects := Array.mk
        [.instance updClsUiGraphArgs
            [("clipboard", .ext (.clipboard cbId)), ("windowState", .ext (.windowState wsId winSz))],
         .instance updClsUiUpdOuter [("label", .i32 0), ("$uiUpdatables", .ext (.updatablesSet uiUpds))]],
      statics := [] }
  let locA := List.foldl (fun l (p : Nat × UpdAllVal) => Jvm.setLocal l p.1 p.2) (fun _ => .null)
    [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
     (2, .ext .composer), (3, .i32 0),
     (5, .ext .localClipboard), (6, .ext .composer), (7, .i32 0), (8, .i32 0),
     (9, .ext (.clipboard cbId)), (4, .ext (.clipboard cbId)),
     (7, .ext .composer), (8, .i32 1), (9, .i32 0), (10, .ext .composerEmpty),
     (11, .i32 0), (12, .i32 0), (13, .ext (.uiGraph appGraphId)),
     (6, .ext (.uiGraph appGraphId)), (5, .ext (.uiGraph appGraphId)),
     (7, .ext .composer), (8, .bool true), (9, .i32 0), (10, .ext .composerEmpty),
     (11, .i32 0), (15, .ext (.uiGraph appGraphId)), (12, .i32 0),
     (13, .ext (.lambdaFn (.uiGraphDispose appGraphId))), (6, .ext (.lambdaFn (.uiGraphDispose appGraphId))),
     (6, .ext (.updatablesSet uiUpds)), (8, .ext .composer), (9, .bool true), (10, .i32 0),
     (11, .ext .composerEmpty), (12, .i32 0), (15, .ext (.updatablesSet uiUpds)),
     (13, .i32 0), (14, .heapRef 1), (7, .heapRef 1)]
  have hpre (f : Nat) :
      Jvm.runJvmResFast (updAllHooks uiUpds.length) (f + 181)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        0 ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (updAllInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 0)] {} hp0) =
      Jvm.runJvmResFast (updAllHooks uiUpds.length) f
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        202 (ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog.drop 202)
        { pc := 202,
          stack := [.i32 0, .ext .composer, .heapRef 1, .ext (.updatablesSet uiUpds)],
          locals := locA, jvmHeap := jh202, heap := hp0 } := by
    dsimp only [locA, jh202, hp0, updAllInit, Jvm.initJvmState, List.foldl]; jvm_rfl
  obtain ⟨endSt, hRunFast, hEq, hMem⟩ :=
    updLambda5_step202_and_finish uiUpds appGraphId wsId cbId winSz prefsRes systemDark 119 (by omega)
      locA rfl rfl rfl
  exact ⟨endSt, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl ((hpre 119).trans hRunFast), hEq, hMem⟩

/-- **Combined Master Theorem**: Composes `MainKt.main` entry point with the single-trace
    end-to-end real-bytecode proofs for BOTH `AppScope` updatables (`all_app_scope_updatables_have_update_called`)
    and `UiScope` updatables (`all_ui_scope_updatables_have_update_called`) for ANY finite lists
    `appUpds uiUpds : List Nat`. -/
theorem all_app_and_ui_scope_updatables_have_update_called
    (appUpds uiUpds : List Nat)
    (scopeId appGraphId wsId storeId cbId : Nat)
    (winSz : UInt64)
    (prefsRes : ResourceState LoadedPreferencesModel)
    (systemDark traceEnabled : Bool) :
    (∃ stMain,
      Jvm.runJvmRes (updAllHooks 0) 25 MainKt_main_prog (updAllInit []) = some (.unit, stMain) ∧
      stMain.heap.applicationLaunched =
        some (0, .ext (.composableLambda 3133588036 false .appEntry), 1)) ∧
    (∃ stApp,
      Jvm.runJvmResWithHandlers (updAllHooks appUpds.length)
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 500
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (updAllInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {}
          { appUpdatables := appUpds
            traceEnabled := traceEnabled
            initialAppGraphId := appGraphId
            initialWindowStateId := wsId
            initialWindowSize := winSz
            initialRetainedStoreId := storeId }) =
        some (.returned .unit, stApp) ∧
      stApp.heap.updatedAppUpdatables = appUpds ∧
      ∀ uid ∈ appUpds, uid ∈ stApp.heap.updatedAppUpdatables) ∧
    (∃ stUi,
      Jvm.runJvmRes (updAllHooks uiUpds.length) 300
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (updAllInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 0)] {}
          { uiUpdatables := uiUpds
            prefsRes := prefsRes
            systemDark := systemDark
            clipboardId := cbId }) =
        some (.unit, stUi) ∧
      stUi.heap.updatedUiUpdatables = uiUpds ∧
      ∀ uid ∈ uiUpds, uid ∈ stUi.heap.updatedUiUpdatables) := by
  refine ⟨?_,
    all_app_scope_updatables_have_update_called appUpds scopeId appGraphId wsId storeId winSz traceEnabled,
    all_ui_scope_updatables_have_update_called uiUpds appGraphId wsId cbId winSz prefsRes systemDark⟩
  jvm_prove

end DesktopApp.KotlinJvmVerification

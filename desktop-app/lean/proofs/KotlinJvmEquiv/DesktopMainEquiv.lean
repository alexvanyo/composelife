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
import ComposeLife.UiApp.Contract
import proofs.KotlinJvmEquiv.DesktopMainHelpers
import proofs.KotlinJvmEquiv.DesktopUpdatableLaunchers

namespace DesktopApp.KotlinJvmVerification

open DesktopApp.KotlinJvmBytecode
open ComposeLife.DesktopApp.Model
open ComposeLife.UiApp.Contract
open ResourceState.Model
open Preferences.Model

set_option maxRecDepth 4096

/-! ### Domain Extension, Host State, and Fast JVM Hooks for `:desktop-app` (`Main.kt`) -/

private def dmClsSingletons : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt"

private def dmClsAppGraphDispose : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$_get_lambda__1161379260_$lambda$0$1$0$$inlined$onDispose$1"

private def dmClsUiGraphDispose : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$_get_lambda__1161379260_$lambda$0$5$1$0$1$0$$inlined$onDispose$1"

private def dmClsUiGraphArgs : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"

private def dmClsUiUpdatablesBlock : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$2$1"

private def dmClsAppUpdatablesBlock : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$2$1"

private def dmClsNavOwner : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$navigationEventDispatcherOwner$1$1"

private def dmClsAppGraphArgs : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1"

def dmClsExitAppRef : String :=
  "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$currentExitApplication$2$1"

private def dmClsNavDispatcher : String :=
  "androidx/navigationevent/NavigationEventDispatcher"

inductive DmLambdaTag where
  | appEntry
  | appGraphDispose (appGraphId : Nat)
  | uiGraphDispose (uiGraphId : Nat)
  | themeContent (uiGraphId windowStateId : Nat)
  | retainedStoreContent (appGraphId windowStateId : Nat)
  | compLocalContent (retainedStoreId appGraphId windowStateId : Nat)
  | windowContent (stateSlot retainedStoreId appGraphId windowStateId : Nat)

inductive DmExt where
  | composableSingletons
  | composer
  | composerCompanion
  | composerEmpty
  | localClipboard
  | localNavEventDispatcherOwner
  | emptyCloseable
  | desktopAppGraphCompanion
  | traceDriver
  | tracer
  | eventMetadataCloseable (category name : String)
  | eventMetadata (category name : String)
  | traceCloseable (name : String)
  | applicationScope (id : Nat)
  | frameWindowScope (id : Nat)
  | applicationGraph (id : Nat)
  | uiGraph (id : Nat)
  | composeLifeAppUi (id : Nat)
  | appUpdatables (id : Nat)
  | uiUpdatables (id : Nat)
  | clipboard (id : Nat)
  | windowState (id : Nat) (size : UInt64)
  | windowAdaptiveInfo (wscId : Nat)
  | windowSizeClass (wscId : Nat)
  | retainedValuesStore (id : Nat)
  | disposableEffectScope (id : Nat)
  | stateOfRef (addr : Nat)
  | providedNavOwner (ownerAddr : Nat)
  | lambdaFn (tag : DmLambdaTag)
  | onBackFallback (refAddr : Nat)
  | composableLambda (key : UInt32) (tracked : Bool) (tag : DmLambdaTag)

abbrev DmVal := Jvm.JvmVal DmExt

structure DmHeap where
  host : DesktopHostState := { initialDesktopHostState with
    appUpdatablesLaunched := false
    uiUpdatablesLaunched := false
    windowTitle := "" }
  prefsRes : ResourceState LoadedPreferencesModel := .loading
  systemDark : Bool := false
  traceEnabled : Bool := false
  composerChanged : Bool := true
  clipboardId : Nat := 7
  windowSizeClassId : Nat := 11
  initialAppGraphId : Nat := 1
  initialWindowStateId : Nat := 3
  initialWindowSize : UInt64 := 0x0320000002580000
  initialRetainedStoreId : Nat := 5
  mainCalled : Bool := false
  applicationLaunched : Option (UInt32 × DmVal × UInt32) := none
  lastFunRefMeta : Option (UInt32 × String × String × String) := none
  appGraphCreated : Option DmVal := none
  uiGraphCreated : Option DmVal := none
  appGraphDisposeRegistered : Option Nat := none
  uiGraphDisposeRegistered : Option Nat := none
  traceSectionsBegun : List (String × String) := []
  traceSectionsDispatched : List (String × String) := []
  traceSectionsClosed : List String := []
  emptyCloseablesClosed : Nat := 0
  disposableEffects : List (DmVal × DmVal) := []
  launchedEffects : List (DmVal × DmVal) := []
  windowOpened : Option (DmVal × String × DmVal × DmVal) := none
  compositionLocalProvided : Option (DmVal × DmVal) := none
  retainedValuesStoreProvided : Option (DmVal × DmVal) := none
  themeRendered : Option (Bool × DmVal) := none
  renderedAppUi : Option (Nat × Nat × UInt64) := none
  skippedToGroupEnd : Bool := false
  deriving Inhabited

abbrev DmState := Jvm.JvmState DmExt DmHeap

def dmInit (locals : List (Nat × DmVal))
    (jh : Jvm.JvmHeap DmExt := {})
    (hp : DmHeap := {}) : DmState :=
  Jvm.initJvmState locals .null hp jh

private def dmBeqRefExt : DmExt → DmExt → Option Bool
  | .composerEmpty, .composerEmpty => some true
  | .composerEmpty, _ => some false
  | _, .composerEmpty => some false
  | _, _ => none

private def dmExtDisjointFromHeap : DmExt → Bool
  | .composerEmpty => true
  | _ => false

private def dmIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "kotlin/reflect/KFunction" | "kotlin/jvm/functions/Function0" =>
    sub == dmClsExitAppRef
  | "androidx/compose/runtime/DisposableEffectResult" =>
    sub == dmClsAppGraphDispose || sub == dmClsUiGraphDispose
  | "com/alexvanyo/composelife/scopes/UiGraphArguments" =>
    sub == dmClsUiGraphArgs
  | "com/alexvanyo/composelife/scopes/ApplicationGraphArguments" =>
    sub == dmClsAppGraphArgs
  | "kotlin/jvm/functions/Function2" =>
    sub == dmClsUiUpdatablesBlock || sub == dmClsAppUpdatablesBlock
  | "androidx/navigationevent/NavigationEventDispatcherOwner" =>
    sub == dmClsNavOwner
  | _ => sub == sup

private def dmExtCheckCast (cls : String) (ext : DmExt) : Option DmVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider", .uiGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/DesktopUiGraph", .uiGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/DesktopUiGraph$Factory", .applicationGraph _ => some (.ext ext)
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Factory", .desktopAppGraphCompanion => some (.ext ext)
  | "androidx/compose/runtime/CompositionLocal", .localClipboard => some (.ext ext)
  | "androidx/compose/ui/platform/Clipboard", .clipboard _ => some (.ext ext)
  | "androidx/compose/runtime/retain/RetainedValuesStore", .retainedValuesStore _ => some (.ext ext)
  | "androidx/compose/ui/window/ApplicationScope", .applicationScope _ => some (.ext ext)
  | "java/lang/AutoCloseable", .emptyCloseable => some (.ext ext)
  | "java/lang/AutoCloseable", .traceCloseable _ => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .lambdaFn (.appGraphDispose _) => some (.ext ext)
  | "kotlin/jvm/functions/Function1", .lambdaFn (.uiGraphDispose _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .lambdaFn (.themeContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .lambdaFn (.retainedStoreContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .lambdaFn (.compLocalContent _ _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .composableLambda _ _ (.themeContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .composableLambda _ _ (.retainedStoreContent _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function2", .composableLambda _ _ (.compLocalContent _ _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .lambdaFn .appEntry => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .lambdaFn (.windowContent _ _ _ _) => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .composableLambda _ _ .appEntry => some (.ext ext)
  | "kotlin/jvm/functions/Function3", .composableLambda _ _ (.windowContent _ _ _ _) => some (.ext ext)
  | "androidx/navigationevent/OnBackCompletedFallback", .onBackFallback _ => some (.ext ext)
  | _, _ => none

private def dmResolveStatic (_st : DmState) (cls field _desc : String) : Option DmVal :=
  match field with
  | "INSTANCE" =>
    match cls with
    | "kotlin/Unit" => some .unit
    | "com/alexvanyo/composelife/ComposableSingletons$MainKt" => some (.ext .composableSingletons)
    | "androidx/navigationevent/compose/LocalNavigationEventDispatcherOwner" =>
      some (.ext .localNavEventDispatcherOwner)
    | "androidx/tracing/EmptyCloseable" => some (.ext .emptyCloseable)
    | _ => none
  | "Companion" =>
    match cls with
    | "androidx/compose/runtime/Composer" => some (.ext .composerCompanion)
    | "com/alexvanyo/composelife/DesktopApplicationGraph" => some (.ext .desktopAppGraphCompanion)
    | _ => none
  | "$stable" => some (.i32 8)
  | "lambda$-1161379260" => some .null
  | _ => none

private def dmStepNewClass (st : DmState) (cls : String) : Option DmState ⊕ Option DmVal :=
  let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
  .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := jh' })

private def dmStepGetField (st : DmState) (_cls field _desc : String) :
    Option DmState ⊕ Option DmVal :=
  match field, st.stack with
  | "metadata", .ext (.eventMetadataCloseable cat name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.eventMetadata cat name) :: rest })
  | "closeable", .ext (.eventMetadataCloseable _ name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.traceCloseable name) :: rest })
  | _, _ => .inr none

private def dmStepInvokeDynamic (st : DmState) (bsmKind _bsmArg desc : String) :
    Option DmState ⊕ Option DmVal :=
  match bsmKind with
  | "LambdaMetafactory" =>
    match desc.utf8ByteSize with
    | 34 => Jvm.stepInvokeDynamicPopN st 0 fun _ => .ext (.lambdaFn .appEntry)
    | 76 => Jvm.stepInvokeDynamicPopN st 1 fun caps =>
      match caps with
      | [.ext (.uiGraph id)] => .ext (.lambdaFn (.uiGraphDispose id))
      | _ => .ext (.lambdaFn (.uiGraphDispose 0))
    | 84 => Jvm.stepInvokeDynamicPopN st 1 fun caps =>
      match caps with
      | [.ext (.stateOfRef refAddr)] => .ext (.onBackFallback refAddr)
      | _ => .ext (.onBackFallback 0)
    | 85 => Jvm.stepInvokeDynamicPopN st 1 fun caps =>
      match caps with
      | [.ext (.applicationGraph id)] => .ext (.lambdaFn (.appGraphDispose id))
      | _ => .ext (.lambdaFn (.appGraphDispose 0))
    | 116 => Jvm.stepInvokeDynamicPopN st 2 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.uiGraph uiId)] =>
        .ext (.lambdaFn (.themeContent uiId wsId))
      | _ => .ext (.lambdaFn (.themeContent 0 0))
    | 125 => Jvm.stepInvokeDynamicPopN st 2 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.applicationGraph appId)] =>
        .ext (.lambdaFn (.retainedStoreContent appId wsId))
      | _ => .ext (.lambdaFn (.retainedStoreContent 0 0))
    | 185 => Jvm.stepInvokeDynamicPopN st 3 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.applicationGraph appId), .ext (.retainedValuesStore storeId)] =>
        .ext (.lambdaFn (.compLocalContent storeId appId wsId))
      | _ => .ext (.lambdaFn (.compLocalContent 0 0 0))
    | 217 => Jvm.stepInvokeDynamicPopN st 4 fun caps =>
      match caps with
      | [.ext (.windowState wsId _), .ext (.applicationGraph appId),
         .ext (.retainedValuesStore storeId), .ext (.stateOfRef refAddr)] =>
        .ext (.lambdaFn (.windowContent refAddr storeId appId wsId))
      | _ => .ext (.lambdaFn (.windowContent 0 0 0 0))
    | _ => .inr none
  | _ => .inr none

private def dmStepInvokeSpecial (st : DmState) (cls method _desc : String) :
    Option DmState ⊕ Option DmVal :=
  match method with
  | "<init>" =>
    match cls, st.stack with
    | "java/lang/Object", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "com/alexvanyo/composelife/ComposableSingletons$MainKt", _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "kotlin/jvm/internal/FunctionReferenceImpl",
      .i32 _ :: .str sig :: .str name :: .classRef owner :: recv :: .i32 arity :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "receiver" recv
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with lastFunRefMeta := some (arity, owner, name, sig) } })
    | "androidx/navigationevent/NavigationEventDispatcher",
      fallback :: .heapRef selfAddr :: rest =>
      let jh' := st.jvmHeap.writeField selfAddr "onBackCompletedFallback" fallback
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, args =>
      if cls == dmClsAppGraphDispose then
        match args with
        | .ext (.applicationGraph id) :: .heapRef selfAddr :: rest =>
          let jh' := st.jvmHeap.writeField selfAddr "$applicationGraph$inlined" (.ext (.applicationGraph id))
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with appGraphDisposeRegistered := some id } })
        | _ => .inr none
      else if cls == dmClsUiGraphDispose then
        match args with
        | .ext (.uiGraph id) :: .heapRef selfAddr :: rest =>
          let jh' := st.jvmHeap.writeField selfAddr "$uiGraph$inlined" (.ext (.uiGraph id))
          .inl (some { st with
            pc := st.pc + 1
            stack := rest
            jvmHeap := jh'
            heap := { st.heap with uiGraphDisposeRegistered := some id } })
        | _ => .inr none
      else if cls == dmClsUiGraphArgs then
        match args with
        | cb :: ws :: .heapRef selfAddr :: rest =>
          let jh1 := st.jvmHeap.writeField selfAddr "windowState" ws
          let jh2 := jh1.writeField selfAddr "clipboard" cb
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
        | _ => .inr none
      else if cls == dmClsUiUpdatablesBlock then
        match args with
        | _cont :: upds :: .heapRef selfAddr :: rest =>
          let jh' := st.jvmHeap.writeField selfAddr "$uiUpdatables" upds
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else if cls == dmClsAppUpdatablesBlock then
        match args with
        | _cont :: upds :: .heapRef selfAddr :: rest =>
          let jh' := st.jvmHeap.writeField selfAddr "$appUpdatables" upds
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else if cls == dmClsNavOwner then
        match args with
        | .ext (.stateOfRef refAddr) :: .heapRef selfAddr :: rest =>
          let (dispAddr, jh1) := st.jvmHeap.allocFast (.instance dmClsNavDispatcher
            [("onBackCompletedFallback", .ext (.onBackFallback refAddr))])
          let jh2 := jh1.writeField selfAddr "navigationEventDispatcher" (.heapRef dispAddr)
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh2 })
        | _ => .inr none
      else if cls == dmClsAppGraphArgs then
        match args with
        | .heapRef _ :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := rest })
        | _ => .inr none
      else if cls == dmClsExitAppRef then
        match args with
        | appScope :: .heapRef selfAddr :: rest =>
          let jh' := st.jvmHeap.writeField selfAddr "receiver" appScope
          .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
        | _ => .inr none
      else
        .inr none
  | _ => .inr none

private def dmStepInvokeStatic (st : DmState) (cls method _desc : String) :
    Option DmState ⊕ Option DmVal :=
  match Jvm.composeStdStaticStep st method with
  | some res => res
  | none =>
    match method, st.stack with
    | "checkNotNullParameter", _ :: .null :: _ => .inl none
    | "checkNotNullParameter", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "checkNotNull", _ :: .null :: _ => .inl none
    | "checkNotNull", _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "main", rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest, heap := { st.heap with mainCalled := true } })
    | "application$default", _ :: .i32 mask :: content :: .i32 exitOnExit :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with applicationLaunched := some (exitOnExit, content, mask) } })
    | "getLocalClipboard", rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .localClipboard :: rest })
    | "currentWindowAdaptiveInfoV2", _ :: _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.windowAdaptiveInfo st.heap.windowSizeClassId) :: rest })
    | "ComposeLifeAppUi-FVca1V4",
      _ :: _ :: .i64 winSz :: .ext (.windowSizeClass wscId) :: .ext (.composeLifeAppUi appUiId) :: rest =>
      if cls == composeLifeAppGeneratedCallablesClass then
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with renderedAppUi := some (appUiId, wscId, winSz) } })
      else .inr none
    | "DisposableEffect", _ :: _ :: effect :: key :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with disposableEffects := st.heap.disposableEffects ++ [(key, effect)] } })
    | "LaunchedEffect", _ :: _ :: block :: key :: rest =>
      let host' :=
        match key with
        | .unit => { st.heap.host with appUpdatablesLaunched := true }
        | .ext (.uiUpdatables _) => { st.heap.host with uiUpdatablesLaunched := true }
        | _ => st.heap.host
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          host := host'
          launchedEffects := st.heap.launchedEffects ++ [(key, block)] } })
    | "shouldUseDarkTheme", _ :: _ :: _ :: rest =>
      let isDark := desktopThemeDark st.heap.prefsRes st.heap.systemDark
      .inl (some { st with pc := st.pc + 1, stack := .bool isDark :: rest })
    | "ComposeLifeTheme", _ :: _ :: content :: .bool isDark :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with themeRendered := some (isDark, content) } })
    | "rememberComposableLambda", _ :: _ :: .ext (.lambdaFn tag) :: .i32 tracked :: .i32 key :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composableLambda key (tracked != 0) tag) :: rest })
    | "composableLambdaInstance", .ext (.lambdaFn tag) :: .i32 tracked :: .i32 key :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composableLambda key (tracked != 0) tag) :: rest })
    | "LocalRetainedValuesStoreProvider", _ :: _ :: content :: store :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with retainedValuesStoreProvided := some (store, content) } })
    | "CompositionLocalProvider", _ :: _ :: content :: providedVal :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with compositionLocalProvided := some (providedVal, content) } })
    | "createTraceDriver$default", _ :: _ :: _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .traceDriver :: rest })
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
    | "_get_lambda__1161379260_$lambda$0$4", .ext (.stateOfRef addr) :: rest
    | "access$_get_lambda__1161379260_$lambda$0$4", .ext (.stateOfRef addr) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
    | "Window",
      _ :: _ :: _ :: _ :: content :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: .str title :: _ ::
        winState :: onCloseReq :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          host := { st.heap.host with windowTitle := title }
          windowOpened := some (onCloseReq, title, winState, content) } })
    | _, _ => .inr none

private def dmStepInvokeVirtual (st : DmState) (_cls method _desc : String) :
    Option DmState ⊕ Option DmVal :=
  match method, st.stack with
  | "getEmpty", .ext .composerCompanion :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "getWindowSizeClass", .ext (.windowAdaptiveInfo wscId) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.windowSizeClass wscId) :: rest })
  | "provides", .heapRef ownerAddr :: .ext .localNavEventDispatcherOwner :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.providedNavOwner ownerAddr) :: rest })
  | "getTracer", .ext .traceDriver :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .tracer :: rest })
  | "isCategoryEnabled", .str _ :: .ext .tracer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.traceEnabled :: rest })
  | "beginSectionWithMetadata", _ :: _ :: .str name :: .str cat :: .ext .tracer :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.eventMetadataCloseable cat name) :: rest
      heap := { st.heap with
        traceSectionsBegun := st.heap.traceSectionsBegun ++ [(cat, name)] } })
  | "dispatchToTraceSink", .ext (.eventMetadata cat name) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with
        traceSectionsDispatched := st.heap.traceSectionsDispatched ++ [(cat, name)] } })
  | "invoke", selfRef :: rest =>
    match st.jvmHeap.readField? selfRef "receiver" with
    | some (.ext (.applicationScope _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with host := desktopExitApplication st.heap.host } })
    | _ => .inl none
  | "getLambda$-1161379260$ComposeLife_desktop_app", _ :: rest =>
    let lam :=
      match st.jvmHeap.getStatic? dmClsSingletons "lambda$-1161379260" with
      | some v => v
      | none => .ext (.composableLambda 3133588036 false .appEntry)
    .inl (some { st with pc := st.pc + 1, stack := lam :: rest })
  | _, _ => .inr none

private def dmStepInvokeInterface (st : DmState) (_cls method _desc : String) :
    Option DmState ⊕ Option DmVal :=
  match method, st.stack with
  | "getValue", .ext (.stateOfRef addr) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: rest })
  | "shouldExecute", _ :: paramChanged :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := paramChanged :: rest })
  | "skipToGroupEnd", .ext .composer :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with skippedToGroupEnd := true } })
  | "consume", .ext .localClipboard :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.clipboard st.heap.clipboardId) :: rest })
  | "changed", _ :: .ext .composer :: rest
  | "changedInstance", _ :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .bool st.heap.composerChanged :: rest })
  | "rememberedValue", .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext .composerEmpty :: rest })
  | "updateRememberedValue", _ :: .ext .composer :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := rest })
  | "getComposeLifeAppUi", .ext (.uiGraph id) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.composeLifeAppUi id) :: rest })
  | "getSize-MYxV2XQ", .ext (.windowState _ sz) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .i64 sz :: rest })
  | "getUiUpdatables", .ext (.uiGraph id) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.uiUpdatables id) :: rest })
  | "getAppUpdatables", .ext (.applicationGraph id) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.appUpdatables id) :: rest })
  | "create", argsVal :: .ext .tracer :: .ext .desktopAppGraphCompanion :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.applicationGraph st.heap.initialAppGraphId) :: rest
      heap := { st.heap with appGraphCreated := some argsVal } })
  | "create", argsVal :: .ext (.applicationGraph id) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.uiGraph id) :: rest
      heap := { st.heap with uiGraphCreated := some argsVal } })
  | "close", .ext (.traceCloseable name) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with traceSectionsClosed := st.heap.traceSectionsClosed ++ [name] } })
  | "close", .ext .emptyCloseable :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with emptyCloseablesClosed := st.heap.emptyCloseablesClosed + 1 } })
  | "exitApplication", .ext (.applicationScope _) :: rest =>
    .inl (some { st with
      pc := st.pc + 1
      stack := rest
      heap := { st.heap with host := desktopExitApplication st.heap.host } })
  | "invoke", fnRef :: rest =>
    match st.jvmHeap.readField? fnRef "receiver" with
    | some (.ext (.applicationScope _)) =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .unit :: rest
        heap := { st.heap with host := desktopExitApplication st.heap.host } })
    | _ => .inl none
  | _, _ => .inr none

def dmHooks : Jvm.JvmHooks DmExt DmHeap where
  beqRefExt := dmBeqRefExt
  extDisjointFromHeap := dmExtDisjointFromHeap
  stepNewClass := dmStepNewClass
  checkCast := Jvm.defaultCheckCast dmExtCheckCast
  isSubtypeOf := dmIsSubtypeOf
  resolveStatic := dmResolveStatic
  stepGetField := dmStepGetField
  stepInvokeDynamic := dmStepInvokeDynamic
  stepInvokeSpecial := dmStepInvokeSpecial
  stepInvokeStatic := dmStepInvokeStatic
  stepInvokeVirtual := dmStepInvokeVirtual
  stepInvokeInterface := dmStepInvokeInterface

local instance : Jvm.HasDefaultIsZero dmHooks := ⟨rfl⟩

/-! ### 1. Layer-5 Back-Button Closure (`currentExitApplication$2$1` & `navigationEventDispatcherOwner$1$1`) -/

/-- `::exitApplication` callable reference constructor stores the `ApplicationScope` receiver
    and records `ApplicationScope.exitApplication()V` reflection metadata. -/
theorem currentExitApplication_2_1_init_equiv (scopeId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsExitAppRef [])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_currentExitApplication_2_1_init_prog
        (dmInit [(0, .heapRef 0), (1, .ext (.applicationScope scopeId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "receiver" = some (.ext (.applicationScope scopeId)) ∧
      endSt.heap.lastFunRefMeta =
        some (0, "androidx/compose/ui/window/ApplicationScope", "exitApplication", "exitApplication()V") := by
  jvm_prove

/-- Invoking `::exitApplication` (`invoke()V`) calls `ApplicationScope.exitApplication()`,
    transitioning the desktop host via `desktopExitApplication` (`exited = true`). -/
theorem currentExitApplication_2_1_invoke_equiv (scopeId : Nat) (h : DesktopHostState) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_currentExitApplication_2_1_invoke_prog
        (dmInit [(0, .heapRef 0)] jh0 { host := h }) =
        some (.unit, endSt) ∧
      endSt.heap.host = desktopExitApplication h ∧
      endSt.heap.host.exited = true := by
  jvm_prove

/-- Bridge `Function0.invoke() : Any` on `::exitApplication` invokes `invoke()V`
    (setting `host.exited = true`) and returns `Unit.INSTANCE`. -/
theorem currentExitApplication_2_1_invoke_1_equiv (scopeId : Nat) (h : DesktopHostState) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_currentExitApplication_2_1_invoke_1_prog
        (dmInit [(0, .heapRef 0)] jh0 { host := h }) =
        some (.unit, endSt) ∧
      endSt.heap.host = desktopExitApplication h ∧
      endSt.heap.host.exited = true := by
  jvm_prove

/-- `navigationEventDispatcherOwner$1$1.<init>` constructs `NavigationEventDispatcher` with the
    Layer-5 `onBackCompletedFallback` lambda capturing `currentExitApplication` `State`. -/
theorem navigationEventDispatcherOwner_1_1_init_equiv (refAddr : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsNavOwner [])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25
        ComposableSingletons_MainKt_lambda__1161379260_1_3_navigationEventDispatcherOwner_1_1_init_prog
        (dmInit [(0, .heapRef 0), (1, .ext (.stateOfRef refAddr))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "navigationEventDispatcher" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "onBackCompletedFallback" =
        some (.ext (.onBackFallback refAddr)) := by
  jvm_prove

/-- `navigationEventDispatcherOwner$1$1.getNavigationEventDispatcher` returns the installed
    `NavigationEventDispatcher` carrying the Layer-5 fallback. -/
theorem navigationEventDispatcherOwner_1_1_getNavigationEventDispatcher_equiv (refAddr : Nat) :
    let jh1 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsNavOwner [("navigationEventDispatcher", .heapRef 1)])).2
    let jh2 := (jh1.allocFast
      (.instance dmClsNavDispatcher [("onBackCompletedFallback", .ext (.onBackFallback refAddr))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_navigationEventDispatcherOwner_1_1_getNavigationEventDispatcher_prog
        (dmInit [(0, .heapRef 0)] jh2) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "onBackCompletedFallback" =
        some (.ext (.onBackFallback refAddr)) := by
  jvm_prove

/-- Layer-5 `onBackCompletedFallback` lambda reads `currentExitApplication` from `State` and
    invokes it, transitioning the desktop host via `desktopExitApplication` (`exited = true`). -/
theorem navigationEventDispatcherOwner_1_1_fallback_lambda_equiv
    (scopeId : Nat) (h : DesktopHostState) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_navigationEventDispatcherOwner_1_1_navigationEventDispatcher_lambda_0_prog
        (dmInit [(0, .ext (.stateOfRef 0))] jh0 { host := h }) =
        some (.unit, endSt) ∧
      endSt.heap.host = desktopExitApplication h ∧
      endSt.heap.host.exited = true := by
  jvm_prove

/-! ### 2. `MainKt` Entry Points (2 methods) -/

/-- `MainKt.main()` fetches `ComposableSingletons$MainKt.getLambda$-1161379260$ComposeLife_desktop_app()`
    and launches Desktop Compose `application$default(exitProcessOnExit = false, content, mask = 1)`. -/
theorem mainKt_main_equiv :
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25 MainKt_main_prog (dmInit []) = some (.unit, endSt) ∧
      endSt.heap.applicationLaunched =
        some (0, .ext (.composableLambda 3133588036 false .appEntry), 1) := by
  jvm_prove

/-- JVM synthetic `MainKt.main(String[])` entry point delegates directly to `MainKt.main()`. -/
theorem mainKt_main_1_equiv :
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15 MainKt_main_1_prog (dmInit []) = some (.unit, endSt) ∧
      endSt.heap.mainCalled = true := by
  jvm_prove

/-! ### 3. Graph Argument Anonymous Objects (`uiGraph$1$1` & `applicationGraph$1$1`) -/

/-- `uiGraph$1$1.<init>` captures `windowState` and `clipboard` into `UiGraphArguments`. -/
theorem uiGraph_1_1_init_equiv (wsId cbId : Nat) (winSz : UInt64) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsUiGraphArgs [])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_uiGraph_1_1_init_prog
        (dmInit [(0, .heapRef 0), (1, .ext (.windowState wsId winSz)), (2, .ext (.clipboard cbId))] jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "windowState" = some (.ext (.windowState wsId winSz)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "clipboard" = some (.ext (.clipboard cbId)) := by
  jvm_prove

/-- `uiGraph$1$1.getWindowState` returns the captured `WindowState`. -/
theorem uiGraph_1_1_getWindowState_equiv (wsId cbId : Nat) (winSz : UInt64) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsUiGraphArgs
      [("windowState", .ext (.windowState wsId winSz)), ("clipboard", .ext (.clipboard cbId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_uiGraph_1_1_getWindowState_prog
        (dmInit [(0, .heapRef 0)] jh0) =
        some (.ext (.windowState wsId winSz), endSt) := by
  jvm_prove

/-- `uiGraph$1$1.getClipboard` returns the captured `Clipboard`. -/
theorem uiGraph_1_1_getClipboard_equiv (wsId cbId : Nat) (winSz : UInt64) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsUiGraphArgs
      [("windowState", .ext (.windowState wsId winSz)), ("clipboard", .ext (.clipboard cbId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_uiGraph_1_1_getClipboard_prog
        (dmInit [(0, .heapRef 0)] jh0) =
        some (.ext (.clipboard cbId), endSt) := by
  jvm_prove

/-- `applicationGraph$1$1.<init>` constructs an empty `ApplicationGraphArguments` instance. -/
theorem applicationGraph_1_1_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsAppGraphArgs [])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15
        ComposableSingletons_MainKt_lambda__1161379260_1_applicationGraph_1_1_init_prog
        (dmInit [(0, .heapRef 0)] jh0) =
        some (.unit, endSt) := by
  jvm_prove

/-! ### 4. `ComposableSingletons$MainKt` Singleton, Delegated State & Disposal Closures -/

/-- `ComposableSingletons$MainKt.<init>` initializes the singleton object. -/
theorem composableSingletons_mainKt_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance dmClsSingletons [])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15 ComposableSingletons_MainKt_init_prog
        (dmInit [(0, .heapRef 0)] jh0) =
        some (.unit, endSt) := by
  jvm_prove

/-- `ComposableSingletons$MainKt.<clinit>` allocates and stores `INSTANCE`;
    `lambda$-1161379260` is lazily initialized in `getLambda$-1161379260$ComposeLife_desktop_app`. -/
theorem composableSingletons_mainKt_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25 ComposableSingletons_MainKt_clinit_prog (dmInit []) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? dmClsSingletons "INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? dmClsSingletons "lambda$-1161379260" = none := by
  jvm_prove

/-- `getLambda$-1161379260$ComposeLife_desktop_app` lazily constructs and caches
    `lambda$-1161379260` (key `-1161379260`, untrackable) on first call (`cached = false`)
    and returns the cached `ComposableLambda` on subsequent calls (`cached = true`). -/
theorem composableSingletons_getLambda_equiv (cached : Bool) :
    let lam : DmVal := .ext (.composableLambda 3133588036 false .appEntry)
    let jh0 : Jvm.JvmHeap DmExt :=
      if cached then ({} : Jvm.JvmHeap DmExt).setStatic dmClsSingletons "lambda$-1161379260" lam
      else {}
    ∃ endSt,
      Jvm.runJvmRes dmHooks 20
        ComposableSingletons_MainKt_getLambda__1161379260_ComposeLife_desktop_app_prog
        (dmInit [] jh0) =
        some (lam, endSt) ∧
      endSt.jvmHeap.getStatic? dmClsSingletons "lambda$-1161379260" = some lam := by
  cases cached <;> jvm_prove

/-- `_get_lambda__1161379260_$lambda$0$4` unwraps `val currentExitApplication by rememberUpdatedState(::exitApplication)`
    via `State.getValue()` and checks cast to `KFunction`. -/
theorem composableSingletons_lambda_0_4_equiv (scopeId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_4_prog
        (dmInit [(0, .ext (.stateOfRef 0))] jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-- Synthetic accessor `access$_get_lambda__1161379260_$lambda$0$4` delegates to `_get_lambda__1161379260_$lambda$0$4`,
    returning the captured `::exitApplication` `KFunction`. -/
theorem composableSingletons_access_lambda_0_4_equiv (scopeId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope scopeId))])).2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 15
        ComposableSingletons_MainKt_access__get_lambda__1161379260__lambda_0_4_prog
        (dmInit [(0, .ext (.stateOfRef 0))] jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

/-- `DisposableEffect(applicationGraph)` body registers `onDispose { applicationGraph.close() }`,
    returning a `DisposableEffectResult` capturing `applicationGraph`. -/
theorem composableSingletons_lambda_0_1_0_onDispose_equiv (appGraphId scopeId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_1_0_prog
        (dmInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.disposableEffectScope scopeId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$applicationGraph$inlined" =
        some (.ext (.applicationGraph appGraphId)) ∧
      endSt.heap.appGraphDisposeRegistered = some appGraphId := by
  jvm_prove

/-- `DisposableEffect(uiGraph)` body registers `onDispose { uiGraph.close() }`,
    returning a `DisposableEffectResult` capturing `uiGraph`. -/
theorem composableSingletons_lambda_0_5_1_0_1_0_onDispose_equiv (uiGraphId scopeId : Nat) :
    ∃ endSt,
      Jvm.runJvmRes dmHooks 25
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_1_0_prog
        (dmInit [(0, .ext (.uiGraph uiGraphId)), (1, .ext (.disposableEffectScope scopeId))]) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "$uiGraph$inlined" =
        some (.ext (.uiGraph uiGraphId)) ∧
      endSt.heap.uiGraphDisposeRegistered = some uiGraphId := by
  jvm_prove

/-! ### 5. Window, CompositionLocal, RetainedValuesStore, Theme & `ComposeLifeAppUi` Wiring -/

/-- Innermost `ComposeLifeTheme` content (`lambda_0$5$1$0$3$0`) delegates directly to
    `ComposeLifeAppUi(windowSizeClass = currentWindowAdaptiveInfoV2().windowSizeClass, windowSize = windowState.size)`
    on execute (`changed = 0`), and calls `skipToGroupEnd()` on skip (`changed = 2`). -/
theorem composableSingletons_lambda_0_5_1_0_3_0_equiv
    (uiId wsId wscId : Nat) (winSz : UInt64) (exec : Bool) :
    let hp0 : DmHeap := { windowSizeClassId := wscId }
    let changed : UInt32 := if exec then 0 else 2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 80
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_3_0_prog
        (dmInit [(0, .ext (.uiGraph uiId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 changed)] {} hp0) =
        some (.unit, endSt) ∧
      endSt.heap.renderedAppUi = (if exec then some (uiId, wscId, winSz) else none) ∧
      endSt.heap.skippedToGroupEnd = !exec := by
  cases exec <;> jvm_prove

/-- `LocalRetainedValuesStoreProvider` content (`lambda_0$5$1$0`) consumes `LocalClipboard`,
    creates `DesktopUiGraph` with `(windowState, clipboard)`, registers `DisposableEffect(uiGraph)`,
    launches `uiUpdatables`, and renders `ComposeLifeTheme(desktopThemeDark prefsRes systemDark)`
    wrapping `lambda_0$5$1$0$3$0` (`ComposeLifeAppUi`). -/
theorem composableSingletons_lambda_0_5_1_0_equiv
    (appId wsId cbId : Nat) (winSz : UInt64)
    (prefsRes : ResourceState LoadedPreferencesModel) (systemDark exec : Bool) :
    let hp0 : DmHeap := { prefsRes := prefsRes, systemDark := systemDark, clipboardId := cbId }
    let changed : UInt32 := if exec then 0 else 2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 300
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (dmInit [(0, .ext (.applicationGraph appId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 changed)] {} hp0) =
        some (.unit, endSt) ∧
      endSt.heap.uiGraphCreated = (if exec then some (.heapRef 0) else none) ∧
      endSt.heap.host.uiUpdatablesLaunched = exec ∧
      endSt.heap.disposableEffects =
        (if exec then [(.ext (.uiGraph appId), .ext (.lambdaFn (.uiGraphDispose appId)))] else []) ∧
      endSt.heap.themeRendered =
        (if exec then
          some (desktopThemeDark prefsRes systemDark,
            .ext (.composableLambda 2835513341 true (.themeContent appId wsId)))
        else none) ∧
      endSt.heap.skippedToGroupEnd = !exec := by
  cases exec <;> jvm_prove

/-- `CompositionLocalProvider` content (`lambda_0$5$1`) provides `retainedValuesStore` via
    `LocalRetainedValuesStoreProvider` wrapping `lambda_0$5$1$0`. -/
theorem composableSingletons_lambda_0_5_1_equiv
    (storeId appId wsId : Nat) (winSz : UInt64) (exec : Bool) :
    let changed : UInt32 := if exec then 0 else 2
    ∃ endSt,
      Jvm.runJvmRes dmHooks 80
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_prog
        (dmInit [(0, .ext (.retainedValuesStore storeId)),
          (1, .ext (.applicationGraph appId)),
          (2, .ext (.windowState wsId winSz)),
          (3, .ext .composer), (4, .i32 changed)]) =
        some (.unit, endSt) ∧
      endSt.heap.retainedValuesStoreProvided =
        (if exec then
          some (.ext (.retainedValuesStore storeId),
            .ext (.composableLambda 375579941 true (.retainedStoreContent appId wsId)))
        else none) ∧
      endSt.heap.skippedToGroupEnd = !exec := by
  cases exec <;> jvm_prove

/-- `Window` content (`lambda_0$5`) remembers `navigationEventDispatcherOwner` with the
    Layer-5 `onBackCompletedFallback` lambda and provides `LocalNavigationEventDispatcherOwner`
    wrapping `lambda_0$5$1`. -/
theorem composableSingletons_lambda_0_5_equiv
    (refAddr storeId appId wsId fwsId : Nat) (winSz : UInt64) (exec : Bool) :
    let changed : UInt32 := if exec then 0 else 16
    ∃ endSt,
      Jvm.runJvmRes dmHooks 150
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_prog
        (dmInit [(0, .ext (.stateOfRef refAddr)),
          (1, .ext (.retainedValuesStore storeId)),
          (2, .ext (.applicationGraph appId)),
          (3, .ext (.windowState wsId winSz)),
          (4, .ext (.frameWindowScope fwsId)),
          (5, .ext .composer), (6, .i32 changed)]) =
        some (.unit, endSt) ∧
      endSt.heap.compositionLocalProvided =
        (if exec then
          some (.ext (.providedNavOwner 0),
            .ext (.composableLambda 4247423574 true (.compLocalContent storeId appId wsId)))
        else none) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "navigationEventDispatcher" =
        (if exec then some (.heapRef 1) else none) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "onBackCompletedFallback" =
        (if exec then some (.ext (.onBackFallback refAddr)) else none) ∧
      endSt.heap.skippedToGroupEnd = !exec := by
  cases exec <;> jvm_prove

/-- Top-level `application { ... }` body (`lambda_0`, executed with its full exception-handler table):
    traces `createApplicationGraph` (both enabled and disabled tracing paths),
    registers `DisposableEffect(applicationGraph)`, launches `appUpdatables`, captures
    `rememberUpdatedState(::exitApplication)`, and opens
    `Window(onCloseRequest = currentExitApplication, title = "ComposeLife", state = windowState)`. -/
theorem composableSingletons_lambda_0_equiv
    (scopeId graphId wsId storeId : Nat) (winSz : UInt64) (traceEnabled : Bool) :
    let hp0 : DmHeap := {
      traceEnabled := traceEnabled
      initialAppGraphId := graphId
      initialWindowStateId := wsId
      initialWindowSize := winSz
      initialRetainedStoreId := storeId }
    ∃ endSt,
      Jvm.runJvmResWithHandlers dmHooks
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 500
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (dmInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {} hp0) =
        some (.returned .unit, endSt) ∧
      endSt.heap.appGraphCreated = some (.heapRef 0) ∧
      endSt.heap.traceSectionsBegun =
        (if traceEnabled then [("startup", "createApplicationGraph")] else []) ∧
      endSt.heap.traceSectionsDispatched =
        (if traceEnabled then [("startup", "createApplicationGraph")] else []) ∧
      endSt.heap.traceSectionsClosed =
        (if traceEnabled then ["createApplicationGraph"] else []) ∧
      endSt.heap.emptyCloseablesClosed = (if traceEnabled then 0 else 1) ∧
      endSt.heap.disposableEffects =
        [(.ext (.applicationGraph graphId), .ext (.lambdaFn (.appGraphDispose graphId)))] ∧
      endSt.heap.host.appUpdatablesLaunched = true ∧
      endSt.heap.host.windowTitle = initialDesktopHostState.windowTitle ∧
      endSt.jvmHeap.readField? (.heapRef 2) "receiver" = some (.ext (.applicationScope scopeId)) ∧
      endSt.heap.windowOpened =
        some (.heapRef 2, "ComposeLife", .ext (.windowState wsId winSz),
          .ext (.composableLambda 3898529174 true (.windowContent 2 storeId graphId wsId))) := by
  cases traceEnabled <;> jvm_prove

/-- Top-level `application { ... }` body (`lambda_0`) skips to group end when unchanged (`changed = 18`). -/
theorem composableSingletons_lambda_0_skip_equiv (scopeId : Nat) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dmHooks
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 100
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (dmInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 18)]) =
        some (.returned .unit, endSt) ∧
      endSt.heap.skippedToGroupEnd = true ∧
      endSt.heap.windowOpened = none := by
  jvm_prove

/-! ### 6. Master End-to-End Desktop Lifecycle, Updatables Launch & Exit Theorem -/

/-- Master end-to-end `:desktop-app` lifecycle theorem composing the real lifted JVM bytecode of
    `MainKt.main`, the `application { Window(...) { ... } }` composition tree, the `appUpdatables`
    and `uiUpdatables` `supervisorScope` loops, EVERY individual launched `Updatable` coroutine
    body (`..._1_2_1_1_1_1_invoke_prog` and `..._1_3_1_1_2_1_1_1_1_invoke_prog`, transitioning
    `label: 0 → 1` and dispatching `Updatable.update`), Layer-5 back-button exit, and graph
    `onDispose` cleanup. -/
theorem desktopApp_endToEnd_updatables_and_exit_equiv
    (appScopeId uiScopeId appGraphId wsId storeId cbId contId : Nat)
    (winSz : UInt64)
    (appUpds uiUpds : List Nat)
    (prefsRes : ResourceState LoadedPreferencesModel)
    (systemDark traceEnabled : Bool)
    (h0 : DesktopHostState) :
    -- 1. Entry point launches Compose Desktop `application` with `lambda$-1161379260`.
    (∃ stMain,
      Jvm.runJvmRes dmHooks 25 MainKt_main_prog (dmInit []) = some (.unit, stMain) ∧
      stMain.heap.applicationLaunched =
        some (0, .ext (.composableLambda 3133588036 false .appEntry), 1)) ∧
    -- 2. Top-level `application` body creates `applicationGraph`, launches `appUpdatables`,
    --    and opens `Window("ComposeLife")`.
    (∃ stApp,
      Jvm.runJvmResWithHandlers dmHooks
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 500
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (dmInit [(0, .ext (.applicationScope appScopeId)), (1, .ext .composer), (2, .i32 0)] {}
          { traceEnabled := traceEnabled
            initialAppGraphId := appGraphId
            initialWindowStateId := wsId
            initialWindowSize := winSz
            initialRetainedStoreId := storeId }) =
        some (.returned .unit, stApp) ∧
      stApp.heap.host.appUpdatablesLaunched = true ∧
      stApp.heap.host.windowTitle = initialDesktopHostState.windowTitle) ∧
    -- 3. `appUpdatables` supervisorScope loop schedules every `uid ∈ appUpds`, and for each one
    --    the real lifted launcher bytecode transitions `label: 0 → 1` and calls `Updatable.update`.
    (let jhInnerApp := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsAppUpdInner
        [("$appUpdatables", .ext (.updatablesSet appUpds)),
         ("L$0", .ext (.coroutineScope appScopeId)),
         ("label", .i32 0)])).2
      ∃ stAppLoop,
        Jvm.runJvmRes dmhHooks (26 * appUpds.length + 26)
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_invokeSuspend_prog
          (dmhInit [(0, .heapRef 0), (1, .unit)] jhInnerApp) =
          some (.unit, stAppLoop) ∧
        stAppLoop.heap.launchedUpdatables = appUpds.map (fun uid => (appScopeId, uid, 3))) ∧
    (∀ uid ∈ appUpds,
      let jhLaunch := (({} : Jvm.JvmHeap DulExt).allocFast
        (.instance dulClsAppUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
      ∃ stUpd,
        Jvm.runJvmRes dulHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_2_1_1_1_1_invoke_prog
          (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope appScopeId)),
            (2, .ext (.continuation contId))] jhLaunch) =
          some (.ext .coroSuspended, stUpd) ∧
        stUpd.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
        stUpd.heap.updatablesUpdated = [(uid, .heapRef 1)]) ∧
    -- 4. Window UI scope creates `uiGraph`, launches `uiUpdatables`, and renders themed UI.
    (∃ stUi,
      Jvm.runJvmRes dmHooks 300
        ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (dmInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 0)] {}
          { prefsRes := prefsRes, systemDark := systemDark, clipboardId := cbId }) =
        some (.unit, stUi) ∧
      stUi.heap.host.uiUpdatablesLaunched = true ∧
      stUi.heap.themeRendered =
        some (desktopThemeDark prefsRes systemDark,
          .ext (.composableLambda 2835513341 true (.themeContent appGraphId wsId)))) ∧
    -- 5. `uiUpdatables` supervisorScope loop schedules every `uid ∈ uiUpds`, and for each one
    --    the real lifted launcher bytecode transitions `label: 0 → 1` and calls `Updatable.update`.
    (let jhInnerUi := (({} : Jvm.JvmHeap DmhExt).allocFast
      (.instance dmhClsUiUpdInner
        [("$uiUpdatables", .ext (.updatablesSet uiUpds)),
         ("L$0", .ext (.coroutineScope uiScopeId)),
         ("label", .i32 0)])).2
      ∃ stUiLoop,
        Jvm.runJvmRes dmhHooks (26 * uiUpds.length + 26)
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_invokeSuspend_prog
          (dmhInit [(0, .heapRef 0), (1, .unit)] jhInnerUi) =
          some (.unit, stUiLoop) ∧
        stUiLoop.heap.launchedUpdatables = uiUpds.map (fun uid => (uiScopeId, uid, 3))) ∧
    (∀ uid ∈ uiUpds,
      let jhLaunch := (({} : Jvm.JvmHeap DulExt).allocFast
        (.instance dulClsUiUpdLauncher [("$updatable", .ext (.updatable uid)), ("label", .i32 0)])).2
      ∃ stUpd,
        Jvm.runJvmRes dulHooks 25
          ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_2_1_1_1_1_invoke_prog
          (dulInit [(0, .heapRef 0), (1, .ext (.coroutineScope uiScopeId)),
            (2, .ext (.continuation contId))] jhLaunch) =
          some (.ext .coroSuspended, stUpd) ∧
        stUpd.jvmHeap.readField? (.heapRef 1) "label" = some (.i32 1) ∧
        stUpd.heap.updatablesUpdated = [(uid, .heapRef 1)]) ∧
    -- 6. Layer-5 exit + `uiGraph`/`appGraph` disposal match `desktopDisposeGraphs (desktopExitApplication h0)`.
    (let jhExit := (({} : Jvm.JvmHeap DmExt).allocFast
      (.instance dmClsExitAppRef [("receiver", .ext (.applicationScope appScopeId))])).2
      let jhUiDisp := (({} : Jvm.JvmHeap DmhExt).allocFast
        (.instance dmhClsUiGraphDispose [("$uiGraph$inlined", .ext (.uiGraph appGraphId))])).2
      let jhAppDisp := (({} : Jvm.JvmHeap DmhExt).allocFast
        (.instance dmhClsAppGraphDispose [("$applicationGraph$inlined", .ext (.appGraph appGraphId))])).2
      ∃ stExit stUiDisp stAppDisp,
        Jvm.runJvmRes dmHooks 20
          ComposableSingletons_MainKt_lambda__1161379260_1_3_navigationEventDispatcherOwner_1_1_navigationEventDispatcher_lambda_0_prog
          (dmInit [(0, .ext (.stateOfRef 0))] jhExit { host := h0 }) =
          some (.unit, stExit) ∧
        Jvm.runJvmRes dmhHooks 15
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_1_0__inlined_onDispose_1_dispose_prog
          (dmhInit [(0, .heapRef 0)] jhUiDisp { host := stExit.heap.host }) =
          some (.unit, stUiDisp) ∧
        Jvm.runJvmRes dmhHooks 15
          ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_1_0__inlined_onDispose_1_dispose_prog
          (dmhInit [(0, .heapRef 0)] jhAppDisp { host := stUiDisp.heap.host }) =
          some (.unit, stAppDisp) ∧
        stAppDisp.heap.host = desktopDisposeGraphs (desktopExitApplication h0)) := by
  refine ⟨mainKt_main_equiv, ?_, appUpdatablesInner_invokeSuspend_equiv appScopeId appUpds, ?_, ?_,
    uiUpdatablesInner_invokeSuspend_equiv uiScopeId uiUpds, ?_, ?_⟩
  · obtain ⟨stApp, hrun, _, _, _, _, _, _, happ, htitle, _, _⟩ :=
      composableSingletons_lambda_0_equiv appScopeId appGraphId wsId storeId winSz traceEnabled
    exact ⟨stApp, hrun, happ, htitle⟩
  · intro uid _
    obtain ⟨stUpd, hrun, _, hlbl, _, hupd⟩ :=
      appUpdatableLauncher_invoke_equiv uid appScopeId contId
    exact ⟨stUpd, hrun, hlbl, hupd⟩
  · obtain ⟨stUi, hrun, _, hui, _, htheme, _⟩ :=
      composableSingletons_lambda_0_5_1_0_equiv appGraphId wsId cbId winSz prefsRes systemDark true
    exact ⟨stUi, hrun, hui, htheme⟩
  · intro uid _
    obtain ⟨stUpd, hrun, _, hlbl, _, hupd⟩ :=
      uiUpdatableLauncher_invoke_equiv uid uiScopeId contId
    exact ⟨stUpd, hrun, hlbl, hupd⟩
  · obtain ⟨stExit, hExitRun, hExitHost, _⟩ :=
      navigationEventDispatcherOwner_1_1_fallback_lambda_equiv appScopeId h0
    obtain ⟨stUiDisp, hUiDispRun, hUiDispHost, _⟩ :=
      uiGraphOnDispose_1_dispose_equiv appGraphId stExit.heap.host
    obtain ⟨stAppDisp, hAppDispRun, hAppDispHost, _⟩ :=
      appGraphOnDispose_1_dispose_equiv appGraphId stUiDisp.heap.host
    refine ⟨stExit, stUiDisp, stAppDisp, hExitRun, hUiDispRun, hAppDispRun, ?_⟩
    rw [hAppDispHost, hUiDispHost, hExitHost]
    rfl

end DesktopApp.KotlinJvmVerification

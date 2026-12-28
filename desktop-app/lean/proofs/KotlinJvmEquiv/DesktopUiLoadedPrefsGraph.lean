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

namespace DesktopApp.KotlinJvmVerification

open DesktopApp.KotlinJvmBytecode

set_option maxRecDepth 4096

/-! ### Domain Model, Heap State, and Fast JVM Hooks for `DesktopApplicationGraph$Companion`
    and `UiWithLoadedPreferencesGraphImpl`

Directly executes and verifies all 5 lifted JVM bytecode methods across the 2 remaining Metro DI
graph classes in `:desktop-app`:
1. `DesktopApplicationGraph$Companion` (`<init>`, `<clinit>`, `create`) — completes closed-world
   coverage of `DesktopApplicationGraph$Factory` alongside `DesktopApplicationGraph$Factory$Impl`.
2. `DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl`
   (`<init>`, `getComposeLifeAppUiWithLoadedPreferences` + exception handlers) — proves:
   - Exact 49 production Metro factory wiring with zero `Test*`/`Fake*` bindings.
   - `ComposeLifePreferencesProvider` wiring: all 15 `ComposeLifePreferences` consumers receive the
     exact parent `AppScope` `defaultComposeLifePreferencesProvider` `DoubleCheck` reference, and
     all 18 `LoadedComposeLifePreferencesHolder` consumers (plus `ComposeLifeAppUiWithLoadedPreferences`)
     receive the exact `UiWithLoadedPreferencesScope` `DoubleCheck` holder singleton (`dcId 0`).
   - `DefaultComposeLifeDispatchers` confinement across all 6 dispatcher-consuming UI factories.
   - `DelegateFactory` cycle breaking and resolution for `cellWindowImplProvider`.
   - Parent `DesktopUiGraph` `GraphLifecycleState.checkOpen()` fail-closed enforcement and child
     `MetroTraceContext` path derivation (`DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph`).
   - Balanced `AutoCloseable.close()` tracing on `getComposeLifeAppUiWithLoadedPreferences` for
     both `traceEnabled = false` and `traceEnabled = true`.
-/

private def lpgClsCompanion : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Companion"

private def lpgClsAppGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl"

private def lpgClsUiGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"

private def lpgClsLoadedPrefsGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"

private def lpgClsTraceContext : String :=
  "dev/zacsweers/metro/trace/internal/MetroTraceContext"

private def lpgClsLifecycle : String :=
  "dev/zacsweers/metro/internal/GraphLifecycleState"

/-- Lightweight non-recursive reference summary recorded in factory dependencies,
    `TracedProvider` delegates, and `DelegateFactory` bindings. -/
inductive LpgRef where
  | heap (addr : Nat)
  | doubleCheck (dcId : Nat)
  | tracedProvider (tpId : Nat)
  | delegateFactory (dfId : Nat)
  | providerOf (inner : Nat)
  | parentProvider (name : String)
  | metroFactory (cls : String)
  | tracer (id : Nat)
  | appArgs (id : Nat)
  | uiArgs (id : Nat)
  | loadedPrefsArgs (id : Nat)
  | nullRef
  | other
  deriving DecidableEq

/-- Domain extension values for `DesktopApplicationGraph$Companion` and
    `UiWithLoadedPreferencesGraphImpl` JVM bytecode execution. -/
inductive LpgExt where
  | tracer (id : Nat)
  | appGraphArgs (id : Nat)
  | uiGraphArgs (id : Nat)
  | uiWithLoadedPrefsArgs (id : Nat)
  | parentProvider (name : String)
  | tracedProviderRef (tpId : Nat)
  | doubleCheckRef (dcId : Nat)
  | delegateFactoryRef (dfId : Nat)
  | providerOf (target : LpgRef)
  | metroFactory (cls : String) (deps : List LpgRef)
  | composeLifeAppUiWithLoadedPrefs (holderRef cellPaneRef detailPaneRef : LpgRef)
  | emptyCloseable
  | eventMetadataCloseable (sectionName : String)
  | eventMetadata (sectionName : String)
  | sectionCloseable (sectionName : String)

abbrev LpgVal := Jvm.JvmVal LpgExt

private def valToLpgRef : LpgVal → LpgRef
  | .heapRef addr => .heap addr
  | .ext (.doubleCheckRef dcId) => .doubleCheck dcId
  | .ext (.tracedProviderRef tpId) => .tracedProvider tpId
  | .ext (.delegateFactoryRef dfId) => .delegateFactory dfId
  | .ext (.providerOf (.loadedPrefsArgs id)) => .providerOf id
  | .ext (.providerOf (.uiArgs id)) => .providerOf id
  | .ext (.parentProvider name) => .parentProvider name
  | .ext (.metroFactory cls _) => .metroFactory cls
  | .ext (.tracer id) => .tracer id
  | .ext (.appGraphArgs id) => .appArgs id
  | .ext (.uiGraphArgs id) => .uiArgs id
  | .ext (.uiWithLoadedPrefsArgs id) => .loadedPrefsArgs id
  | .null => .nullRef
  | _ => .other

/-- O(1)-prepend heap state for `DesktopApplicationGraph$Companion` and
    `UiWithLoadedPreferencesGraphImpl` execution. -/
structure LpgHeap where
  traceEnabled : Bool := false
  nextTpId : Nat := 0
  tracedProvidersRev : List (Nat × String × LpgRef) := []
  nextDcId : Nat := 0
  doubleChecksRev : List (Nat × String × Nat) := []
  nextDfId : Nat := 0
  delegateBindingsRev : List (Nat × LpgRef) := []
  wiredFactoriesRev : List (String × List LpgRef) := []
  traceInstantsRev : List String := []
  openedTraceSectionsRev : List String := []
  dispatchedTraceSectionsRev : List String := []
  closedTraceSectionsRev : List String := []
  lastAppGraphInit3 : Option (Nat × LpgRef × LpgRef) := none
  deriving Inhabited

abbrev LpgState := Jvm.JvmState LpgExt LpgHeap

private def lpgInit (locals : List (Nat × LpgVal))
    (jh : Jvm.JvmHeap LpgExt := {})
    (hp : LpgHeap := {}) : LpgState :=
  Jvm.initJvmState locals .null hp jh

private def lpgReset (st : LpgState) (locals : List (Nat × LpgVal)) : LpgState :=
  Jvm.initJvmState locals .null st.heap st.jvmHeap

private def lpgPopNRev {α : Type} : Nat → List α → List α → Option (List α × List α)
  | 0, acc, stk => some (acc, stk)
  | n + 1, acc, x :: rest => lpgPopNRev n (x :: acc) rest
  | _ + 1, _, [] => none

private def lpgLookupTp (tps : List (Nat × String × LpgRef)) (tpId : Nat) :
    Option (String × LpgRef) :=
  match tps with
  | [] => none
  | (id, ty, del) :: rest => if id == tpId then some (ty, del) else lpgLookupTp rest tpId

/-- Exact fail-closed arity table for all 49 production Metro factory `create` calls wired by
    `UiWithLoadedPreferencesGraphImpl.<init>`. Any unexpected class returns `none`. -/
private def lpgProductionFactoryArity : String → Option Nat
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory" => some 0
  | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory" => some 0
  | "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory" => some 0
  | "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory" => some 1
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory" => some 1
  | "com/alexvanyo/composelife/model/CellStateParser$MetroFactory" => some 1
  | "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory" => some 1
  | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory" => some 1
  | "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory" => some 1
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory" => some 2
  | "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory" => some 3
  | "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory" => some 5
  | "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory" => some 5
  | "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory" => some 5
  | "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory" => some 5
  | "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory" => some 5
  | "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory" => some 6
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory" => some 7
  | "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory" => some 16
  | _ => none

private def lpgIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "com/alexvanyo/composelife/DesktopApplicationGraph" =>
    sub == lpgClsAppGraphImpl
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph" =>
    sub == lpgClsLoadedPrefsGraphImpl
  | _ => sub == sup

private def lpgExtCheckCast (cls : String) (ext : LpgExt) : Option LpgVal :=
  match cls, ext with
  | "dev/zacsweers/metro/Provider", .tracedProviderRef _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .doubleCheckRef _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .delegateFactoryRef _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .metroFactory _ _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .providerOf _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .parentProvider _ => some (.ext ext)
  | "java/lang/Object", _ => some (.ext ext)
  | "java/lang/AutoCloseable", .emptyCloseable => some (.ext ext)
  | "java/lang/AutoCloseable", .sectionCloseable _ => some (.ext ext)
  | _, _ => none

private def lpgResolveStatic (_st : LpgState) (cls field _desc : String) : Option LpgVal :=
  match field, cls with
  | "INSTANCE", "androidx/tracing/EmptyCloseable" => some (.ext .emptyCloseable)
  | _, _ => none

private def lpgStepNewClass (st : LpgState) (cls : String) :
    Option LpgState ⊕ Option LpgVal :=
  if cls == "dev/zacsweers/metro/trace/internal/TracedProvider" then
    let tpId := st.heap.nextTpId
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.tracedProviderRef tpId) :: st.stack
      heap := { st.heap with nextTpId := tpId + 1 } })
  else if cls == "dev/zacsweers/metro/internal/DelegateFactory" then
    let dfId := st.heap.nextDfId
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.delegateFactoryRef dfId) :: st.stack
      heap := { st.heap with nextDfId := dfId + 1 } })
  else
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with
      pc := st.pc + 1
      stack := .heapRef addr :: st.stack
      jvmHeap := jh' })

private def lpgStepGetField (st : LpgState) (cls field _desc : String) :
    Option LpgState ⊕ Option LpgVal :=
  match field, cls, st.stack with
  | "metadata", "androidx/tracing/EventMetadataCloseable",
      .ext (.eventMetadataCloseable name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.eventMetadata name) :: rest })
  | "closeable", "androidx/tracing/EventMetadataCloseable",
      .ext (.eventMetadataCloseable name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.sectionCloseable name) :: rest })
  | _, _, _ => .inr none

private def lpgStepInvokeStatic (st : LpgState) (cls method desc : String) :
    Option LpgState ⊕ Option LpgVal :=
  if method == "create" then
    match lpgProductionFactoryArity cls with
    | some arity =>
      match lpgPopNRev arity [] st.stack with
      | some (args, rest) =>
        let deps := args.map valToLpgRef
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.metroFactory cls deps) :: rest
          heap := { st.heap with wiredFactoriesRev := (cls, deps) :: st.heap.wiredFactoriesRev } })
      | none => .inr none
    | none => .inr none
  else
  match cls with
  | "dev/zacsweers/metro/internal/DoubleCheck" =>
    match method, desc, st.stack with
    | "provider", _, .ext (.tracedProviderRef tpId) :: rest =>
      match lpgLookupTp st.heap.tracedProvidersRev tpId with
      | some (tyName, _) =>
        let dcId := st.heap.nextDcId
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.doubleCheckRef dcId) :: rest
          heap := { st.heap with
            nextDcId := dcId + 1
            doubleChecksRev := (dcId, tyName, tpId) :: st.heap.doubleChecksRev } })
      | none => .inr none
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/internal/DelegateFactory" =>
    match method, desc, st.stack with
    | "setDelegate", _, delegate :: .ext (.delegateFactoryRef dfId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          delegateBindingsRev := (dfId, valToLpgRef delegate) :: st.heap.delegateBindingsRev } })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/ProviderKt" =>
    match method, desc, st.stack with
    | "providerOf", _, v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.providerOf (valToLpgRef v)) :: rest })
    | _, _, _ => .inr none
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, desc, st.stack with
    | "checkNotNullParameter", _, .str _ :: .null :: _ => .inr none
    | "checkNotNullParameter", _, .str _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUiWithLoadedPreferences$MetroFactory" =>
    match method, desc, st.stack with
    | "newInstance", _, detailPaneProv :: cellPaneProv :: holderProv :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composeLifeAppUiWithLoadedPrefs
          (valToLpgRef holderProv) (valToLpgRef cellPaneProv) (valToLpgRef detailPaneProv)) :: rest })
    | _, _, _ => .inr none
  | _ => .inr none

private def lpgStepInvokeVirtual (st : LpgState) (cls method desc : String) :
    Option LpgState ⊕ Option LpgVal :=
  match cls with
  | "dev/zacsweers/metro/internal/GraphLifecycleState" =>
    match method, desc, st.stack with
    | "checkOpen", _, .heapRef lcAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef lcAddr) "closed" with
      | some (.i32 0) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/trace/internal/MetroTraceContext" =>
    match method, desc, st.stack with
    | "instant", _, _ :: _ :: _ :: _ :: _ :: .str evName :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with traceInstantsRev := evName :: st.heap.traceInstantsRev } })
    | "child", _, .str childName :: .heapRef parentCtx :: rest =>
      match st.jvmHeap.readField? (.heapRef parentCtx) "tracer",
            st.jvmHeap.readField? (.heapRef parentCtx) "category",
            st.jvmHeap.readField? (.heapRef parentCtx) "graphPath" with
      | some tr, some cat, some (.str pPath) =>
        let (childAddr, jh') := st.jvmHeap.allocFast (.instance lpgClsTraceContext [
          ("tracer", tr),
          ("category", cat),
          ("graphName", .str childName),
          ("graphPath", .str (pPath ++ "." ++ childName))
        ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef childAddr :: rest, jvmHeap := jh' })
      | _, _, _ => .inr none
    | "getTracer", _, .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "tracer" with
      | some tr => .inl (some { st with pc := st.pc + 1, stack := tr :: rest })
      | none => .inr none
    | "getCategory", _, .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "category" with
      | some cat => .inl (some { st with pc := st.pc + 1, stack := cat :: rest })
      | none => .inr none
    | "getGraphName", _, .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "graphName" with
      | some gn => .inl (some { st with pc := st.pc + 1, stack := gn :: rest })
      | none => .inr none
    | "getGraphPath", _, .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "graphPath" with
      | some gp => .inl (some { st with pc := st.pc + 1, stack := gp :: rest })
      | none => .inr none
    | _, _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, desc, st.stack with
    | "isCategoryEnabled", _, .str _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: rest })
    | "beginSectionWithMetadata", _,
        .i32 _ :: _ :: .str secName :: .str _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.eventMetadataCloseable secName) :: rest
        heap := { st.heap with
          openedTraceSectionsRev := secName :: st.heap.openedTraceSectionsRev } })
    | _, _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, desc, st.stack with
    | "addMetadataEntry", _, .str _ :: .str _ :: .ext (.eventMetadata _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "dispatchToTraceSink", _, .ext (.eventMetadata secName) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          dispatchedTraceSectionsRev := secName :: st.heap.dispatchedTraceSectionsRev } })
    | _, _, _ => .inr none
  | _ => .inr none

private def lpgStepInvokeSpecial (st : LpgState) (cls method desc : String) :
    Option LpgState ⊕ Option LpgVal :=
  match cls with
  | "dev/zacsweers/metro/trace/internal/TracedProvider" =>
    match method, desc, st.stack with
    | "<init>", _, delegate :: _ :: .str tyName :: _ :: _ :: .ext (.tracedProviderRef tpId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          tracedProvidersRev := (tpId, tyName, valToLpgRef delegate) :: st.heap.tracedProvidersRev } })
    | _, _, _ => .inr none
  | "dev/zacsweers/metro/internal/DelegateFactory" =>
    match method, desc, st.stack with
    | "<init>", _, .ext (.delegateFactoryRef _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "java/lang/Object" =>
    match method, desc, st.stack with
    | "<init>", _, .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Companion" =>
    match method, desc, st.stack with
    | "<init>", _, .heapRef _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Impl" =>
    match method, desc, st.stack with
    | "<init>", _, .null :: appArgs :: tracer :: .heapRef addr :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          lastAppGraphInit3 := some (addr, valToLpgRef tracer, valToLpgRef appArgs) } })
    | _, _, _ => .inr none
  | _ => .inr none

private def lpgStepInvokeInterface (st : LpgState) (cls method desc : String) :
    Option LpgState ⊕ Option LpgVal :=
  match cls with
  | "java/lang/AutoCloseable" =>
    match method, desc, st.stack with
    | "close", _, .ext .emptyCloseable :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "close", _, .ext (.sectionCloseable secName) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          closedTraceSectionsRev := secName :: st.heap.closedTraceSectionsRev } })
    | _, _, _ => .inr none
  | _ => .inr none

def lpgHooks : Jvm.JvmHooks LpgExt LpgHeap where
  resolveStatic := lpgResolveStatic
  stepNewClass := lpgStepNewClass
  stepGetField := lpgStepGetField
  checkCast := Jvm.defaultCheckCast lpgExtCheckCast
  isSubtypeOf := lpgIsSubtypeOf
  stepInvokeStatic := lpgStepInvokeStatic
  stepInvokeVirtual := lpgStepInvokeVirtual
  stepInvokeSpecial := lpgStepInvokeSpecial
  stepInvokeInterface := lpgStepInvokeInterface

local instance : Jvm.HasDefaultIsZero lpgHooks := ⟨rfl⟩

/-! ### Helper Predicates & Expected Production Wiring Specification -/

private def lpgBytesPrefix (pat bs : List UInt8) : Bool :=
  match pat, bs with
  | [], _ => true
  | p :: ps, b :: bs' => p == b && lpgBytesPrefix ps bs'
  | _, [] => false

private def lpgHasTestOrFakeBytes : List UInt8 → Bool
  | 84 :: 101 :: 115 :: 116 :: _ => true -- ASCII "Test"
  | 70 :: 97 :: 107 :: 101 :: _ => true  -- ASCII "Fake"
  | _ :: rest => lpgHasTestOrFakeBytes rest
  | [] => false

/-- True iff `cls` is a production ComposeLife factory (under `com/alexvanyo/composelife/`,
    containing neither `"Test"` nor `"Fake"`). -/
def lpgIsProductionFactoryClass (cls : String) : Bool :=
  let bs := cls.toUTF8.data.toList
  lpgBytesPrefix "com/alexvanyo/composelife/".toUTF8.data.toList bs &&
    !lpgHasTestOrFakeBytes bs

/-- Exact list of all 49 production Metro factory classes wired by
    `UiWithLoadedPreferencesGraphImpl.<init>` in initialization order. -/
def expectedLoadedPrefsProductionFactories : List String := [
  "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory",
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory",
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory",
  "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory",
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory",
  "com/alexvanyo/composelife/model/CellStateParser$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory",
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory",
  "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory",
  "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory",
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory",
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory",
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/ImmutableCellWindow$MetroFactory",
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory",
  "com/alexvanyo/composelife/ui/util/DesktopClipboardWriter$MetroFactory",
  "com/alexvanyo/composelife/ui/util/ClipboardReaderWriterImpl$MetroFactory",
  "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindWindowStateMetroFactory",
  "com/alexvanyo/composelife/ui/util/DesktopFullscreenModeManager$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/MutableCellWindow$MetroFactory",
  "com/alexvanyo/composelife/ui/app/action/ClipboardCellStatePreview$MetroFactory",
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory",
  "com/alexvanyo/composelife/ui/app/action/CellUniverseActionCard$MetroFactory",
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverseOverlay$MetroFactory",
  "com/alexvanyo/composelife/ui/app/InteractiveCellUniverse$MetroFactory",
  "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/FullscreenSettingsDetailPane$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/SelectionBoxOverlay$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/SelectionOverlay$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory",
]

private theorem expectedLoadedPrefsProductionFactories_all_production :
    expectedLoadedPrefsProductionFactories.all lpgIsProductionFactoryClass = true := by
  decide

/-- All 15 factories in `UiWithLoadedPreferencesGraphImpl` that consume `ComposeLifePreferences`
    from the parent `AppScope` (`defaultComposeLifePreferencesProvider`). -/
def expectedLoadedPrefsPreferencesConsumers : List String := [
  "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory",
]

/-- All 18 factories in `UiWithLoadedPreferencesGraphImpl` that consume
    `LoadedComposeLifePreferencesHolder` (`providesLoadedComposeLifePreferencesHolderProvider`). -/
def expectedLoadedPrefsHolderConsumers : List String := [
  "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory",
  "com/alexvanyo/composelife/ui/app/action/InlineEditPane$MetroFactory",
  "com/alexvanyo/composelife/ui/settings/InlineSettingsPane$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/NonInteractableCells$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/InteractableCells$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory",
]

/-- All 6 factories in `UiWithLoadedPreferencesGraphImpl` that consume `ComposeLifeDispatchers`
    from the parent `AppScope` (`defaultComposeLifeDispatchersProvider`). -/
def expectedLoadedPrefsDispatcherConsumers : List String := [
  "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory",
  "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory",
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory",
  "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory",
  "com/alexvanyo/composelife/ui/app/component/GameOfLifeProgressIndicator$MetroFactory",
  "com/alexvanyo/composelife/ui/app/CellUniversePane$MetroFactory",
]

/-- Resolves one level of `TracedProvider` indirection to its underlying `LpgRef`. -/
private def lpgResolveDep (tps : List (Nat × String × LpgRef)) : LpgRef → LpgRef
  | .tracedProvider tpId =>
    match lpgLookupTp tps tpId with
    | some (_, del) => del
    | none => .other
  | r => r

/-- Single-pass O(n) extractor returning the exact list of wired factory classes that consume
    `targetRef` (either directly or via a `TracedProvider` delegating to `targetRef`). -/
def consumersOfRef (wired : List (String × List LpgRef))
    (tps : List (Nat × String × LpgRef)) (targetRef : LpgRef) : List String :=
  (wired.filter fun p => p.2.any fun d => lpgResolveDep tps d == targetRef).map Prod.fst

/-- Constructs the parent `DesktopApplicationGraph$Impl` + `DesktopUiGraphImpl` + uninitialized
    `UiWithLoadedPreferencesGraphImpl` heap layout matching Metro's live runtime state. -/
private def mkLoadedPrefsInitHeap (tracerId uiArgsId : Nat) (uiClosed : UInt32) :
    Jvm.JvmHeap LpgExt :=
  let (_, j1) := ({} : Jvm.JvmHeap LpgExt).allocFast (.instance lpgClsAppGraphImpl [
    ("defaultComposeLifeDispatchersProvider", .ext (.parentProvider "defaultComposeLifeDispatchersProvider")),
    ("defaultComposeLifePreferencesProvider", .ext (.parentProvider "defaultComposeLifePreferencesProvider")),
    ("flatLeanHashLifeAlgorithmProvider", .ext (.parentProvider "flatLeanHashLifeAlgorithmProvider")),
    ("hashLifeAlgorithmProvider", .ext (.parentProvider "hashLifeAlgorithmProvider")),
    ("leanHashLifeAlgorithmProvider", .ext (.parentProvider "leanHashLifeAlgorithmProvider")),
    ("patternCollectionRepositoryImplProvider", .ext (.parentProvider "patternCollectionRepositoryImplProvider")),
    ("providesCellStateQueriesProvider", .ext (.parentProvider "providesCellStateQueriesProvider")),
    ("providesFileSystemProvider", .ext (.parentProvider "providesFileSystemProvider")),
    ("providesImageLoaderProvider", .ext (.parentProvider "providesImageLoaderProvider")),
    ("providesLoggerProvider", .ext (.parentProvider "providesLoggerProvider")),
    ("providesRandomProvider", .ext (.parentProvider "providesRandomProvider")),
  ])
  let (_, j2) := j1.allocFast (.instance lpgClsTraceContext [
    ("tracer", .ext (.tracer tracerId)),
    ("category", .str "dev.zacsweers.metro"),
    ("graphName", .str "DesktopUiGraph"),
    ("graphPath", .str "DesktopApplicationGraph.DesktopUiGraph"),
  ])
  let (_, j3) := j2.allocFast (.instance lpgClsLifecycle [("closed", .i32 uiClosed)])
  let (_, j4) := j3.allocFast (.instance lpgClsUiGraphImpl [
    ("desktopApplicationGraphImpl", .heapRef 0),
    ("uiGraphArgumentsInstance", .ext (.uiGraphArgs uiArgsId)),
    ("metroTraceContext", .heapRef 1),
    ("metroLifecycle", .heapRef 2),
  ])
  (j4.allocFast (.instance lpgClsLoadedPrefsGraphImpl [])).2

private def mkLoadedPrefsMidHeap (tracerId uiArgsId : Nat)
    (obj4Fields : List (String × LpgVal)) : Jvm.JvmHeap LpgExt :=
  let (_, j1) := ({} : Jvm.JvmHeap LpgExt).allocFast (.instance lpgClsAppGraphImpl [
    ("defaultComposeLifeDispatchersProvider", .ext (.parentProvider "defaultComposeLifeDispatchersProvider")),
    ("defaultComposeLifePreferencesProvider", .ext (.parentProvider "defaultComposeLifePreferencesProvider")),
    ("flatLeanHashLifeAlgorithmProvider", .ext (.parentProvider "flatLeanHashLifeAlgorithmProvider")),
    ("hashLifeAlgorithmProvider", .ext (.parentProvider "hashLifeAlgorithmProvider")),
    ("leanHashLifeAlgorithmProvider", .ext (.parentProvider "leanHashLifeAlgorithmProvider")),
    ("patternCollectionRepositoryImplProvider", .ext (.parentProvider "patternCollectionRepositoryImplProvider")),
    ("providesCellStateQueriesProvider", .ext (.parentProvider "providesCellStateQueriesProvider")),
    ("providesFileSystemProvider", .ext (.parentProvider "providesFileSystemProvider")),
    ("providesImageLoaderProvider", .ext (.parentProvider "providesImageLoaderProvider")),
    ("providesLoggerProvider", .ext (.parentProvider "providesLoggerProvider")),
    ("providesRandomProvider", .ext (.parentProvider "providesRandomProvider")),
  ])
  let (_, j2) := j1.allocFast (.instance lpgClsTraceContext [
    ("tracer", .ext (.tracer tracerId)),
    ("category", .str "dev.zacsweers.metro"),
    ("graphName", .str "DesktopUiGraph"),
    ("graphPath", .str "DesktopApplicationGraph.DesktopUiGraph"),
  ])
  let (_, j3) := j2.allocFast (.instance lpgClsLifecycle [("closed", .i32 0)])
  let (_, j4) := j3.allocFast (.instance lpgClsUiGraphImpl [
    ("desktopApplicationGraphImpl", .heapRef 0),
    ("uiGraphArgumentsInstance", .ext (.uiGraphArgs uiArgsId)),
    ("metroTraceContext", .heapRef 1),
    ("metroLifecycle", .heapRef 2),
  ])
  let (_, j5) := j4.allocFast (.instance lpgClsLoadedPrefsGraphImpl obj4Fields)
  (j5.allocFast (.instance lpgClsTraceContext [
    ("tracer", .ext (.tracer tracerId)),
    ("category", .str "dev.zacsweers.metro"),
    ("graphName", .str "UiWithLoadedPreferencesGraph"),
    ("graphPath", .str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph"),
  ])).2

private def mkMid237State (tracerId uiArgsId loadedPrefsArgsId : Nat) (traceEnabled : Bool) :
    LpgState :=
  let obj4Fields : List (String × LpgVal) := [
    ("desktopClipboardReaderProvider", .ext (.tracedProviderRef 14)),
    ("bindClipboardProvider", .ext (.tracedProviderRef 12)),
    ("thumbnailImmutableCellWindowProvider", .ext (.tracedProviderRef 11)),
    ("cellWindowImplProvider", .ext (.delegateFactoryRef 0)),
    ("cellStateParserProvider", .ext (.tracedProviderRef 10)),
    ("providesClockProvider", .ext (.tracedProviderRef 9)),
    ("flexibleCellStateSerializerProvider", .ext (.tracedProviderRef 8)),
    ("configurableGameOfLifeAlgorithmProvider", .ext (.tracedProviderRef 2)),
    ("providesLoadedComposeLifePreferencesHolderProvider", .ext (.doubleCheckRef 0)),
    ("metroTraceContext", .heapRef 5),
    ("uiWithLoadedPreferencesGraphArgumentsInstance", .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId)),
    ("desktopUiGraphImpl", .heapRef 3),
  ]
  let hp : LpgHeap := {
    traceEnabled := traceEnabled
    nextTpId := 15
    tracedProvidersRev := [
      (14, "DesktopClipboardReader", .metroFactory "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory"),
      (12, "Clipboard", .metroFactory "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory"),
      (13, "UiGraphArguments", .providerOf uiArgsId),
      (11, "ThumbnailImmutableCellWindow", .metroFactory "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory"),
      (10, "CellStateParser", .metroFactory "com/alexvanyo/composelife/model/CellStateParser$MetroFactory"),
      (9, "Clock", .metroFactory "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory"),
      (8, "FlexibleCellStateSerializer", .metroFactory "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory"),
      (2, "ConfigurableGameOfLifeAlgorithm", .metroFactory "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory"),
      (7, "FlatLeanHashLifeAlgorithm", .parentProvider "flatLeanHashLifeAlgorithmProvider"),
      (6, "LeanHashLifeAlgorithm", .parentProvider "leanHashLifeAlgorithmProvider"),
      (5, "HashLifeAlgorithm", .parentProvider "hashLifeAlgorithmProvider"),
      (4, "NaiveGameOfLifeAlgorithm", .metroFactory "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory"),
      (3, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (0, "LoadedComposeLifePreferencesHolder", .metroFactory "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory"),
      (1, "UiWithLoadedPreferencesGraphArguments", .providerOf loadedPrefsArgsId),
    ]
    nextDcId := 1
    doubleChecksRev := [(0, "LoadedComposeLifePreferencesHolder", 0)]
    nextDfId := 1
    wiredFactoriesRev := [
      ("com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory", [.tracedProvider 12]),
      ("com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory", [.tracedProvider 13]),
      ("com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory", [.delegateFactory 0]),
      ("com/alexvanyo/composelife/model/CellStateParser$MetroFactory", [.tracedProvider 8]),
      ("com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory", []),
      ("com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory", [.parentProvider "defaultComposeLifeDispatchersProvider"]),
      ("com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory", [.tracedProvider 3, .tracedProvider 4, .tracedProvider 5, .tracedProvider 6, .tracedProvider 7]),
      ("com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory", [.parentProvider "defaultComposeLifeDispatchersProvider"]),
      ("com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory", [.tracedProvider 1]),
    ]
  }
  { (lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))]
      (mkLoadedPrefsMidHeap tracerId uiArgsId obj4Fields) hp) with pc := 237 }

private def mkMid627State (tracerId uiArgsId loadedPrefsArgsId : Nat) (traceEnabled : Bool) :
    LpgState :=
  let obj4Fields : List (String × LpgVal) := [
    ("settingUiProvider", .ext (.tracedProviderRef 15)),
    ("desktopClipboardReaderProvider", .ext (.tracedProviderRef 14)),
    ("bindClipboardProvider", .ext (.tracedProviderRef 12)),
    ("thumbnailImmutableCellWindowProvider", .ext (.tracedProviderRef 11)),
    ("cellWindowImplProvider", .ext (.delegateFactoryRef 0)),
    ("cellStateParserProvider", .ext (.tracedProviderRef 10)),
    ("providesClockProvider", .ext (.tracedProviderRef 9)),
    ("flexibleCellStateSerializerProvider", .ext (.tracedProviderRef 8)),
    ("configurableGameOfLifeAlgorithmProvider", .ext (.tracedProviderRef 2)),
    ("providesLoadedComposeLifePreferencesHolderProvider", .ext (.doubleCheckRef 0)),
    ("metroTraceContext", .heapRef 5),
    ("uiWithLoadedPreferencesGraphArgumentsInstance", .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId)),
    ("desktopUiGraphImpl", .heapRef 3),
  ]
  let hp : LpgHeap := {
    traceEnabled := traceEnabled
    nextTpId := 45
    tracedProvidersRev := [
      (15, "SettingUi", .metroFactory "com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory"),
      (43, "CellStatePruningPeriodUi", .metroFactory "com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory"),
      (44, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (41, "EnableWindowShapeClippingUi", .metroFactory "com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory"),
      (42, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (39, "ClipboardWatchingOnboardingCompletedUi", .metroFactory "com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory"),
      (40, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (37, "EnableClipboardWatchingUi", .metroFactory "com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory"),
      (38, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (35, "DoNotKeepProcessUi", .metroFactory "com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory"),
      (36, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (33, "DisableOpenGLUi", .metroFactory "com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory"),
      (34, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (31, "DisableAGSLUi", .metroFactory "com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory"),
      (32, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (28, "PatternCollectionsUi", .metroFactory "com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory"),
      (30, "DesktopTimeZoneHolder", .metroFactory "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory"),
      (29, "PatternCollectionRepositoryImpl", .parentProvider "patternCollectionRepositoryImplProvider"),
      (26, "PatternCollectionsSynchronizationPeriodUi", .metroFactory "com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory"),
      (27, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (24, "SynchronizePatternCollectionsOnMeteredNetworkUi", .metroFactory "com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory"),
      (25, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (22, "CellShapeConfigUi", .metroFactory "com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory"),
      (23, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (20, "DarkThemeConfigUi", .metroFactory "com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory"),
      (21, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (19, "CellStatePreviewUi", .metroFactory "com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory"),
      (17, "AlgorithmImplementationUi", .metroFactory "com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory"),
      (18, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (16, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (14, "DesktopClipboardReader", .metroFactory "com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory"),
      (12, "Clipboard", .metroFactory "com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory"),
      (13, "UiGraphArguments", .providerOf uiArgsId),
      (11, "ThumbnailImmutableCellWindow", .metroFactory "com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory"),
      (10, "CellStateParser", .metroFactory "com/alexvanyo/composelife/model/CellStateParser$MetroFactory"),
      (9, "Clock", .metroFactory "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory"),
      (8, "FlexibleCellStateSerializer", .metroFactory "com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory"),
      (2, "ConfigurableGameOfLifeAlgorithm", .metroFactory "com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory"),
      (7, "FlatLeanHashLifeAlgorithm", .parentProvider "flatLeanHashLifeAlgorithmProvider"),
      (6, "LeanHashLifeAlgorithm", .parentProvider "leanHashLifeAlgorithmProvider"),
      (5, "HashLifeAlgorithm", .parentProvider "hashLifeAlgorithmProvider"),
      (4, "NaiveGameOfLifeAlgorithm", .metroFactory "com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory"),
      (3, "DefaultComposeLifePreferences", .parentProvider "defaultComposeLifePreferencesProvider"),
      (0, "LoadedComposeLifePreferencesHolder", .metroFactory "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory"),
      (1, "UiWithLoadedPreferencesGraphArguments", .providerOf loadedPrefsArgsId),
    ]
    nextDcId := 1
    doubleChecksRev := [(0, "LoadedComposeLifePreferencesHolder", 0)]
    nextDfId := 1
    wiredFactoriesRev := [
      ("com/alexvanyo/composelife/ui/settings/SettingUi$MetroFactory", [.doubleCheck 0, .tracedProvider 16, .tracedProvider 17, .tracedProvider 19, .tracedProvider 20, .tracedProvider 22, .tracedProvider 24, .tracedProvider 26, .tracedProvider 28, .tracedProvider 31, .tracedProvider 33, .tracedProvider 35, .tracedProvider 37, .tracedProvider 39, .tracedProvider 41, .tracedProvider 43]),
      ("com/alexvanyo/composelife/ui/settings/CellStatePruningPeriodUi$MetroFactory", [.doubleCheck 0, .tracedProvider 44]),
      ("com/alexvanyo/composelife/ui/settings/EnableWindowShapeClippingUi$MetroFactory", [.doubleCheck 0, .tracedProvider 42]),
      ("com/alexvanyo/composelife/ui/settings/ClipboardWatchingOnboardingCompletedUi$MetroFactory", [.doubleCheck 0, .tracedProvider 40]),
      ("com/alexvanyo/composelife/ui/settings/EnableClipboardWatchingUi$MetroFactory", [.doubleCheck 0, .tracedProvider 38]),
      ("com/alexvanyo/composelife/ui/settings/DoNotKeepProcessUi$MetroFactory", [.doubleCheck 0, .tracedProvider 36]),
      ("com/alexvanyo/composelife/ui/settings/DisableOpenGLUi$MetroFactory", [.doubleCheck 0, .tracedProvider 34]),
      ("com/alexvanyo/composelife/ui/settings/DisableAGSLUi$MetroFactory", [.doubleCheck 0, .tracedProvider 32]),
      ("com/alexvanyo/composelife/ui/settings/PatternCollectionsUi$MetroFactory", [.tracedProvider 29, .tracedProvider 9, .tracedProvider 30]),
      ("com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder$MetroFactory", []),
      ("com/alexvanyo/composelife/ui/settings/PatternCollectionsSynchronizationPeriodUi$MetroFactory", [.doubleCheck 0, .tracedProvider 27]),
      ("com/alexvanyo/composelife/ui/settings/SynchronizePatternCollectionsOnMeteredNetworkUi$MetroFactory", [.doubleCheck 0, .tracedProvider 25]),
      ("com/alexvanyo/composelife/ui/settings/CellShapeConfigUi$MetroFactory", [.doubleCheck 0, .tracedProvider 23]),
      ("com/alexvanyo/composelife/ui/settings/DarkThemeConfigUi$MetroFactory", [.doubleCheck 0, .tracedProvider 21]),
      ("com/alexvanyo/composelife/ui/settings/CellStatePreviewUi$MetroFactory", [.tracedProvider 11]),
      ("com/alexvanyo/composelife/ui/settings/AlgorithmImplementationUi$MetroFactory", [.doubleCheck 0, .tracedProvider 18]),
      ("com/alexvanyo/composelife/ui/util/DesktopClipboardReader$MetroFactory", [.tracedProvider 12]),
      ("com/alexvanyo/composelife/scopes/DesktopUiBindings$Companion$BindClipboardMetroFactory", [.tracedProvider 13]),
      ("com/alexvanyo/composelife/ui/cells/ThumbnailImmutableCellWindow$MetroFactory", [.delegateFactory 0]),
      ("com/alexvanyo/composelife/model/CellStateParser$MetroFactory", [.tracedProvider 8]),
      ("com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory", []),
      ("com/alexvanyo/composelife/model/FlexibleCellStateSerializer$MetroFactory", [.parentProvider "defaultComposeLifeDispatchersProvider"]),
      ("com/alexvanyo/composelife/algorithm/ConfigurableGameOfLifeAlgorithm$MetroFactory", [.tracedProvider 3, .tracedProvider 4, .tracedProvider 5, .tracedProvider 6, .tracedProvider 7]),
      ("com/alexvanyo/composelife/algorithm/NaiveGameOfLifeAlgorithm$MetroFactory", [.parentProvider "defaultComposeLifeDispatchersProvider"]),
      ("com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesScopeBindings$Companion$ProvidesLoadedComposeLifePreferencesHolderMetroFactory", [.tracedProvider 1]),
    ]
  }
  { (lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))]
      (mkLoadedPrefsMidHeap tracerId uiArgsId obj4Fields) hp) with pc := 627 }

private theorem uiWithLoadedPrefsGraph_init_chunk1 (fRem tracerId uiArgsId loadedPrefsArgsId : Nat)
    (traceEnabled : Bool) :
    let jh0 := mkLoadedPrefsInitHeap tracerId uiArgsId 0
    let st0 := lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jh0 { traceEnabled := traceEnabled }
    Jvm.runJvmResFast lpgHooks (fRem + 237)
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      0 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog st0 =
    Jvm.runJvmResFast lpgHooks fRem
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      237 (DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog.drop 237)
      (mkMid237State tracerId uiArgsId loadedPrefsArgsId traceEnabled) := by
  intro jh0 st0
  jvm_rfl

private theorem uiWithLoadedPrefsGraph_init_chunk2 (fRem tracerId uiArgsId loadedPrefsArgsId : Nat)
    (traceEnabled : Bool) :
    Jvm.runJvmResFast lpgHooks (fRem + 390)
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      237 (DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog.drop 237)
      (mkMid237State tracerId uiArgsId loadedPrefsArgsId traceEnabled) =
    Jvm.runJvmResFast lpgHooks fRem
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      627 (DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog.drop 627)
      (mkMid627State tracerId uiArgsId loadedPrefsArgsId traceEnabled) := by
  jvm_rfl

private theorem lpg_run_tail_then_getAppUi {α : Type}
    (handlers : List Jvm.JvmExceptionHandler)
    (fInit fTail fGet : Nat)
    (pInit pGet : List Jvm.JvmInstr)
    (st0 stMid : LpgState) (hpc0 : st0.pc = 0) (midPc : Nat)
    (hPrefix : Jvm.runJvmResFast lpgHooks fInit pInit 0 pInit st0 =
      Jvm.runJvmResFast lpgHooks fTail pInit midPc (pInit.drop midPc) stMid)
    (mkGet : LpgState → LpgState) (hpc1 : ∀ s, (mkGet s).pc = 0)
    (vInit : LpgVal) (oGet : Jvm.JvmExecOutcome LpgExt)
    (proj : LpgState → α) (expected : α)
    (h : ((Jvm.runJvmResFast lpgHooks fTail pInit midPc (pInit.drop midPc) stMid).bind fun (r0, s0) =>
          (Jvm.runJvmResWithHandlersFast lpgHooks handlers (fun _ _ => none) fGet pGet 0 pGet (mkGet s0)).map
            fun (r1, s1) => (r0, r1, proj s1)) = some (vInit, oGet, expected)) :
    ∃ s0 s1,
      Jvm.runJvmRes lpgHooks fInit pInit st0 = some (vInit, s0) ∧
      Jvm.runJvmResWithHandlers lpgHooks handlers (fun _ _ => none) fGet pGet (mkGet s0) = some (oGet, s1) ∧
      proj s1 = expected := by
  rw [← hPrefix] at h
  cases hr0 : Jvm.runJvmResFast lpgHooks fInit pInit 0 pInit st0 with
  | none => simp [hr0] at h
  | some p0 =>
    rcases p0 with ⟨r0, s0⟩
    simp only [hr0, Option.bind_some] at h
    cases hr1 : Jvm.runJvmResWithHandlersFast lpgHooks handlers (fun _ _ => none) fGet pGet 0 pGet (mkGet s0) with
    | none => simp [hr1] at h
    | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      simp only [hr1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, hp⟩
      exact ⟨s0, s1,
        Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc0 hr0,
        Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ (hpc1 s0) hr1,
        hp⟩

/-! ### 1. `DesktopApplicationGraph$Companion` (3 methods — closes `DesktopApplicationGraph$Factory`) -/

/-- `DesktopApplicationGraph$Companion.<init>()` calls `Object.<init>()` and returns. -/
theorem desktopAppGraph_Companion_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap LpgExt).allocFast (.instance lpgClsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes lpgHooks 10 DesktopApplicationGraph_Companion_init_prog
        (lpgInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

/-- `DesktopApplicationGraph$Companion.<clinit>()` constructs the singleton `$$INSTANCE` and
    stores it in static field `DesktopApplicationGraph$Companion.$$INSTANCE`. -/
theorem desktopAppGraph_Companion_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes lpgHooks 15 DesktopApplicationGraph_Companion_clinit_prog
        (lpgInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? lpgClsCompanion "$$INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-- `DesktopApplicationGraph$Companion.create(tracer, appArgs)` validates both non-null parameters,
    constructs a non-null `DesktopApplicationGraph$Impl` via the 3-arg synthetic `<init>` (with
    `null` `DefaultConstructorMarker`), and returns it as `DesktopApplicationGraph` — matching
    `DesktopApplicationGraph$Factory$Impl.create`. -/
theorem desktopAppGraph_Companion_create_equiv (tracerId appArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap LpgExt).allocFast (.instance lpgClsCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes lpgHooks 30 DesktopApplicationGraph_Companion_create_prog
        (lpgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId))] jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.heap.lastAppGraphInit3 = some (1, .tracer tracerId, .appArgs appArgsId) := by
  jvm_prove

/-! ### 2. `UiWithLoadedPreferencesGraphImpl` — Production Wiring, `ComposeLifePreferencesProvider`,
    `DelegateFactory` Cycle Resolution, Lifecycle Enforcement & `getComposeLifeAppUiWithLoadedPreferences` -/

/-- `UiWithLoadedPreferencesGraphImpl.<init>` fails closed when the parent `DesktopUiGraphImpl`'s
    `GraphLifecycleState` is already closed (`closed = 1`), before allocating any providers. -/
theorem uiWithLoadedPrefsGraph_init_closedParent_rejected
    (tracerId uiArgsId loadedPrefsArgsId : Nat) :
    let jh0 := mkLoadedPrefsInitHeap tracerId uiArgsId 1
    Jvm.runJvmRes lpgHooks 25
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      (lpgInit [(0, .heapRef 4), (1, .heapRef 3),
        (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jh0) = none := by
  jvm_prove

private def summarizeLoadedPrefsChain (st : LpgState) :
    List String × List String × List String × List String × List (Nat × LpgRef) × Option (String × LpgRef) ×
      Option LpgVal × Option LpgVal × List String × List String × List String :=
  let wired := st.heap.wiredFactoriesRev.reverse
  let tps := st.heap.tracedProvidersRev
  ( wired.map Prod.fst,
    consumersOfRef wired tps (.parentProvider "defaultComposeLifePreferencesProvider"),
    consumersOfRef wired tps (.doubleCheck 0),
    consumersOfRef wired tps (.parentProvider "defaultComposeLifeDispatchersProvider"),
    st.heap.delegateBindingsRev,
    lpgLookupTp tps 69,
    st.jvmHeap.readField? (.heapRef 4) "providesLoadedComposeLifePreferencesHolderProvider",
    st.jvmHeap.readField? (.heapRef 5) "graphPath",
    st.heap.traceInstantsRev.reverse,
    st.heap.openedTraceSectionsRev.reverse,
    st.heap.closedTraceSectionsRev.reverse )

private theorem uiWithLoadedPrefsGraph_endToEnd_traceOff
    (tracerId uiArgsId loadedPrefsArgsId : Nat) :
    let jh0 := mkLoadedPrefsInitHeap tracerId uiArgsId 0
    let st0 := lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jh0 { traceEnabled := false }
    ∃ stInit stAppUi,
      Jvm.runJvmRes lpgHooks 1150
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        st0 = some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers lpgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_prog
        (lpgReset stInit [(0, .heapRef 4)]) =
        some (.returned (.ext (.composeLifeAppUiWithLoadedPrefs
          (.doubleCheck 0) (.tracedProvider 45) (.tracedProvider 67))), stAppUi) ∧
      stAppUi.heap.wiredFactoriesRev.reverse.map Prod.fst = expectedLoadedPrefsProductionFactories ∧
      stAppUi.heap.wiredFactoriesRev.reverse.length = 49 ∧
      stAppUi.heap.wiredFactoriesRev.reverse.all (fun p => lpgIsProductionFactoryClass p.1) = true ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifePreferencesProvider") =
        expectedLoadedPrefsPreferencesConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.doubleCheck 0) = expectedLoadedPrefsHolderConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifeDispatchersProvider") =
        expectedLoadedPrefsDispatcherConsumers ∧
      stAppUi.heap.delegateBindingsRev = [(0, .tracedProvider 69)] ∧
      lpgLookupTp stAppUi.heap.tracedProvidersRev 69 =
        some ("CellWindowImpl", .metroFactory "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory") ∧
      stAppUi.jvmHeap.readField? (.heapRef 4) "providesLoadedComposeLifePreferencesHolderProvider" =
        some (.ext (.doubleCheckRef 0)) ∧
      stAppUi.jvmHeap.readField? (.heapRef 5) "graphPath" =
        some (.str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph") ∧
      stAppUi.heap.traceInstantsRev.reverse =
        ["UiWithLoadedPreferencesGraph.composeLifeAppUiWithLoadedPreferences"] ∧
      stAppUi.heap.openedTraceSectionsRev.reverse = [] ∧
      stAppUi.heap.closedTraceSectionsRev.reverse = [] := by
  intro jh0 st0
  have hPrefix :
      Jvm.runJvmResFast lpgHooks 1150
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        0 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog st0 =
      Jvm.runJvmResFast lpgHooks 523
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        627 (DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog.drop 627)
        (mkMid627State tracerId uiArgsId loadedPrefsArgsId false) :=
    (uiWithLoadedPrefsGraph_init_chunk1 913 tracerId uiArgsId loadedPrefsArgsId false).trans
      (uiWithLoadedPrefsGraph_init_chunk2 523 tracerId uiArgsId loadedPrefsArgsId false)
  obtain ⟨s0, s1, h0, h1, hp⟩ :=
    lpg_run_tail_then_getAppUi
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_handlers
      1150 523 200
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_prog
      st0 (mkMid627State tracerId uiArgsId loadedPrefsArgsId false) rfl 627 hPrefix
      (fun s => lpgReset s [(0, .heapRef 4)]) (fun _ => rfl)
      .unit
      (.returned (.ext (.composeLifeAppUiWithLoadedPrefs
        (.doubleCheck 0) (.tracedProvider 45) (.tracedProvider 67))))
      summarizeLoadedPrefsChain
      (expectedLoadedPrefsProductionFactories,
       expectedLoadedPrefsPreferencesConsumers,
       expectedLoadedPrefsHolderConsumers,
       expectedLoadedPrefsDispatcherConsumers,
       [(0, .tracedProvider 69)],
       some ("CellWindowImpl", .metroFactory "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory"),
       some (.ext (.doubleCheckRef 0)),
       some (.str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph"),
       ["UiWithLoadedPreferencesGraph.composeLifeAppUiWithLoadedPreferences"], [], [])
      (by jvm_rfl)
  dsimp only [summarizeLoadedPrefsChain] at hp
  rcases Prod.mk.inj hp with ⟨hFacs, hp⟩
  rcases Prod.mk.inj hp with ⟨hPrefs, hp⟩
  rcases Prod.mk.inj hp with ⟨hHolder, hp⟩
  rcases Prod.mk.inj hp with ⟨hDisp, hp⟩
  rcases Prod.mk.inj hp with ⟨hDel, hp⟩
  rcases Prod.mk.inj hp with ⟨hTp69, hp⟩
  rcases Prod.mk.inj hp with ⟨hHolderField, hp⟩
  rcases Prod.mk.inj hp with ⟨hPath, hp⟩
  rcases Prod.mk.inj hp with ⟨hInst, hp⟩
  rcases Prod.mk.inj hp with ⟨hOpen, hClose⟩
  have hLen : s1.heap.wiredFactoriesRev.reverse.length = 49 := by
    have h := congrArg List.length hFacs
    simpa [expectedLoadedPrefsProductionFactories] using h
  have hProd : s1.heap.wiredFactoriesRev.reverse.all (fun p => lpgIsProductionFactoryClass p.1) = true := by
    have h := congrArg (fun xs => xs.all lpgIsProductionFactoryClass) hFacs
    simpa [List.all_map, Function.comp] using h.trans expectedLoadedPrefsProductionFactories_all_production
  exact ⟨s0, s1, h0, h1, hFacs, hLen, hProd, hPrefs, hHolder, hDisp, hDel, hTp69,
    hHolderField, hPath, hInst, hOpen, hClose⟩

private theorem uiWithLoadedPrefsGraph_endToEnd_traceOn
    (tracerId uiArgsId loadedPrefsArgsId : Nat) :
    let jh0 := mkLoadedPrefsInitHeap tracerId uiArgsId 0
    let st0 := lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jh0 { traceEnabled := true }
    ∃ stInit stAppUi,
      Jvm.runJvmRes lpgHooks 1150
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        st0 = some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers lpgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_prog
        (lpgReset stInit [(0, .heapRef 4)]) =
        some (.returned (.ext (.composeLifeAppUiWithLoadedPrefs
          (.doubleCheck 0) (.tracedProvider 45) (.tracedProvider 67))), stAppUi) ∧
      stAppUi.heap.wiredFactoriesRev.reverse.map Prod.fst = expectedLoadedPrefsProductionFactories ∧
      stAppUi.heap.wiredFactoriesRev.reverse.length = 49 ∧
      stAppUi.heap.wiredFactoriesRev.reverse.all (fun p => lpgIsProductionFactoryClass p.1) = true ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifePreferencesProvider") =
        expectedLoadedPrefsPreferencesConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.doubleCheck 0) = expectedLoadedPrefsHolderConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifeDispatchersProvider") =
        expectedLoadedPrefsDispatcherConsumers ∧
      stAppUi.heap.delegateBindingsRev = [(0, .tracedProvider 69)] ∧
      lpgLookupTp stAppUi.heap.tracedProvidersRev 69 =
        some ("CellWindowImpl", .metroFactory "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory") ∧
      stAppUi.jvmHeap.readField? (.heapRef 4) "providesLoadedComposeLifePreferencesHolderProvider" =
        some (.ext (.doubleCheckRef 0)) ∧
      stAppUi.jvmHeap.readField? (.heapRef 5) "graphPath" =
        some (.str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph") ∧
      stAppUi.heap.traceInstantsRev.reverse =
        ["UiWithLoadedPreferencesGraph.composeLifeAppUiWithLoadedPreferences"] ∧
      stAppUi.heap.openedTraceSectionsRev.reverse = ["ComposeLifeAppUiWithLoadedPreferences"] ∧
      stAppUi.heap.closedTraceSectionsRev.reverse = ["ComposeLifeAppUiWithLoadedPreferences"] := by
  intro jh0 st0
  have hPrefix :
      Jvm.runJvmResFast lpgHooks 1150
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        0 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog st0 =
      Jvm.runJvmResFast lpgHooks 523
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        627 (DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog.drop 627)
        (mkMid627State tracerId uiArgsId loadedPrefsArgsId true) :=
    (uiWithLoadedPrefsGraph_init_chunk1 913 tracerId uiArgsId loadedPrefsArgsId true).trans
      (uiWithLoadedPrefsGraph_init_chunk2 523 tracerId uiArgsId loadedPrefsArgsId true)
  obtain ⟨s0, s1, h0, h1, hp⟩ :=
    lpg_run_tail_then_getAppUi
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_handlers
      1150 523 200
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_prog
      st0 (mkMid627State tracerId uiArgsId loadedPrefsArgsId true) rfl 627 hPrefix
      (fun s => lpgReset s [(0, .heapRef 4)]) (fun _ => rfl)
      .unit
      (.returned (.ext (.composeLifeAppUiWithLoadedPrefs
        (.doubleCheck 0) (.tracedProvider 45) (.tracedProvider 67))))
      summarizeLoadedPrefsChain
      (expectedLoadedPrefsProductionFactories,
       expectedLoadedPrefsPreferencesConsumers,
       expectedLoadedPrefsHolderConsumers,
       expectedLoadedPrefsDispatcherConsumers,
       [(0, .tracedProvider 69)],
       some ("CellWindowImpl", .metroFactory "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory"),
       some (.ext (.doubleCheckRef 0)),
       some (.str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph"),
       ["UiWithLoadedPreferencesGraph.composeLifeAppUiWithLoadedPreferences"],
       ["ComposeLifeAppUiWithLoadedPreferences"],
       ["ComposeLifeAppUiWithLoadedPreferences"])
      (by jvm_rfl)
  dsimp only [summarizeLoadedPrefsChain] at hp
  rcases Prod.mk.inj hp with ⟨hFacs, hp⟩
  rcases Prod.mk.inj hp with ⟨hPrefs, hp⟩
  rcases Prod.mk.inj hp with ⟨hHolder, hp⟩
  rcases Prod.mk.inj hp with ⟨hDisp, hp⟩
  rcases Prod.mk.inj hp with ⟨hDel, hp⟩
  rcases Prod.mk.inj hp with ⟨hTp69, hp⟩
  rcases Prod.mk.inj hp with ⟨hHolderField, hp⟩
  rcases Prod.mk.inj hp with ⟨hPath, hp⟩
  rcases Prod.mk.inj hp with ⟨hInst, hp⟩
  rcases Prod.mk.inj hp with ⟨hOpen, hClose⟩
  have hLen : s1.heap.wiredFactoriesRev.reverse.length = 49 := by
    have h := congrArg List.length hFacs
    simpa [expectedLoadedPrefsProductionFactories] using h
  have hProd : s1.heap.wiredFactoriesRev.reverse.all (fun p => lpgIsProductionFactoryClass p.1) = true := by
    have h := congrArg (fun xs => xs.all lpgIsProductionFactoryClass) hFacs
    simpa [List.all_map, Function.comp] using h.trans expectedLoadedPrefsProductionFactories_all_production
  exact ⟨s0, s1, h0, h1, hFacs, hLen, hProd, hPrefs, hHolder, hDisp, hDel, hTp69,
    hHolderField, hPath, hInst, hOpen, hClose⟩

/-- **Master Theorem for `UiWithLoadedPreferencesGraphImpl` (Production Wiring,
    `ComposeLifePreferencesProvider` Wiring, `DelegateFactory` Cycle Resolution & Traced Accessor)**:
    Chaining the real lifted Metro JVM bytecode for `UiWithLoadedPreferencesGraphImpl.<init>` and
    `getComposeLifeAppUiWithLoadedPreferences()` for arbitrary `(tracerId, uiArgsId, loadedPrefsArgsId)`
    and both `traceEnabled ∈ {false, true}`:
    1. Wires the exact 49 production Metro factories (`expectedLoadedPrefsProductionFactories`) with
       **zero `Test*` / `Fake*` bindings**.
    2. **`ComposeLifePreferencesProvider` wiring**: the exact 15 `ComposeLifePreferences` consumers
       receive the parent `AppScope` `defaultComposeLifePreferencesProvider` `DoubleCheck` reference,
       and the exact 18 `LoadedComposeLifePreferencesHolder` consumers receive the `DoubleCheck`
       singleton (`dcId 0`).
    3. **Dispatcher confinement**: the exact 6 dispatcher-consuming UI factories receive the parent
       `AppScope` `defaultComposeLifeDispatchersProvider` reference.
    4. **Cycle resolution**: `DelegateFactory` (`dfId 0`) for `cellWindowImplProvider` is resolved
       via `DelegateFactory.setDelegate` to `TracedProvider 69` wrapping `CellWindowImpl$MetroFactory`.
    5. **Accessor & balanced tracing**: `getComposeLifeAppUiWithLoadedPreferences()` wires
       `(DoubleCheck 0, TracedProvider 45, TracedProvider 67)` into
       `ComposeLifeAppUiWithLoadedPreferences$MetroFactory.newInstance` and balances
       `openedTraceSections = closedTraceSections` for both `traceEnabled = false` and `true`. -/
theorem uiWithLoadedPrefsGraph_production_wiring_and_accessor
    (tracerId uiArgsId loadedPrefsArgsId : Nat) (traceEnabled : Bool) :
    let jh0 := mkLoadedPrefsInitHeap tracerId uiArgsId 0
    let st0 := lpgInit [(0, .heapRef 4), (1, .heapRef 3),
      (2, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jh0 { traceEnabled := traceEnabled }
    let expectedSections : List String :=
      if traceEnabled then ["ComposeLifeAppUiWithLoadedPreferences"] else []
    ∃ stInit stAppUi,
      Jvm.runJvmRes lpgHooks 1150
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_init_prog
        st0 = some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers lpgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_UiWithLoadedPreferencesGraphImpl_getComposeLifeAppUiWithLoadedPreferences_prog
        (lpgReset stInit [(0, .heapRef 4)]) =
        some (.returned (.ext (.composeLifeAppUiWithLoadedPrefs
          (.doubleCheck 0) (.tracedProvider 45) (.tracedProvider 67))), stAppUi) ∧
      stAppUi.heap.wiredFactoriesRev.reverse.map Prod.fst = expectedLoadedPrefsProductionFactories ∧
      stAppUi.heap.wiredFactoriesRev.reverse.length = 49 ∧
      stAppUi.heap.wiredFactoriesRev.reverse.all (fun p => lpgIsProductionFactoryClass p.1) = true ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifePreferencesProvider") =
        expectedLoadedPrefsPreferencesConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.doubleCheck 0) = expectedLoadedPrefsHolderConsumers ∧
      consumersOfRef stAppUi.heap.wiredFactoriesRev.reverse stAppUi.heap.tracedProvidersRev
        (.parentProvider "defaultComposeLifeDispatchersProvider") =
        expectedLoadedPrefsDispatcherConsumers ∧
      stAppUi.heap.delegateBindingsRev = [(0, .tracedProvider 69)] ∧
      lpgLookupTp stAppUi.heap.tracedProvidersRev 69 =
        some ("CellWindowImpl", .metroFactory "com/alexvanyo/composelife/ui/cells/CellWindowImpl$MetroFactory") ∧
      stAppUi.jvmHeap.readField? (.heapRef 4) "providesLoadedComposeLifePreferencesHolderProvider" =
        some (.ext (.doubleCheckRef 0)) ∧
      stAppUi.jvmHeap.readField? (.heapRef 5) "graphPath" =
        some (.str "DesktopApplicationGraph.DesktopUiGraph.UiWithLoadedPreferencesGraph") ∧
      stAppUi.heap.traceInstantsRev.reverse =
        ["UiWithLoadedPreferencesGraph.composeLifeAppUiWithLoadedPreferences"] ∧
      stAppUi.heap.openedTraceSectionsRev.reverse = expectedSections ∧
      stAppUi.heap.closedTraceSectionsRev.reverse = expectedSections := by
  cases traceEnabled
  · exact uiWithLoadedPrefsGraph_endToEnd_traceOff tracerId uiArgsId loadedPrefsArgsId
  · exact uiWithLoadedPrefsGraph_endToEnd_traceOn tracerId uiArgsId loadedPrefsArgsId

end DesktopApp.KotlinJvmVerification

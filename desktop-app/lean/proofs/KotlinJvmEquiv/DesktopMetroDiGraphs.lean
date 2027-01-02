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

/-! ### Domain Model, Heap State, and Fast JVM Hooks for Metro-Generated `:desktop-app` DI Graphs

Directly executes and verifies all 28 Metro-generated JVM bytecode methods across:
1. `DesktopApplicationGraph$Impl` (13 methods + `close` exception handlers)
2. `DesktopApplicationGraph$Impl$DesktopUiGraphImpl` (7 methods + `getComposeLifeAppUi`/`close` handlers)
3. `DesktopApplicationGraph$Factory$Impl` (3 methods)
4. `DesktopApplicationGraph$DefaultImpls` (4 methods)
5. `DesktopUiGraph$DefaultImpls` (1 method)

Proves four universal DI-level theorems directly over Metro's lifted JVM bytecode:
- **Theorem 1** (`desktopApplicationGraph_close_exact_once_idempotent` &
  `desktopUiGraph_close_scope_isolated_and_idempotent`): Exact-once, idempotent graph closing with
  strict `UiScope`/`AppScope` lifecycle isolation.
- **Theorem 2** (`desktopApplicationGraph_doubleCheck_singleton_identity`): End-to-end `DoubleCheck`
  singleton identity across `DesktopApplicationGraph$Impl.<init>`, `getAppUpdatables()`,
  `create(UiGraphArguments)`, `DesktopUiGraphImpl.<init>`, `getComposeLifePreferences()`, and
  `getComposeLifeAppUi()`.
- **Theorem 3** (`desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs`): Non-null
  `Factory.create`, zero `UiScope` leaks into `AppScope`, exact empty `uiUpdatables`, and non-null
  `ComposeLifeAppUi` / `UiWithLoadedPreferencesGraph` construction.
- **Theorem 4** (`desktopApplicationGraph_production_wiring_and_dispatcher_confinement`):
  Production-only binding wiring (zero `Test*`/`Fake*` factories) and single-instance
  `DefaultComposeLifeDispatchers` confinement across all 11 dispatcher-consuming providers.
-/

private def dmgClsAppGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl"

private def dmgClsFactoryImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"

private def dmgClsUiGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"

private def dmgClsLoadedPrefsGraphImpl : String :=
  "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"

private def dmgClsTraceContext : String :=
  "dev/zacsweers/metro/trace/internal/MetroTraceContext"

private def dmgClsLifecycle : String :=
  "dev/zacsweers/metro/internal/GraphLifecycleState"

/-- Reference summary used inside factory dependency records, `DoubleCheck` delegates, and
    `TracedProvider` delegate slots. Exhaustively covers every `DmgVal` constructor without any
    lossy catch-all. -/
inductive DmgRef where
  | heap (addr : Nat)
  | doubleCheck (dcId : Nat)
  | tracedProvider (tpId : Nat)
  | setFactory (dcIds : List Nat)
  | setFactoryBuilder
  | providerOf (inner : DmgRef)
  | factory (fid : Nat)
  | algoCompanion (cls : String)
  | lazyWrapper (dcId : Nat)
  | singleton (dcId : Nat) (bindingType : String)
  | updatablesSet (items : List (Nat × String))
  | composeLifeAppUi (prefsTpId : Nat) (uiGraphTpId : Nat)
  | emptyCloseable
  | eventMetadataCloseable (sectionName : String)
  | eventMetadata (sectionName : String)
  | sectionCloseable (sectionName : String)
  | tracer (id : Nat)
  | appArgs (id : Nat)
  | uiArgs (id : Nat)
  | loadedPrefsArgs (id : Nat)
  | strVal (s : String)
  | className (cls : String)
  | pairRef (fst snd : DmgRef)
  | strArrVal (xs : List String)
  | primVal
  | nullRef
  deriving DecidableEq

/-- Domain extension values for Metro DI graph JVM bytecode execution. -/
inductive DmgExt where
  | tracer (id : Nat)
  | appGraphArgs (id : Nat)
  | uiGraphArgs (id : Nat)
  | uiWithLoadedPrefsArgs (id : Nat)
  | tracedProviderRef (tpId : Nat)
  | doubleCheckRef (dcId : Nat)
  | providerOf (target : DmgRef)
  | metroFactory (fid : Nat) (cls : String) (deps : List DmgRef)
  | algoCompanion (cls : String)
  | setFactoryBuilder
  | setFactory (dcIds : List Nat)
  | lazyWrapper (dcId : Nat)
  | singletonInstance (dcId : Nat) (bindingType : String)
  | updatablesSet (items : List (Nat × String))
  | composeLifeAppUi (prefsTpId : Nat) (uiGraphTpId : Nat)
  | emptyCloseable
  | eventMetadataCloseable (sectionName : String)
  | eventMetadata (sectionName : String)
  | sectionCloseable (sectionName : String)

abbrev DmgVal := Jvm.JvmVal DmgExt

private def valToDmgRef : DmgVal → DmgRef
  | .heapRef addr => .heap addr
  | .ext (.doubleCheckRef dcId) => .doubleCheck dcId
  | .ext (.tracedProviderRef tpId) => .tracedProvider tpId
  | .ext (.setFactory dcIds) => .setFactory dcIds
  | .ext .setFactoryBuilder => .setFactoryBuilder
  | .ext (.providerOf target) => .providerOf target
  | .ext (.metroFactory fid _ _) => .factory fid
  | .ext (.algoCompanion cls) => .algoCompanion cls
  | .ext (.lazyWrapper dcId) => .lazyWrapper dcId
  | .ext (.singletonInstance dcId ty) => .singleton dcId ty
  | .ext (.updatablesSet items) => .updatablesSet items
  | .ext (.composeLifeAppUi p u) => .composeLifeAppUi p u
  | .ext .emptyCloseable => .emptyCloseable
  | .ext (.eventMetadataCloseable s) => .eventMetadataCloseable s
  | .ext (.eventMetadata s) => .eventMetadata s
  | .ext (.sectionCloseable s) => .sectionCloseable s
  | .ext (.tracer id) => .tracer id
  | .ext (.appGraphArgs id) => .appArgs id
  | .ext (.uiGraphArgs id) => .uiArgs id
  | .ext (.uiWithLoadedPrefsArgs id) => .loadedPrefsArgs id
  | .str s => .strVal s
  | .classRef cls => .className cls
  | .allocRef cls => .className cls
  | .pair a b => .pairRef (valToDmgRef a) (valToDmgRef b)
  | .strArr xs => .strArrVal xs.toList
  | .i32 _ | .i64 _ | .f32 _ | .f64 _ | .bool _ | .boxedBool _
  | .boxedByte _ | .boxedUByte _ | .boxedInt _ | .boxedUInt _
  | .boxedLong _ | .boxedULong _ | .unit | .uninit => .primVal
  | .null => .nullRef

/-- O(1)-prepend heap state for Metro DI graphs (`tracedProviders`, `doubleChecks`, and event
    logs are stored most-recent-first via `::` to avoid quadratic list copying in kernel WHNF). -/
structure DmgHeap where
  traceEnabled : Bool := false
  nextTpId : Nat := 0
  tracedProviders : List (Nat × String × DmgRef) := []
  nextDcId : Nat := 0
  doubleChecks : List (Nat × String × Option (Nat × String)) := []
  doubleCheckDelegates : List (Nat × DmgRef) := []
  nextFactoryId : Nat := 0
  factories : List (Nat × String × List DmgRef) := []
  builderProvidersRev : List Nat := []
  builderCapacity : Option (UInt32 × UInt32) := none
  wiredFactoriesRev : List (String × List DmgRef) := []
  singletonInstantiationsRev : List (Nat × String) := []
  closedDriversRev : List Nat := []
  shutdownImageLoadersRev : List Nat := []
  closedHttpClientsRev : List Nat := []
  addedLifecycleChildrenRev : List (Nat × Nat × Nat) := []
  closedChildrenOfRev : List Nat := []
  removedLifecycleChildrenRev : List (Nat × Nat) := []
  checkedCloseFailureOfRev : List Nat := []
  traceInstantsRev : List String := []
  openedTraceSectionsRev : List String := []
  dispatchedTraceSectionsRev : List String := []
  closedTraceSectionsRev : List String := []
  lastAppGraphInit3 : Option (Nat × DmgRef × DmgRef) := none
  lastAppGraphInit2 : Option (Nat × DmgRef × DmgRef) := none
  lastUiGraphInit : Option (Nat × Nat × DmgRef) := none
  deriving Inhabited

abbrev DmgState := Jvm.JvmState DmgExt DmgHeap

def dmgInit (locals : List (Nat × DmgVal))
    (jh : Jvm.JvmHeap DmgExt := {})
    (hp : DmgHeap := {}) : DmgState :=
  Jvm.initJvmState locals .null hp jh

/-- Resets execution frame (`pc := 0`, empty stack, new locals) while preserving the exact live
    `jvmHeap` and `heap` produced by a prior JVM execution step. -/
def dmgReset (st : DmgState) (locals : List (Nat × DmgVal)) : DmgState :=
  Jvm.initJvmState locals .null st.heap st.jvmHeap

private def dmgPopNRev {α : Type} : Nat → List α → List α → Option (List α × List α)
  | 0, acc, stk => some (acc, stk)
  | n + 1, acc, x :: rest => dmgPopNRev n (x :: acc) rest
  | _ + 1, _, [] => none

/-- Exact fail-closed arity table for every production Metro factory `create` call wired by
    `DesktopApplicationGraph$Impl.<init>`. Any unexpected class returns `none`. -/
private def dmgProductionFactoryArity : String → Option Nat
  | "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory" => some 0
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory" => some 0
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory" => some 0
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory" => some 0
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory" => some 0
  | "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory" => some 0
  | "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory" => some 0
  | "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory" => some 0
  | "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory" => some 0
  | "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory" => some 0
  | "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory" => some 0
  | "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory" => some 0
  | "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory" => some 0
  | "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory" => some 0
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory" => some 1
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory" => some 1
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory" => some 1
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory" => some 1
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory" => some 1
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory" => some 1
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory" => some 1
  | "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory" => some 1
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory" => some 2
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory" => some 2
  | "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory" => some 2
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory" => some 2
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory" => some 2
  | "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory" => some 2
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory" => some 3
  | "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory" => some 3
  | "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory" => some 3
  | "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory" => some 7
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory" => some 8
  | _ => none

private def dmgIsSubtypeOf (sub sup : String) : Bool :=
  match sup with
  | "java/lang/Object" => true
  | "com/alexvanyo/composelife/DesktopApplicationGraph" =>
    sub == dmgClsAppGraphImpl
  | "com/alexvanyo/composelife/DesktopUiGraph" =>
    sub == dmgClsUiGraphImpl
  | "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph" =>
    sub == dmgClsLoadedPrefsGraphImpl
  | "java/lang/AutoCloseable" =>
    sub == dmgClsAppGraphImpl || sub == dmgClsUiGraphImpl
  | _ => sub == sup

private def dmgExtCheckCast (cls : String) (ext : DmgExt) : Option DmgVal :=
  match cls, ext with
  | "java/lang/Object", _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .tracedProviderRef _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .doubleCheckRef _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .metroFactory _ _ _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .providerOf _ => some (.ext ext)
  | "dev/zacsweers/metro/Provider", .setFactory _ => some (.ext ext)
  | "java/util/Set", .updatablesSet _ => some (.ext ext)
  | "com/alexvanyo/composelife/preferences/ComposeLifePreferences",
      .singletonInstance _ "DefaultComposeLifePreferences" => some (.ext ext)
  | "java/lang/AutoCloseable", .emptyCloseable => some (.ext ext)
  | "java/lang/AutoCloseable", .sectionCloseable _ => some (.ext ext)
  | _, _ => none

private def dmgResolveStatic (_st : DmgState) (cls field _desc : String) : Option DmgVal :=
  match field, cls with
  | "INSTANCE", "kotlin/Unit" => some .unit
  | "INSTANCE", "androidx/tracing/EmptyCloseable" => some (.ext .emptyCloseable)
  | "Companion", "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory" =>
    some (.ext (.algoCompanion "FlatLeanHashLifeAlgorithm"))
  | "Companion", "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory" =>
    some (.ext (.algoCompanion "HashLifeAlgorithm"))
  | "Companion", "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory" =>
    some (.ext (.algoCompanion "LeanHashLifeAlgorithm"))
  | _, _ => none

private def dmgStepNewClass (st : DmgState) (cls : String) :
    Option DmgState ⊕ Option DmgVal :=
  if cls == "dev/zacsweers/metro/trace/internal/TracedProvider" then
    let tpId := st.heap.nextTpId
    .inl (some { st with
      pc := st.pc + 1
      stack := .ext (.tracedProviderRef tpId) :: st.stack
      heap := { st.heap with nextTpId := tpId + 1 } })
  else
    let (addr, jh') := st.jvmHeap.allocFast (.instance cls [])
    .inl (some { st with
      pc := st.pc + 1
      stack := .heapRef addr :: st.stack
      jvmHeap := jh' })

private def dmgStepGetField (st : DmgState) (cls field _desc : String) :
    Option DmgState ⊕ Option DmgVal :=
  match field, cls, st.stack with
  | "metadata", "androidx/tracing/EventMetadataCloseable",
      .ext (.eventMetadataCloseable name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.eventMetadata name) :: rest })
  | "closeable", "androidx/tracing/EventMetadataCloseable",
      .ext (.eventMetadataCloseable name) :: rest =>
    .inl (some { st with pc := st.pc + 1, stack := .ext (.sectionCloseable name) :: rest })
  | _, _, _ => .inr none

private def dmgLookupTp (tps : List (Nat × String × DmgRef)) (tpId : Nat) :
    Option (String × DmgRef) :=
  match tps with
  | [] => none
  | (id, ty, del) :: rest => if id == tpId then some (ty, del) else dmgLookupTp rest tpId

private def dmgSetDcCached (dcId : Nat) (inst : Nat × String) :
    List (Nat × String × Option (Nat × String)) → List (Nat × String × Option (Nat × String))
  | [] => []
  | (id, ty, c) :: rest =>
    if id == dcId then (id, ty, some inst) :: rest
    else (id, ty, c) :: dmgSetDcCached dcId inst rest

/-- Faithful `DoubleCheck.invoke()` memoization:
    - If cell `dcId` already holds `some cached`, returns `cached` with zero re-instantiation.
    - If cell `dcId` holds `none`, instantiates once, caches `(dcId, tyName)` in cell `dcId`,
      and records `(dcId, tyName)` in `hp.singletonInstantiationsRev`. -/
private def dmgInvokeDoubleCheck (hp : DmgHeap) (dcId : Nat) :
    Option ((Nat × String) × DmgHeap) :=
  match hp.doubleChecks.find? (fun p => p.1 == dcId) with
  | some (_, _, some cached) => some (cached, hp)
  | some (_, tyName, none) =>
    let inst := (dcId, tyName)
    let hp' := { hp with
      doubleChecks := dmgSetDcCached dcId inst hp.doubleChecks
      singletonInstantiationsRev := inst :: hp.singletonInstantiationsRev }
    some (inst, hp')
  | none => none

private def dmgInvokeDoubleCheckList (hp : DmgHeap) :
    List Nat → Option (List (Nat × String) × DmgHeap)
  | [] => some ([], hp)
  | dcId :: rest =>
    match dmgInvokeDoubleCheck hp dcId with
    | some (item, hp1) =>
      match dmgInvokeDoubleCheckList hp1 rest with
      | some (items, hp2) => some (item :: items, hp2)
      | none => none
    | none => none

private def dmgStepInvokeStatic (st : DmgState) (cls method _desc : String) :
    Option DmgState ⊕ Option DmgVal :=
  if method == "create" then
    match dmgProductionFactoryArity cls with
    | some arity =>
      match dmgPopNRev arity [] st.stack with
      | some (args, rest) =>
        let deps := args.map valToDmgRef
        let fid := st.heap.nextFactoryId
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.metroFactory fid cls deps) :: rest
          heap := { st.heap with
            nextFactoryId := fid + 1
            factories := (fid, cls, deps) :: st.heap.factories
            wiredFactoriesRev := (cls, deps) :: st.heap.wiredFactoriesRev } })
      | none => .inr none
    | none => .inr none
  else
  match cls with
  | "dev/zacsweers/metro/internal/DoubleCheck" =>
    match method, st.stack with
    | "provider", .ext (.tracedProviderRef tpId) :: rest =>
      match dmgLookupTp st.heap.tracedProviders tpId with
      | some (tyName, _) =>
        let dcId := st.heap.nextDcId
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.doubleCheckRef dcId) :: rest
          heap := { st.heap with
            nextDcId := dcId + 1
            doubleChecks := (dcId, tyName, none) :: st.heap.doubleChecks
            doubleCheckDelegates := (dcId, .tracedProvider tpId) :: st.heap.doubleCheckDelegates } })
      | none => .inr none
    | "lazy", .ext (.doubleCheckRef dcId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.lazyWrapper dcId) :: rest })
    | _, _ => .inr none
  | "dev/zacsweers/metro/ProviderKt" =>
    match method, st.stack with
    | "providerOf", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.providerOf (valToDmgRef v)) :: rest })
    | _, _ => .inr none
  | "kotlin/jvm/internal/Intrinsics" =>
    match method, st.stack with
    | "checkNotNullParameter", .str _ :: .null :: _ => .inr none
    | "checkNotNullParameter", .str _ :: _ :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _ => .inr none
  | "dev/zacsweers/metro/internal/SetFactory" =>
    match method, st.stack with
    | "builder", .i32 coll :: .i32 ind :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext .setFactoryBuilder :: rest
        heap := { st.heap with builderProvidersRev := [], builderCapacity := some (ind, coll) } })
    | "empty", stk =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.setFactory []) :: stk })
    | "singleton", .ext (.doubleCheckRef dcId) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext (.setFactory [dcId]) :: rest })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/ui/app/ComposeLifeAppUi$MetroFactory" =>
    match method, st.stack with
    | "newInstance",
        .ext (.tracedProviderRef uiGraphTpId) :: .ext (.tracedProviderRef prefsTpId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.composeLifeAppUi prefsTpId uiGraphTpId) :: rest })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph" =>
    match method, st.stack with
    | "access$closeDriver$jd", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedDriversRev := dcId :: st.heap.closedDriversRev } })
    | "access$shutdownImageLoader$jd", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          shutdownImageLoadersRev := dcId :: st.heap.shutdownImageLoadersRev } })
    | "access$closeHttpClient$jd", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedHttpClientsRev := dcId :: st.heap.closedHttpClientsRev } })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion"
  | "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion"
  | "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion" =>
    match method, st.stack with
    | "create$default",
        .null :: .i32 12 :: .null :: .null :: tracerProv :: dispProv :: .ext (.algoCompanion _) :: rest =>
      let deps := [valToDmgRef dispProv, valToDmgRef tracerProv]
      let fid := st.heap.nextFactoryId
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.metroFactory fid cls deps) :: rest
        heap := { st.heap with
          nextFactoryId := fid + 1
          factories := (fid, cls, deps) :: st.heap.factories
          wiredFactoriesRev := (cls, deps) :: st.heap.wiredFactoriesRev } })
    | _, _ => .inr none
  | _ => .inr none

private def dmgStepInvokeVirtual (st : DmgState) (cls method _desc : String) :
    Option DmgState ⊕ Option DmgVal :=
  match cls with
  | "dev/zacsweers/metro/internal/GraphLifecycleState" =>
    match method, st.stack with
    | "markClosed", .heapRef lcAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef lcAddr) "closed" with
      | some (.i32 0) =>
        let jh' := st.jvmHeap.writeField lcAddr "closed" (.i32 1)
        .inl (some { st with pc := st.pc + 1, stack := .i32 1 :: rest, jvmHeap := jh' })
      | some (.i32 1) =>
        .inl (some { st with pc := st.pc + 1, stack := .i32 0 :: rest })
      | _ => .inr none
    | "checkOpen", .heapRef lcAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef lcAddr) "closed" with
      | some (.i32 0) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "addCloseableChild", .heapRef childLc :: .heapRef childGraph :: .heapRef parentLc :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          addedLifecycleChildrenRev :=
            (parentLc, childGraph, childLc) :: st.heap.addedLifecycleChildrenRev } })
    | "closeChildren", .heapRef lcAddr :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedChildrenOfRev := lcAddr :: st.heap.closedChildrenOfRev } })
    | "removeChild", .heapRef childLc :: .heapRef parentLc :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          removedLifecycleChildrenRev :=
            (parentLc, childLc) :: st.heap.removedLifecycleChildrenRev } })
    | "throwCloseFailure", .heapRef lcAddr :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          checkedCloseFailureOfRev := lcAddr :: st.heap.checkedCloseFailureOfRev } })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Impl" =>
    match method, st.stack with
    | "closeDriver", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedDriversRev := dcId :: st.heap.closedDriversRev } })
    | "shutdownImageLoader", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          shutdownImageLoadersRev := dcId :: st.heap.shutdownImageLoadersRev } })
    | "closeHttpClient", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedHttpClientsRev := dcId :: st.heap.closedHttpClientsRev } })
    | _, _ => .inr none
  | "dev/zacsweers/metro/internal/SetFactory$Builder" =>
    match method, st.stack with
    | "addProvider", .ext (.doubleCheckRef dcId) :: .ext .setFactoryBuilder :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext .setFactoryBuilder :: rest
        heap := { st.heap with builderProvidersRev := dcId :: st.heap.builderProvidersRev } })
    | "build", .ext .setFactoryBuilder :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.setFactory st.heap.builderProvidersRev.reverse) :: rest })
    | _, _ => .inr none
  | "dev/zacsweers/metro/trace/internal/MetroTraceContext" =>
    match method, st.stack with
    | "instant", _ :: _ :: _ :: _ :: _ :: .str evName :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with traceInstantsRev := evName :: st.heap.traceInstantsRev } })
    | "child", .str childName :: .heapRef parentCtx :: rest =>
      match st.jvmHeap.readField? (.heapRef parentCtx) "tracer",
            st.jvmHeap.readField? (.heapRef parentCtx) "category",
            st.jvmHeap.readField? (.heapRef parentCtx) "graphPath" with
      | some tr, some cat, some (.str pPath) =>
        let (childAddr, jh') := st.jvmHeap.allocFast (.instance dmgClsTraceContext [
          ("tracer", tr),
          ("category", cat),
          ("graphName", .str childName),
          ("graphPath", .str (pPath ++ "." ++ childName))
        ])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef childAddr :: rest, jvmHeap := jh' })
      | _, _, _ => .inr none
    | "getTracer", .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "tracer" with
      | some tr => .inl (some { st with pc := st.pc + 1, stack := tr :: rest })
      | none => .inr none
    | "getCategory", .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "category" with
      | some cat => .inl (some { st with pc := st.pc + 1, stack := cat :: rest })
      | none => .inr none
    | "getGraphName", .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "graphName" with
      | some gn => .inl (some { st with pc := st.pc + 1, stack := gn :: rest })
      | none => .inr none
    | "getGraphPath", .heapRef ctxAddr :: rest =>
      match st.jvmHeap.readField? (.heapRef ctxAddr) "graphPath" with
      | some gp => .inl (some { st with pc := st.pc + 1, stack := gp :: rest })
      | none => .inr none
    | _, _ => .inr none
  | "androidx/tracing/Tracer" =>
    match method, st.stack with
    | "isCategoryEnabled", .str _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .i32 (if st.heap.traceEnabled then 1 else 0) :: rest })
    | "beginSectionWithMetadata",
        .i32 _ :: _ :: .str secName :: .str _ :: .ext (.tracer _) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext (.eventMetadataCloseable secName) :: rest
        heap := { st.heap with
          openedTraceSectionsRev := secName :: st.heap.openedTraceSectionsRev } })
    | _, _ => .inr none
  | "androidx/tracing/EventMetadata" =>
    match method, st.stack with
    | "addMetadataEntry", .str _ :: .str _ :: .ext (.eventMetadata _) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "dispatchToTraceSink", .ext (.eventMetadata secName) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          dispatchedTraceSectionsRev := secName :: st.heap.dispatchedTraceSectionsRev } })
    | _, _ => .inr none
  | _ => .inr none

private def dmgStepInvokeSpecial (st : DmgState) (cls method desc : String) :
    Option DmgState ⊕ Option DmgVal :=
  match cls with
  | "java/lang/Object" =>
    match method, st.stack with
    | "<init>", .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _ => .inr none
  | "dev/zacsweers/metro/trace/internal/MetroTraceContext" =>
    match method, st.stack with
    | "<init>", gp :: gn :: cat :: tr :: .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance dmgClsTraceContext [
        ("tracer", tr), ("category", cat), ("graphName", gn), ("graphPath", gp)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _ => .inr none
  | "dev/zacsweers/metro/trace/internal/TracedProvider" =>
    match method, st.stack with
    | "<init>", delegate :: _ :: .str tyName :: _ :: _ :: .ext (.tracedProviderRef tpId) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          tracedProviders := (tpId, tyName, valToDmgRef delegate) :: st.heap.tracedProviders } })
    | _, _ => .inr none
  | "dev/zacsweers/metro/internal/GraphLifecycleState" =>
    match method, st.stack with
    | "<init>", .heapRef addr :: rest =>
      let jh' := st.jvmHeap.setFast addr (.instance dmgClsLifecycle [("closed", .i32 0)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl" =>
    match method, st.stack with
    | "<init>", .heapRef _ :: rest => .inl (some { st with pc := st.pc + 1, stack := rest })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Impl" =>
    match method, st.stack with
    | "<init>", .null :: appArgs :: tracer :: .heapRef addr :: rest =>
      if desc == "(Landroidx/tracing/Tracer;Lcom/alexvanyo/composelife/scopes/ApplicationGraphArguments;Lkotlin/jvm/internal/DefaultConstructorMarker;)V" then
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with
            lastAppGraphInit3 := some (addr, valToDmgRef tracer, valToDmgRef appArgs) } })
      else .inr none
    | "<init>", appArgs :: tracer :: .heapRef addr :: rest =>
      if desc == "(Landroidx/tracing/Tracer;Lcom/alexvanyo/composelife/scopes/ApplicationGraphArguments;)V" then
        .inl (some { st with
          pc := st.pc + 1
          stack := rest
          heap := { st.heap with
            lastAppGraphInit2 := some (addr, valToDmgRef tracer, valToDmgRef appArgs) } })
      else .inr none
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl" =>
    match method, st.stack with
    | "<init>", uiArgs :: .heapRef appAddr :: .heapRef uiAddr :: rest =>
      let jh' := st.jvmHeap.setFast uiAddr (.instance dmgClsUiGraphImpl [
        ("desktopApplicationGraphImpl", .heapRef appAddr),
        ("uiGraphArgumentsInstance", uiArgs)])
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := jh'
        heap := { st.heap with
          lastUiGraphInit := some (uiAddr, appAddr, valToDmgRef uiArgs) } })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl" =>
    match method, st.stack with
    | "<init>", loadedArgs :: .heapRef uiAddr :: .heapRef loadedAddr :: rest =>
      let jh' := st.jvmHeap.setFast loadedAddr (.instance dmgClsLoadedPrefsGraphImpl [
        ("desktopUiGraphImpl", .heapRef uiAddr),
        ("uiWithLoadedPreferencesGraphArgumentsInstance", loadedArgs)])
      .inl (some { st with pc := st.pc + 1, stack := rest, jvmHeap := jh' })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/DesktopApplicationGraph" =>
    match method, st.stack with
    | "closeDriver", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedDriversRev := dcId :: st.heap.closedDriversRev } })
    | "shutdownImageLoader", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          shutdownImageLoadersRev := dcId :: st.heap.shutdownImageLoadersRev } })
    | "closeHttpClient", .ext (.lazyWrapper dcId) :: .heapRef _ :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with closedHttpClientsRev := dcId :: st.heap.closedHttpClientsRev } })
    | _, _ => .inr none
  | _ => .inr none

private def dmgStepInvokeInterface (st : DmgState) (cls method _desc : String) :
    Option DmgState ⊕ Option DmgVal :=
  match cls with
  | "java/lang/AutoCloseable" =>
    match method, st.stack with
    | "close", .ext .emptyCloseable :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := rest })
    | "close", .ext (.sectionCloseable secName) :: rest =>
      .inl (some { st with
        pc := st.pc + 1
        stack := rest
        heap := { st.heap with
          closedTraceSectionsRev := secName :: st.heap.closedTraceSectionsRev } })
    | _, _ => .inr none
  | "dev/zacsweers/metro/Provider" =>
    match method, st.stack with
    | "invoke", .ext (.doubleCheckRef dcId) :: rest =>
      match dmgInvokeDoubleCheck st.heap dcId with
      | some ((instDc, tyName), hp') =>
        .inl (some { st with
          pc := st.pc + 1
          stack := .ext (.singletonInstance instDc tyName) :: rest
          heap := hp' })
      | none => .inr none
    | "invoke", .ext (.tracedProviderRef tpId) :: rest =>
      match dmgLookupTp st.heap.tracedProviders tpId with
      | some (_, .setFactory dcIds) =>
        match dmgInvokeDoubleCheckList st.heap dcIds with
        | some (items, hp') =>
          .inl (some { st with
            pc := st.pc + 1
            stack := .ext (.updatablesSet items) :: rest
            heap := hp' })
        | none => .inr none
      | _ => .inr none
    | _, _ => .inr none
  | _ => .inr none

def dmgHooks : Jvm.JvmHooks DmgExt DmgHeap where
  resolveStatic := dmgResolveStatic
  stepNewClass := dmgStepNewClass
  stepGetField := dmgStepGetField
  checkCast := Jvm.defaultCheckCast dmgExtCheckCast
  isSubtypeOf := dmgIsSubtypeOf
  stepInvokeStatic := dmgStepInvokeStatic
  stepInvokeVirtual := dmgStepInvokeVirtual
  stepInvokeSpecial := dmgStepInvokeSpecial
  stepInvokeInterface := dmgStepInvokeInterface

local instance : Jvm.HasDefaultIsZero dmgHooks := ⟨rfl⟩

/-! ### Helper Predicates for Universal DI Theorems -/

/-- Reads the `DoubleCheck` ID stored in a field of `graphAddr`. -/
def fieldDoubleCheckId? (jh : Jvm.JvmHeap DmgExt) (graphAddr : Nat) (field : String) : Option Nat :=
  match jh.readField? (.heapRef graphAddr) field with
  | some (.ext (.doubleCheckRef dcId)) => some dcId
  | _ => none

/-- True iff a field of `graphAddr` holds a `DoubleCheck` provider wrapper. -/
def isDoubleCheckField (jh : Jvm.JvmHeap DmgExt) (graphAddr : Nat) (field : String) : Bool :=
  (fieldDoubleCheckId? jh graphAddr field).isSome

/-- Reads the heap address stored in a field of `graphAddr`. -/
def fieldHeapAddr? (jh : Jvm.JvmHeap DmgExt) (graphAddr : Nat) (field : String) : Option Nat :=
  match jh.readField? (.heapRef graphAddr) field with
  | some (.heapRef addr) => some addr
  | _ => none

/-- True iff `graphAddr` on `jh` is an instance of `expectedCls` whose `metroLifecycle` field
    points to `lcAddr` and `lcAddr.closed = .i32 expectedClosed`. -/
def hasLifecycleClosed (jh : Jvm.JvmHeap DmgExt) (graphAddr : Nat) (expectedCls : String)
    (lcAddr : Nat) (expectedClosed : UInt32) : Bool :=
  match jh.objects.toList[graphAddr]? with
  | some (.instance cls fields) =>
    cls == expectedCls &&
    (match (fields.find? (fun p => p.1 == "metroLifecycle")).map Prod.snd with
     | some (.heapRef a) =>
       a == lcAddr &&
       (match jh.readField? (.heapRef lcAddr) "closed" with
        | some (.i32 c) => c == expectedClosed
        | _ => false)
     | _ => false)
  | _ => false

private def dmgBytesPrefix (pat bs : List UInt8) : Bool :=
  match pat, bs with
  | [], _ => true
  | p :: ps, b :: bs' => p == b && dmgBytesPrefix ps bs'
  | _, [] => false

private def dmgPatDesktopUiGraph : List UInt8 := "DesktopUiGraph".toUTF8.data.toList
private def dmgPatUiScope : List UInt8 := "UiScope".toUTF8.data.toList
private def dmgPatUiWithLoadedPrefs : List UInt8 := "UiWithLoadedPreferencesGraph".toUTF8.data.toList
private def dmgPatComposeLifeAppUi : List UInt8 := "ComposeLifeAppUi".toUTF8.data.toList
private def dmgPatUiGraphArgs : List UInt8 := "UiGraphArguments".toUTF8.data.toList
private def dmgPatUiUpdatables : List UInt8 := "UiUpdatables".toUTF8.data.toList
private def dmgPatWindowState : List UInt8 := "WindowState".toUTF8.data.toList
private def dmgPatClipboard : List UInt8 := "Clipboard".toUTF8.data.toList

private def hasUiScopeBytes : List UInt8 → Bool
  | [] => false
  | b :: rest =>
    let matched :=
      if b == 68 then dmgBytesPrefix dmgPatDesktopUiGraph (b :: rest)
      else if b == 85 then
        dmgBytesPrefix dmgPatUiScope (b :: rest) ||
        dmgBytesPrefix dmgPatUiWithLoadedPrefs (b :: rest) ||
        dmgBytesPrefix dmgPatUiGraphArgs (b :: rest) ||
        dmgBytesPrefix dmgPatUiUpdatables (b :: rest)
      else if b == 67 then
        dmgBytesPrefix dmgPatComposeLifeAppUi (b :: rest) ||
        dmgBytesPrefix dmgPatClipboard (b :: rest)
      else if b == 87 then dmgBytesPrefix dmgPatWindowState (b :: rest)
      else false
    matched || hasUiScopeBytes rest

/-- Pure single-pass UTF-8 byte detector for any UI-scoped class, field, or binding name
    (`DesktopUiGraph`, `UiScope`, `UiWithLoadedPreferencesGraph`, `ComposeLifeAppUi`,
    `UiGraphArguments`, `UiUpdatables`, `WindowState`, `Clipboard`). -/
def isUiScopeName (s : String) : Bool :=
  hasUiScopeBytes s.toUTF8.data.toList

private def dmgLookupDc (dcs : List (Nat × String × Option (Nat × String))) (dcId : Nat) :
    Option (String × Option (Nat × String)) :=
  match dcs with
  | [] => none
  | (id, ty, cached) :: rest => if id == dcId then some (ty, cached) else dmgLookupDc rest dcId

private def dmgLookupDcDel (dels : List (Nat × DmgRef)) (dcId : Nat) : Option DmgRef :=
  match dels with
  | [] => none
  | (id, ref) :: rest => if id == dcId then some ref else dmgLookupDcDel rest dcId

private def dmgLookupFactory (facs : List (Nat × String × List DmgRef)) (fid : Nat) :
    Option (String × List DmgRef) :=
  match facs with
  | [] => none
  | (id, cls, deps) :: rest => if id == fid then some (cls, deps) else dmgLookupFactory rest fid

private structure DmgSeen where
  heaps : List Nat := []
  dcs : List Nat := []
  tps : List Nat := []
  facs : List Nat := []

/-- Core exhaustive, fail-closed, fuel-bounded, tail-recursive worklist DFS checking that every
    `DmgVal` (`.inl`) and `DmgRef` (`.inr`) reachable from the worklist has zero `UiScope` leaks.
    Handles EVERY constructor of `JvmVal`, `DmgExt`, `HeapObj`, and `DmgRef` with ZERO permissive
    wildcards, visiting each heap object, `DoubleCheck`, `TracedProvider`, and `MetroFactory` at
    most once (`O(V + E)` in constant kernel stack space).
    Returns `false` if any UI-scope leak is reachable, if fuel runs out with pending work, or if
    any referenced heap/provider/factory ID is missing. -/
private def dmgVisitWorklist (jh : Jvm.JvmHeap DmgExt) (hp : DmgHeap) :
    Nat → DmgSeen → List (Sum DmgVal DmgRef) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, seen, item :: work =>
    match item with
    | .inl v =>
      match v with
      | .i32 _ | .i64 _ | .f32 _ | .f64 _ | .bool _ | .boxedBool _
      | .boxedByte _ | .boxedUByte _ | .boxedInt _ | .boxedUInt _
      | .boxedLong _ | .boxedULong _ | .null | .unit | .uninit =>
        dmgVisitWorklist jh hp fuel seen work
      | .str s => if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
      | .classRef cls => if isUiScopeName cls then false else dmgVisitWorklist jh hp fuel seen work
      | .allocRef cls => if isUiScopeName cls then false else dmgVisitWorklist jh hp fuel seen work
      | .strArr xs =>
        if xs.toList.all (fun s => !isUiScopeName s) then dmgVisitWorklist jh hp fuel seen work
        else false
      | .pair a b => dmgVisitWorklist jh hp fuel seen (.inl a :: .inl b :: work)
      | .heapRef addr =>
        if seen.heaps.contains addr then dmgVisitWorklist jh hp fuel seen work
        else
          let seen' := { seen with heaps := addr :: seen.heaps }
          match jh.get? addr with
          | some (.instance cls fields) =>
            if isUiScopeName cls || fields.any (fun p => isUiScopeName p.1) then false
            else dmgVisitWorklist jh hp fuel seen' (fields.map (fun p => .inl p.2) ++ work)
          | some (.objArray elemCls elems) =>
            if isUiScopeName elemCls then false
            else dmgVisitWorklist jh hp fuel seen' (elems.toList.map .inl ++ work)
          | some (.stringBuilder buf) =>
            if isUiScopeName buf then false else dmgVisitWorklist jh hp fuel seen' work
          | some (.boolArray _) | some (.byteArray _) | some (.charArray _) | some (.shortArray _)
          | some (.intArray _) | some (.longArray _) | some (.floatArray _) | some (.doubleArray _) =>
            dmgVisitWorklist jh hp fuel seen' work
          | none => false
      | .ext e =>
        match e with
        | .tracer _ => dmgVisitWorklist jh hp fuel seen work
        | .appGraphArgs _ => dmgVisitWorklist jh hp fuel seen work
        | .uiGraphArgs _ => false
        | .uiWithLoadedPrefsArgs _ => false
        | .composeLifeAppUi _ _ => false
        | .tracedProviderRef tpId =>
          if seen.tps.contains tpId then dmgVisitWorklist jh hp fuel seen work
          else
            match dmgLookupTp hp.tracedProviders tpId with
            | some (tyName, delRef) =>
              if isUiScopeName tyName then false
              else dmgVisitWorklist jh hp fuel { seen with tps := tpId :: seen.tps } (.inr delRef :: work)
            | none => false
        | .doubleCheckRef dcId =>
          if seen.dcs.contains dcId then dmgVisitWorklist jh hp fuel seen work
          else
            match dmgLookupDc hp.doubleChecks dcId, dmgLookupDcDel hp.doubleCheckDelegates dcId with
            | some (tyName, cached?), some delRef =>
              if isUiScopeName tyName then false
              else if !(match cached? with | none => true | some (_, cTy) => !isUiScopeName cTy) then
                false
              else dmgVisitWorklist jh hp fuel { seen with dcs := dcId :: seen.dcs } (.inr delRef :: work)
            | _, _ => false
        | .providerOf target => dmgVisitWorklist jh hp fuel seen (.inr target :: work)
        | .metroFactory fid cls deps =>
          if isUiScopeName cls then false
          else if seen.facs.contains fid then
            dmgVisitWorklist jh hp fuel seen (deps.map .inr ++ work)
          else
            match dmgLookupFactory hp.factories fid with
            | some (fCls, fDeps) =>
              if isUiScopeName fCls then false
              else dmgVisitWorklist jh hp fuel { seen with facs := fid :: seen.facs }
                (deps.map .inr ++ fDeps.map .inr ++ work)
            | none => false
        | .algoCompanion cls =>
          if isUiScopeName cls then false else dmgVisitWorklist jh hp fuel seen work
        | .setFactoryBuilder =>
          dmgVisitWorklist jh hp fuel seen
            (hp.builderProvidersRev.map (fun dcId => .inr (.doubleCheck dcId)) ++ work)
        | .setFactory dcIds =>
          dmgVisitWorklist jh hp fuel seen
            (dcIds.map (fun dcId => .inr (.doubleCheck dcId)) ++ work)
        | .lazyWrapper dcId =>
          dmgVisitWorklist jh hp fuel seen (.inr (.doubleCheck dcId) :: work)
        | .singletonInstance dcId bindingType =>
          if isUiScopeName bindingType then false
          else dmgVisitWorklist jh hp fuel seen (.inr (.doubleCheck dcId) :: work)
        | .updatablesSet items =>
          if items.any (fun p => isUiScopeName p.2) then false
          else dmgVisitWorklist jh hp fuel seen
            (items.map (fun p => .inr (.doubleCheck p.1)) ++ work)
        | .emptyCloseable => dmgVisitWorklist jh hp fuel seen work
        | .eventMetadataCloseable s =>
          if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
        | .eventMetadata s =>
          if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
        | .sectionCloseable s =>
          if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
    | .inr r =>
      match r with
      | .heap addr =>
        dmgVisitWorklist jh hp fuel seen (.inl (.heapRef addr) :: work)
      | .doubleCheck dcId =>
        if seen.dcs.contains dcId then dmgVisitWorklist jh hp fuel seen work
        else
          match dmgLookupDc hp.doubleChecks dcId, dmgLookupDcDel hp.doubleCheckDelegates dcId with
          | some (tyName, cached?), some delRef =>
            if isUiScopeName tyName then false
            else if !(match cached? with | none => true | some (_, cTy) => !isUiScopeName cTy) then
              false
            else dmgVisitWorklist jh hp fuel { seen with dcs := dcId :: seen.dcs } (.inr delRef :: work)
          | _, _ => false
      | .tracedProvider tpId =>
        if seen.tps.contains tpId then dmgVisitWorklist jh hp fuel seen work
        else
          match dmgLookupTp hp.tracedProviders tpId with
          | some (tyName, delRef) =>
            if isUiScopeName tyName then false
            else dmgVisitWorklist jh hp fuel { seen with tps := tpId :: seen.tps } (.inr delRef :: work)
          | none => false
      | .setFactory dcIds =>
        dmgVisitWorklist jh hp fuel seen
          (dcIds.map (fun dcId => .inr (.doubleCheck dcId)) ++ work)
      | .setFactoryBuilder =>
        dmgVisitWorklist jh hp fuel seen
          (hp.builderProvidersRev.map (fun dcId => .inr (.doubleCheck dcId)) ++ work)
      | .providerOf inner => dmgVisitWorklist jh hp fuel seen (.inr inner :: work)
      | .factory fid =>
        if seen.facs.contains fid then dmgVisitWorklist jh hp fuel seen work
        else
          match dmgLookupFactory hp.factories fid with
          | some (cls, deps) =>
            if isUiScopeName cls then false
            else dmgVisitWorklist jh hp fuel { seen with facs := fid :: seen.facs }
              (deps.map .inr ++ work)
          | none => false
      | .algoCompanion cls =>
        if isUiScopeName cls then false else dmgVisitWorklist jh hp fuel seen work
      | .lazyWrapper dcId =>
        dmgVisitWorklist jh hp fuel seen (.inr (.doubleCheck dcId) :: work)
      | .singleton dcId ty =>
        if isUiScopeName ty then false
        else dmgVisitWorklist jh hp fuel seen (.inr (.doubleCheck dcId) :: work)
      | .updatablesSet items =>
        if items.any (fun p => isUiScopeName p.2) then false
        else dmgVisitWorklist jh hp fuel seen
          (items.map (fun p => .inr (.doubleCheck p.1)) ++ work)
      | .composeLifeAppUi _ _ => false
      | .emptyCloseable => dmgVisitWorklist jh hp fuel seen work
      | .eventMetadataCloseable s =>
        if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
      | .eventMetadata s =>
        if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
      | .sectionCloseable s =>
        if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
      | .tracer _ => dmgVisitWorklist jh hp fuel seen work
      | .appArgs _ => dmgVisitWorklist jh hp fuel seen work
      | .uiArgs _ => false
      | .loadedPrefsArgs _ => false
      | .strVal s => if isUiScopeName s then false else dmgVisitWorklist jh hp fuel seen work
      | .className cls => if isUiScopeName cls then false else dmgVisitWorklist jh hp fuel seen work
      | .pairRef a b => dmgVisitWorklist jh hp fuel seen (.inr a :: .inr b :: work)
      | .strArrVal xs =>
        if xs.all (fun s => !isUiScopeName s) then dmgVisitWorklist jh hp fuel seen work else false
      | .primVal => dmgVisitWorklist jh hp fuel seen work
      | .nullRef => dmgVisitWorklist jh hp fuel seen work

/-- Exhaustive, fail-closed, fuel-bounded transitive check that a `DmgRef` and every object,
    `DoubleCheck`, `TracedProvider`, `SetFactory`, `ProviderKt.providerOf`, and Metro factory
    reachable from it contains zero `UiScope` references or bindings. -/
def dmgRefHasNoUiScopeLeak (jh : Jvm.JvmHeap DmgExt) (hp : DmgHeap) (fuel : Nat) (r : DmgRef) :
    Bool :=
  dmgVisitWorklist jh hp fuel {} [.inr r]

/-- Exhaustive, fail-closed, fuel-bounded transitive check that a `DmgVal` and every heap object
    or provider wrapper reachable from it contains zero `UiScope` references or bindings. -/
def valHasNoUiScopeLeak (jh : Jvm.JvmHeap DmgExt) (hp : DmgHeap) (fuel : Nat) (v : DmgVal) :
    Bool :=
  dmgVisitWorklist jh hp fuel {} [.inl v]

/-- True iff `graphAddr` is a `DesktopApplicationGraph$Impl` and EVERY field—including
    transitively through all `DoubleCheck`, `TracedProvider`, `SetFactory`, `ProviderKt.providerOf`,
    Metro factory dependencies, and reachable `.heapRef` objects—has zero `UiScope` leaks. -/
def appGraphHasNoUiScopeLeak (jh : Jvm.JvmHeap DmgExt) (hp : DmgHeap) (graphAddr : Nat)
    (fuel : Nat := 256) : Bool :=
  match jh.get? graphAddr with
  | some (.instance cls fields) =>
    cls == dmgClsAppGraphImpl &&
    !fields.any (fun p => isUiScopeName p.1) &&
    dmgVisitWorklist jh hp fuel { heaps := [graphAddr] } (fields.map (fun p => .inl p.2))
  | _ => false

private def hasTestOrFakeBytes : List UInt8 → Bool
  | 84 :: 101 :: 115 :: 116 :: _ => true -- ASCII "Test"
  | 70 :: 97 :: 107 :: 101 :: _ => true  -- ASCII "Fake"
  | _ :: rest => hasTestOrFakeBytes rest
  | [] => false

/-- Pure single-pass UTF-8 byte check detecting any `"Test"` or `"Fake"` substring in a JVM class name. -/
def hasTestOrFakeSubstr (s : String) : Bool :=
  hasTestOrFakeBytes s.toUTF8.data.toList

/-- True iff `cls` is a production ComposeLife factory (under `com/alexvanyo/composelife/`,
    containing neither `"Test"` nor `"Fake"`). -/
def isProductionFactoryClass (cls : String) : Bool :=
  let bs := cls.toUTF8.data.toList
  dmgBytesPrefix "com/alexvanyo/composelife/".toUTF8.data.toList bs &&
    !hasTestOrFakeBytes bs

/-- Exact list of the 37 production Metro factory classes wired by
    `DesktopApplicationGraph$Impl.<init>` in initialization order. -/
def expectedDesktopProductionFactories : List String := [
  "com/alexvanyo/composelife/logging/di/LoggerBindings$Companion$ProvidesLoggerMetroFactory",
  "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory",
  "com/alexvanyo/composelife/filesystem/di/FileSystemBindings$Companion$ProvidesFileSystemMetroFactory",
  "com/alexvanyo/composelife/preferences/di/PreferencesDataStoreBindings$Companion$ProvidesDataStorePathMetroFactory",
  "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory",
  "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences$MetroFactory",
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory",
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory",
  "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory",
  "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory",
  "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory",
  "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory",
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory",
  "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory",
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory",
  "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory",
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory",
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory",
  "com/alexvanyo/composelife/network/di/EngineFactoryBindings$Companion$ProvidesEngineFactoryWithConfigBlockMetroFactory",
  "com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory",
  "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory",
  "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory",
  "com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory",
  "com/alexvanyo/composelife/clock/di/ClockBindings$Companion$ProvidesClockMetroFactory",
  "com/alexvanyo/composelife/filesystem/di/PersistedDataPathBindings$Companion$ProvidesPersistedDataPathMetroFactory",
  "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory",
  "com/alexvanyo/composelife/imageloader/di/PlatformContextBindings$Companion$ProvidesPlatformContextMetroFactory",
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesMemoryCacheMetroFactory",
  "com/alexvanyo/composelife/ui/cells/CellsFetcher$Factory$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsFetcherFactoryIntoFetcherFactoriesMetroFactory",
  "com/alexvanyo/composelife/ui/cells/CellsKeyer$MetroFactory",
  "com/alexvanyo/composelife/ui/cells/di/CellsImageLoadingBindings$Companion$ProvidesCellsKeyerIntoKeyersMetroFactory",
  "com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory",
  "com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion",
  "com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion",
  "com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion",
  "com/alexvanyo/composelife/random/di/RandomBindings$Companion$ProvidesRandomMetroFactory",
]

/-- Every one of the 37 wired desktop production factories is under `com/alexvanyo/composelife/`
    and contains neither `"Test"` nor `"Fake"`. -/
theorem expectedDesktopProductionFactories_all_production :
    expectedDesktopProductionFactories.all isProductionFactoryClass = true := by
  jvm_rfl

/-- The 11 dispatcher-consuming production factories in `DesktopApplicationGraph$Impl.<init>`,
    paired with the 0-based parameter index receiving `defaultComposeLifeDispatchersProvider`. -/
def dispatcherConsumingFactories : List (String × Nat) := [
  ("com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore$MetroFactory", 2),
  ("com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheMetroFactory", 0),
  ("com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$ProvidesDiskCacheShutdownIntoUpdatableMetroFactory", 1),
  ("com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory", 0),
  ("com/alexvanyo/composelife/network/di/NetworkBindings$Companion$ProvidesHttpClientMetroFactory", 0),
  ("com/alexvanyo/composelife/filesystem/OkioAsyncFileSystem$MetroFactory", 0),
  ("com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory", 0),
  ("com/alexvanyo/composelife/imageloader/di/ImageLoaderBindings$Companion$ProvidesImageLoaderMetroFactory", 5),
  ("com/alexvanyo/composelife/algorithm/FlatLeanHashLifeAlgorithm$MetroFactory$Companion", 0),
  ("com/alexvanyo/composelife/algorithm/HashLifeAlgorithm$MetroFactory$Companion", 0),
  ("com/alexvanyo/composelife/algorithm/LeanHashLifeAlgorithm$MetroFactory$Companion", 0),
]

/-- Checks that every dispatcher-consuming factory in `wired` received the exact same
    `defaultComposeLifeDispatchersProvider` `DoubleCheck` ID `dispDcId`. -/
def allDispatcherConsumersReceive (wired : List (String × List DmgRef)) (dispDcId : Nat) : Bool :=
  dispatcherConsumingFactories.all fun (cls, argIdx) =>
    match wired.find? (fun p => p.1 == cls) with
    | some (_, deps) => deps[argIdx]? == some (.doubleCheck dispDcId)
    | none => false

/-- The 20 `@SingleIn(AppScope::class)` provider fields on `DesktopApplicationGraph$Impl`. -/
def appScopeSingletonFields : List String := [
  "defaultComposeLifeDispatchersProvider",
  "okioDiskPreferencesDataStoreProvider",
  "defaultComposeLifePreferencesProvider",
  "providesDiskCacheProvider",
  "providesDiskCacheShutdownIntoUpdatableProvider",
  "desktopComposeLifeDriverProvider",
  "providesDriverProvider",
  "providesDatabaseProvider",
  "providesCellStateQueriesProvider",
  "providesPatternCollectionQueriesProvider",
  "providesHttpClientProvider",
  "patternCollectionRepositoryImplProvider",
  "providesMemoryCacheProvider",
  "providesCellsFetcherFactoryIntoFetcherFactoriesProvider",
  "providesCellsKeyerIntoKeyersProvider",
  "providesImageLoaderProvider",
  "flatLeanHashLifeAlgorithmProvider",
  "hashLifeAlgorithmProvider",
  "leanHashLifeAlgorithmProvider",
  "providesRandomProvider",
]

/-! ### Zero-Materialization Sequential Composition Helpers -/

private def summarizeAppClose (s1 : DmgState) :=
  let hp1 := s1.heap
  let jh1 := s1.jvmHeap
  (hasLifecycleClosed jh1 0 dmgClsAppGraphImpl 2 1,
   fieldHeapAddr? jh1 0 "metroLifecycle",
   fieldDoubleCheckId? jh1 0 "desktopComposeLifeDriverProvider",
   fieldDoubleCheckId? jh1 0 "providesImageLoaderProvider",
   fieldDoubleCheckId? jh1 0 "providesHttpClientProvider",
   hp1.closedChildrenOfRev.reverse,
   hp1.closedDriversRev.reverse,
   hp1.shutdownImageLoadersRev.reverse,
   hp1.closedHttpClientsRev.reverse,
   hp1.checkedCloseFailureOfRev.reverse,
   hp1.openedTraceSectionsRev.reverse,
   hp1.closedTraceSectionsRev.reverse)

private def summarizeUiClose (s1 : DmgState) :=
  let hp1 := s1.heap
  let jh1 := s1.jvmHeap
  (hasLifecycleClosed jh1 3 dmgClsUiGraphImpl 5 1,
   hasLifecycleClosed jh1 0 dmgClsAppGraphImpl 2 0,
   hp1.addedLifecycleChildrenRev.reverse,
   hp1.closedChildrenOfRev.reverse,
   hp1.removedLifecycleChildrenRev.reverse,
   hp1.closedDriversRev,
   hp1.shutdownImageLoadersRev,
   hp1.closedHttpClientsRev,
   hp1.openedTraceSectionsRev.reverse,
   hp1.closedTraceSectionsRev.reverse)

private def summarizeSingletonChain (s5 : DmgState) :=
  let hp5 := s5.heap
  let jh5 := s5.jvmHeap
  (appScopeSingletonFields.all (isDoubleCheckField jh5 0),
   hp5.builderCapacity,
   hp5.builderProvidersRev.reverse,
   fieldHeapAddr? jh5 3 "desktopApplicationGraphImpl",
   hp5.singletonInstantiationsRev.reverse,
   (dmgLookupTp hp5.tracedProviders 40).map Prod.snd,
   fieldDoubleCheckId? jh5 0 "defaultComposeLifePreferencesProvider")

private theorem dmg_run_init_then_close
    {α : Type}
    (hc : List Jvm.JvmExceptionHandler)
    (fInit fClose : Nat) (pInit pClose : List Jvm.JvmInstr)
    (st0 : DmgState) (hpc0 : st0.pc = 0)
    (mkClose : DmgState → DmgState) (hpcClose : ∀ s, (mkClose s).pc = 0)
    (vInit : DmgVal) (oClose : Jvm.JvmExecOutcome DmgExt)
    (proj : DmgState → α) (expected : α)
    (h : ((Jvm.runJvmResFast dmgHooks fInit pInit 0 pInit st0).bind fun (r0, s0) =>
          (Jvm.runJvmResWithHandlersFast dmgHooks hc (fun _ _ => none) fClose pClose 0 pClose (mkClose s0)).map
            fun (r1, s1) => (r0, r1, proj s1)) = some (vInit, oClose, expected)) :
    ∃ s0 s1,
      Jvm.runJvmRes dmgHooks fInit pInit st0 = some (vInit, s0) ∧
      Jvm.runJvmResWithHandlers dmgHooks hc (fun _ _ => none) fClose pClose (mkClose s0) =
        some (oClose, s1) ∧
      proj s1 = expected := by
  cases he0 : Jvm.runJvmResFast dmgHooks fInit pInit 0 pInit st0 with
  | none => simp [he0] at h
  | some p0 =>
    rcases p0 with ⟨r0, s0⟩
    simp only [he0, Option.bind_some] at h
    cases he1 : Jvm.runJvmResWithHandlersFast dmgHooks hc (fun _ _ => none) fClose pClose 0 pClose (mkClose s0) with
    | none => simp [he1] at h
    | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      simp only [he1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, hp⟩
      exact ⟨s0, s1,
        Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc0 he0,
        Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ (hpcClose s0) he1,
        hp⟩

private theorem dmg_run_init_ui_then_close
    {α : Type}
    (hc : List Jvm.JvmExceptionHandler)
    (fAppInit fUiInit fClose : Nat)
    (pAppInit pUiInit pClose : List Jvm.JvmInstr)
    (st0 : DmgState) (hpc0 : st0.pc = 0)
    (mkUiInit mkClose : DmgState → DmgState)
    (hpcUi : ∀ s, (mkUiInit s).pc = 0) (hpcClose : ∀ s, (mkClose s).pc = 0)
    (vApp vUi : DmgVal) (oClose : Jvm.JvmExecOutcome DmgExt)
    (proj : DmgState → α) (expected : α)
    (h : ((Jvm.runJvmResFast dmgHooks fAppInit pAppInit 0 pAppInit st0).bind fun (rA, sA) =>
          (Jvm.runJvmResFast dmgHooks fUiInit pUiInit 0 pUiInit (mkUiInit sA)).bind fun (rU, sU) =>
          (Jvm.runJvmResWithHandlersFast dmgHooks hc (fun _ _ => none) fClose pClose 0 pClose (mkClose sU)).map
            fun (r1, s1) => (rA, rU, r1, proj s1)) = some (vApp, vUi, oClose, expected)) :
    ∃ sA sU s1,
      Jvm.runJvmRes dmgHooks fAppInit pAppInit st0 = some (vApp, sA) ∧
      Jvm.runJvmRes dmgHooks fUiInit pUiInit (mkUiInit sA) = some (vUi, sU) ∧
      Jvm.runJvmResWithHandlers dmgHooks hc (fun _ _ => none) fClose pClose (mkClose sU) =
        some (oClose, s1) ∧
      proj s1 = expected := by
  cases heA : Jvm.runJvmResFast dmgHooks fAppInit pAppInit 0 pAppInit st0 with
  | none => simp [heA] at h
  | some pA =>
    rcases pA with ⟨rA, sA⟩
    simp only [heA, Option.bind_some] at h
    cases heU : Jvm.runJvmResFast dmgHooks fUiInit pUiInit 0 pUiInit (mkUiInit sA) with
    | none => simp [heU] at h
    | some pU =>
      rcases pU with ⟨rU, sU⟩
      simp only [heU, Option.bind_some] at h
      cases he1 : Jvm.runJvmResWithHandlersFast dmgHooks hc (fun _ _ => none) fClose pClose 0 pClose (mkClose sU) with
      | none => simp [he1] at h
      | some p1 =>
        rcases p1 with ⟨r1, s1⟩
        simp only [he1, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, hp⟩
        exact ⟨sA, sU, s1,
          Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc0 heA,
          Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpcUi sA) heU,
          Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ (hpcClose sU) he1,
          hp⟩

private theorem dmg_run_singleton_chain
    {α : Type}
    (hAppUi : List Jvm.JvmExceptionHandler)
    (fInit fUpd fCreate fUiInit fPrefs fAppUi : Nat)
    (pInit pUpd pCreate pUiInit pPrefs pAppUi : List Jvm.JvmInstr)
    (st0 : DmgState) (hpc0 : st0.pc = 0)
    (mkUpd mkCreate mkUiInit mkPrefs mkAppUi : DmgState → DmgState)
    (hpcUpd : ∀ s, (mkUpd s).pc = 0)
    (hpcCreate : ∀ s, (mkCreate s).pc = 0)
    (hpcUiInit : ∀ s, (mkUiInit s).pc = 0)
    (hpcPrefs : ∀ s, (mkPrefs s).pc = 0)
    (hpcAppUi : ∀ s, (mkAppUi s).pc = 0)
    (vInit vUpd vCreate vUiInit vPrefs : DmgVal)
    (oAppUi : Jvm.JvmExecOutcome DmgExt)
    (proj : DmgState → α)
    (expected : α)
    (h : ((Jvm.runJvmResFast dmgHooks fInit pInit 0 pInit st0).bind fun (r0, s0) =>
          (Jvm.runJvmResFast dmgHooks fUpd pUpd 0 pUpd (mkUpd s0)).bind fun (r1, s1) =>
          (Jvm.runJvmResFast dmgHooks fCreate pCreate 0 pCreate (mkCreate s1)).bind fun (r2, s2) =>
          (Jvm.runJvmResFast dmgHooks fUiInit pUiInit 0 pUiInit (mkUiInit s2)).bind fun (r3, s3) =>
          (Jvm.runJvmResFast dmgHooks fPrefs pPrefs 0 pPrefs (mkPrefs s3)).bind fun (r4, s4) =>
          (Jvm.runJvmResWithHandlersFast dmgHooks hAppUi (fun _ _ => none) fAppUi pAppUi 0 pAppUi (mkAppUi s4)).map
            fun (r5, s5) => (r0, r1, r2, r3, r4, r5, proj s5)) =
          some (vInit, vUpd, vCreate, vUiInit, vPrefs, oAppUi, expected)) :
    ∃ s0 s1 s2 s3 s4 s5,
      Jvm.runJvmRes dmgHooks fInit pInit st0 = some (vInit, s0) ∧
      Jvm.runJvmRes dmgHooks fUpd pUpd (mkUpd s0) = some (vUpd, s1) ∧
      Jvm.runJvmRes dmgHooks fCreate pCreate (mkCreate s1) = some (vCreate, s2) ∧
      Jvm.runJvmRes dmgHooks fUiInit pUiInit (mkUiInit s2) = some (vUiInit, s3) ∧
      Jvm.runJvmRes dmgHooks fPrefs pPrefs (mkPrefs s3) = some (vPrefs, s4) ∧
      Jvm.runJvmResWithHandlers dmgHooks hAppUi (fun _ _ => none) fAppUi pAppUi (mkAppUi s4) =
        some (oAppUi, s5) ∧
      proj s5 = expected := by
  cases he0 : Jvm.runJvmResFast dmgHooks fInit pInit 0 pInit st0 with
  | none => simp [he0] at h
  | some p0 =>
    rcases p0 with ⟨r0, s0⟩
    simp only [he0, Option.bind_some] at h
    cases he1 : Jvm.runJvmResFast dmgHooks fUpd pUpd 0 pUpd (mkUpd s0) with
    | none => simp [he1] at h
    | some p1 =>
      rcases p1 with ⟨r1, s1⟩
      simp only [he1, Option.bind_some] at h
      cases he2 : Jvm.runJvmResFast dmgHooks fCreate pCreate 0 pCreate (mkCreate s1) with
      | none => simp [he2] at h
      | some p2 =>
        rcases p2 with ⟨r2, s2⟩
        simp only [he2, Option.bind_some] at h
        cases he3 : Jvm.runJvmResFast dmgHooks fUiInit pUiInit 0 pUiInit (mkUiInit s2) with
        | none => simp [he3] at h
        | some p3 =>
          rcases p3 with ⟨r3, s3⟩
          simp only [he3, Option.bind_some] at h
          cases he4 : Jvm.runJvmResFast dmgHooks fPrefs pPrefs 0 pPrefs (mkPrefs s3) with
          | none => simp [he4] at h
          | some p4 =>
            rcases p4 with ⟨r4, s4⟩
            simp only [he4, Option.bind_some] at h
            cases he5 : Jvm.runJvmResWithHandlersFast dmgHooks hAppUi (fun _ _ => none) fAppUi pAppUi 0 pAppUi (mkAppUi s4) with
            | none => simp [he5] at h
            | some p5 =>
              rcases p5 with ⟨r5, s5⟩
              simp only [he5, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hp⟩
              exact ⟨s0, s1, s2, s3, s4, s5,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ hpc0 he0,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpcUpd s0) he1,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpcCreate s1) he2,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpcUiInit s2) he3,
                Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ (hpcPrefs s3) he4,
                Jvm.runJvmResWithHandlers_of_fast0 _ _ _ _ _ _ _ (hpcAppUi s4) he5,
                hp⟩

/-! ### Universal Theorem 1 — Exact-Once, Idempotent `close()` & Scope Isolation -/

private theorem dmg_close_already_closed_noop_aux
    (handlers : List Jvm.JvmExceptionHandler)
    (prog : List Jvm.JvmInstr)
    (expectedCls : String) (retPc : Nat)
    (hPc0 : prog[0]? = some (.aload 0))
    (hPc1 : prog[1]? = some (.getfield expectedCls "metroLifecycle"
      "Ldev/zacsweers/metro/internal/GraphLifecycleState;"))
    (hPc2 : prog[2]? = some (.invokevirtual dmgClsLifecycle "markClosed" "()Z"))
    (hPc3 : prog[3]? = some (.ifeq retPc))
    (hPcRet : prog[retPc]? = some .vreturn)
    (st : DmgState) (graphAddr lcAddr : Nat)
    (hClosed : hasLifecycleClosed st.jvmHeap graphAddr expectedCls lcAddr 1 = true) :
    ∃ st2,
      Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 20 prog
        (dmgReset st [(0, .heapRef graphAddr)]) = some (.returned .unit, st2) ∧
      st2.heap = st.heap ∧
      st2.jvmHeap = st.jvmHeap := by
  rcases st with ⟨_pc, _stk, _locs, ⟨⟨objs⟩, statics⟩, hp⟩
  unfold hasLifecycleClosed at hClosed
  cases hObj : objs[graphAddr]? with
  | none => simp only [hObj] at hClosed; cases hClosed
  | some obj =>
    cases obj <;> try (simp only [hObj] at hClosed; cases hClosed)
    rename_i cls fields
    simp only [hObj, Bool.and_eq_true, beq_iff_eq] at hClosed
    rcases hClosed with ⟨rfl, hRest⟩
    cases hFind : (fields.find? (fun p => p.1 == "metroLifecycle")).map Prod.snd with
    | none => simp only [hFind] at hRest; cases hRest
    | some lcVal =>
      cases lcVal <;> try (simp only [hFind] at hRest; cases hRest)
      rename_i a
      simp only [hFind, Bool.and_eq_true, beq_iff_eq] at hRest
      rcases hRest with ⟨rfl, hRead⟩
      cases hRd : Jvm.JvmHeap.readField? ⟨⟨objs⟩, statics⟩ (.heapRef a) "closed" with
      | none => simp only [hRd] at hRead; cases hRead
      | some cv =>
        cases cv <;> try (simp only [hRd] at hRead; cases hRead)
        rename_i c
        simp only [hRd, beq_iff_eq] at hRead
        subst hRead
        have hGet : Jvm.JvmHeap.get? ⟨⟨objs⟩, statics⟩ graphAddr =
            some (.instance cls fields) := by
          simpa [Jvm.JvmHeap.get?] using hObj
        let stReset := dmgReset ⟨_pc, _stk, _locs, ⟨⟨objs⟩, statics⟩, hp⟩ [(0, .heapRef graphAddr)]
        refine ⟨{ stReset with pc := retPc }, ?_, rfl, rfl⟩
        have s0 : Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 20 prog stReset =
            Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 19 prog
              { stReset with pc := 1, stack := [.heapRef graphAddr] } := by
          conv => lhs; rw [Jvm.runJvmResWithHandlers]
          dsimp only [stReset, dmgReset, Jvm.initJvmState, List.foldl]
          rw [hPc0]; simp only [ite_self]; rfl
        have s1 : Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 19 prog
              { stReset with pc := 1, stack := [.heapRef graphAddr] } =
            Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 18 prog
              { stReset with pc := 2, stack := [.heapRef a] } := by
          conv => lhs; rw [Jvm.runJvmResWithHandlers]
          dsimp only; rw [hPc1]; simp only [ite_self]
          dsimp only [Jvm.stepInstr, stReset, dmgReset, Jvm.initJvmState]
          rw [hGet]; dsimp only
          rw [show (cls == cls || dmgHooks.isSubtypeOf cls cls) = true by simp]
          rw [hFind]; rfl
        have s2 : Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 18 prog
              { stReset with pc := 2, stack := [.heapRef a] } =
            Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 17 prog
              { stReset with pc := 3, stack := [.i32 0] } := by
          conv => lhs; rw [Jvm.runJvmResWithHandlers]
          dsimp only; rw [hPc2]; simp only [ite_self]
          dsimp only [Jvm.stepInstr]
          have hStep2 :
              Jvm.stepInvokeVirtualGeneric dmgHooks { stReset with pc := 2, stack := [.heapRef a] }
                dmgClsLifecycle "markClosed" "()Z" =
              (match Jvm.JvmHeap.readField? ⟨⟨objs⟩, statics⟩ (.heapRef a) "closed" with
               | some (.i32 0) =>
                 let jh' := Jvm.JvmHeap.writeField ⟨⟨objs⟩, statics⟩ a "closed" (.i32 1)
                 .inl (some { stReset with pc := 3, stack := [.i32 1], jvmHeap := jh' })
               | some (.i32 1) => .inl (some { stReset with pc := 3, stack := [.i32 0] })
               | _ => .inr none) := by
            jvm_rfl
          rw [hStep2, hRd]; rfl
        have s3 : Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 17 prog
              { stReset with pc := 3, stack := [.i32 0] } =
            Jvm.runJvmResWithHandlers dmgHooks handlers (fun _ _ => none) 16 prog
              { stReset with pc := retPc, stack := [] } := by
          conv => lhs; rw [Jvm.runJvmResWithHandlers]
          dsimp only; rw [hPc3]; rfl
        rw [s0, s1, s2, s3]
        conv => lhs; rw [Jvm.runJvmResWithHandlers]
        dsimp only; rw [hPcRet]; simp only [ite_self]; rfl

private theorem dmg_appGraph_close_already_closed_noop
    (st : DmgState) (appAddr lcAddr : Nat)
    (hClosed : hasLifecycleClosed st.jvmHeap appAddr dmgClsAppGraphImpl lcAddr 1 = true) :
    ∃ st2,
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_close_prog
        (dmgReset st [(0, .heapRef appAddr)]) = some (.returned .unit, st2) ∧
      st2.heap = st.heap ∧
      st2.jvmHeap = st.jvmHeap :=
  dmg_close_already_closed_noop_aux
    DesktopApplicationGraph_Impl_close_handlers
    DesktopApplicationGraph_Impl_close_prog
    dmgClsAppGraphImpl 554
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    st appAddr lcAddr hClosed

private theorem dmg_uiGraph_close_already_closed_noop
    (st : DmgState) (uiAddr lcAddr : Nat)
    (hClosed : hasLifecycleClosed st.jvmHeap uiAddr dmgClsUiGraphImpl lcAddr 1 = true) :
    ∃ st2,
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
        (dmgReset st [(0, .heapRef uiAddr)]) = some (.returned .unit, st2) ∧
      st2.heap = st.heap ∧
      st2.jvmHeap = st.jvmHeap :=
  dmg_close_already_closed_noop_aux
    DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
    DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
    dmgClsUiGraphImpl 146
    (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl) (by jvm_rfl)
    st uiAddr lcAddr hClosed

private theorem desktopApplicationGraph_close_exact_once_traceOff
    (tracerId appArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := false }
    ∃ stInit st1 st2,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 600 DesktopApplicationGraph_Impl_close_prog
        (dmgReset stInit [(0, .heapRef 0)]) = some (.returned .unit, st1) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_close_prog
        (dmgReset st1 [(0, .heapRef 0)]) = some (.returned .unit, st2) ∧
      hasLifecycleClosed st1.jvmHeap 0 dmgClsAppGraphImpl 2 1 = true ∧
      st1.heap.closedChildrenOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.closedDriversRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "desktopComposeLifeDriverProvider").toList ∧
      st1.heap.shutdownImageLoadersRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesImageLoaderProvider").toList ∧
      st1.heap.closedHttpClientsRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesHttpClientProvider").toList ∧
      st1.heap.checkedCloseFailureOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.openedTraceSectionsRev.reverse = [] ∧
      st1.heap.closedTraceSectionsRev.reverse = [] ∧
      st2.heap = st1.heap ∧
      st2.jvmHeap = st1.jvmHeap := by
  intro jh0 st0
  obtain ⟨s0, s1, h0, h1, hp⟩ :=
    dmg_run_init_then_close DesktopApplicationGraph_Impl_close_handlers
      650 600 DesktopApplicationGraph_Impl_init_prog DesktopApplicationGraph_Impl_close_prog
      st0 rfl (fun s => dmgReset s [(0, .heapRef 0)]) (fun _ => rfl)
      .unit (.returned .unit)
      summarizeAppClose
      (true, some 2, some 5, some 15, some 10,
       [2], [5], [15], [10], [2], [], [])
      (by jvm_rfl)
  dsimp only [summarizeAppClose] at hp
  rcases Prod.mk.inj hp with ⟨hClosed, hp⟩
  rcases Prod.mk.inj hp with ⟨hLc, hp⟩
  rcases Prod.mk.inj hp with ⟨hDrvF, hp⟩
  rcases Prod.mk.inj hp with ⟨hImgF, hp⟩
  rcases Prod.mk.inj hp with ⟨hHttpF, hp⟩
  rcases Prod.mk.inj hp with ⟨hCh, hp⟩
  rcases Prod.mk.inj hp with ⟨hDrv, hp⟩
  rcases Prod.mk.inj hp with ⟨hImg, hp⟩
  rcases Prod.mk.inj hp with ⟨hHttp, hp⟩
  rcases Prod.mk.inj hp with ⟨hChk, hp⟩
  rcases Prod.mk.inj hp with ⟨hOp, hCl⟩
  obtain ⟨s2, h2, hHeapEq, hJhEq⟩ := dmg_appGraph_close_already_closed_noop s1 0 2 hClosed
  exact ⟨s0, s1, s2, h0, h1, h2, hClosed,
    by simp [hCh, hLc], by simp [hDrv, hDrvF], by simp [hImg, hImgF],
    by simp [hHttp, hHttpF], by simp [hChk, hLc], hOp, hCl, hHeapEq, hJhEq⟩

private theorem desktopApplicationGraph_close_exact_once_traceOn
    (tracerId appArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := true }
    ∃ stInit st1 st2,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 600 DesktopApplicationGraph_Impl_close_prog
        (dmgReset stInit [(0, .heapRef 0)]) = some (.returned .unit, st1) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_close_prog
        (dmgReset st1 [(0, .heapRef 0)]) = some (.returned .unit, st2) ∧
      hasLifecycleClosed st1.jvmHeap 0 dmgClsAppGraphImpl 2 1 = true ∧
      st1.heap.closedChildrenOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.closedDriversRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "desktopComposeLifeDriverProvider").toList ∧
      st1.heap.shutdownImageLoadersRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesImageLoaderProvider").toList ∧
      st1.heap.closedHttpClientsRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesHttpClientProvider").toList ∧
      st1.heap.checkedCloseFailureOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.openedTraceSectionsRev.reverse =
        ["DesktopApplicationGraph.close", "DesktopApplicationGraph.closeDriver",
         "DesktopApplicationGraph.shutdownImageLoader", "DesktopApplicationGraph.closeHttpClient"] ∧
      st1.heap.closedTraceSectionsRev.reverse =
        ["DesktopApplicationGraph.closeDriver", "DesktopApplicationGraph.shutdownImageLoader",
         "DesktopApplicationGraph.closeHttpClient", "DesktopApplicationGraph.close"] ∧
      st2.heap = st1.heap ∧
      st2.jvmHeap = st1.jvmHeap := by
  intro jh0 st0
  obtain ⟨s0, s1, h0, h1, hp⟩ :=
    dmg_run_init_then_close DesktopApplicationGraph_Impl_close_handlers
      650 600 DesktopApplicationGraph_Impl_init_prog DesktopApplicationGraph_Impl_close_prog
      st0 rfl (fun s => dmgReset s [(0, .heapRef 0)]) (fun _ => rfl)
      .unit (.returned .unit)
      summarizeAppClose
      (true, some 2, some 5, some 15, some 10,
       [2], [5], [15], [10], [2],
       ["DesktopApplicationGraph.close", "DesktopApplicationGraph.closeDriver",
        "DesktopApplicationGraph.shutdownImageLoader", "DesktopApplicationGraph.closeHttpClient"],
       ["DesktopApplicationGraph.closeDriver", "DesktopApplicationGraph.shutdownImageLoader",
        "DesktopApplicationGraph.closeHttpClient", "DesktopApplicationGraph.close"])
      (by jvm_rfl)
  dsimp only [summarizeAppClose] at hp
  rcases Prod.mk.inj hp with ⟨hClosed, hp⟩
  rcases Prod.mk.inj hp with ⟨hLc, hp⟩
  rcases Prod.mk.inj hp with ⟨hDrvF, hp⟩
  rcases Prod.mk.inj hp with ⟨hImgF, hp⟩
  rcases Prod.mk.inj hp with ⟨hHttpF, hp⟩
  rcases Prod.mk.inj hp with ⟨hCh, hp⟩
  rcases Prod.mk.inj hp with ⟨hDrv, hp⟩
  rcases Prod.mk.inj hp with ⟨hImg, hp⟩
  rcases Prod.mk.inj hp with ⟨hHttp, hp⟩
  rcases Prod.mk.inj hp with ⟨hChk, hp⟩
  rcases Prod.mk.inj hp with ⟨hOp, hCl⟩
  obtain ⟨s2, h2, hHeapEq, hJhEq⟩ := dmg_appGraph_close_already_closed_noop s1 0 2 hClosed
  exact ⟨s0, s1, s2, h0, h1, h2, hClosed,
    by simp [hCh, hLc], by simp [hDrv, hDrvF], by simp [hImg, hImgF],
    by simp [hHttp, hHttpF], by simp [hChk, hLc], hOp, hCl, hHeapEq, hJhEq⟩

/-- **Theorem 1a (Exact-once, idempotent `DesktopApplicationGraph$Impl.close()`)**:
    Starting directly from a freshly constructed `DesktopApplicationGraph$Impl` (produced by
    executing the real lifted `DesktopApplicationGraph_Impl_init_prog`), for any `tracerId`,
    `appArgsId`, and `traceEnabled : Bool`:
    1. The **first** call to `DesktopApplicationGraph_Impl_close_prog` transitions `metroLifecycle`
       from open (`0`) to closed (`1`), closes children on `metroLifecycle` once, invokes
       `closeDriver`, `shutdownImageLoader`, and `closeHttpClient` in exact order with the exact
       `DoubleCheck` providers (`desktopComposeLifeDriverProvider`, `providesImageLoaderProvider`,
       `providesHttpClientProvider`), checks close failures, and records balanced trace sections
       when `traceEnabled = true` (zero traced sections when `traceEnabled = false`).
    2. The **second** call to `DesktopApplicationGraph_Impl_close_prog` directly on `st1` sees
       `markClosed() = false` and returns immediately as a strict no-op:
       `st2.heap = st1.heap ∧ st2.jvmHeap = st1.jvmHeap` (zero double-closes, zero mutations). -/
theorem desktopApplicationGraph_close_exact_once_idempotent
    (tracerId appArgsId : Nat) (traceEnabled : Bool) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := traceEnabled }
    ∃ stInit st1 st2,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 600 DesktopApplicationGraph_Impl_close_prog
        (dmgReset stInit [(0, .heapRef 0)]) = some (.returned .unit, st1) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_close_prog
        (dmgReset st1 [(0, .heapRef 0)]) = some (.returned .unit, st2) ∧
      hasLifecycleClosed st1.jvmHeap 0 dmgClsAppGraphImpl 2 1 = true ∧
      st1.heap.closedChildrenOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.closedDriversRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "desktopComposeLifeDriverProvider").toList ∧
      st1.heap.shutdownImageLoadersRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesImageLoaderProvider").toList ∧
      st1.heap.closedHttpClientsRev.reverse =
        (fieldDoubleCheckId? st1.jvmHeap 0 "providesHttpClientProvider").toList ∧
      st1.heap.checkedCloseFailureOfRev.reverse =
        (fieldHeapAddr? st1.jvmHeap 0 "metroLifecycle").toList ∧
      st1.heap.openedTraceSectionsRev.reverse =
        (if traceEnabled then
          ["DesktopApplicationGraph.close", "DesktopApplicationGraph.closeDriver",
           "DesktopApplicationGraph.shutdownImageLoader", "DesktopApplicationGraph.closeHttpClient"]
         else []) ∧
      st1.heap.closedTraceSectionsRev.reverse =
        (if traceEnabled then
          ["DesktopApplicationGraph.closeDriver", "DesktopApplicationGraph.shutdownImageLoader",
           "DesktopApplicationGraph.closeHttpClient", "DesktopApplicationGraph.close"]
         else []) ∧
      st2.heap = st1.heap ∧
      st2.jvmHeap = st1.jvmHeap := by
  cases traceEnabled
  · exact desktopApplicationGraph_close_exact_once_traceOff tracerId appArgsId
  · exact desktopApplicationGraph_close_exact_once_traceOn tracerId appArgsId

/-- **Theorem 1b (`DesktopUiGraphImpl.close()` scope isolation & idempotence)**:
    Starting from a live `DesktopApplicationGraph$Impl` and a child `DesktopUiGraphImpl`
    constructed via `DesktopApplicationGraph_Impl_init_prog` +
    `DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog`:
    1. First call to `DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog` closes ONLY
       `UiScope` children (`closedChildrenOf = [5]`), detaches `uiLifecycle` (`5`) from parent
       `appLifecycle` (`2`), leaves parent `appLifecycle` OPEN (`closed = 0`), and NEVER closes
       any `AppScope` resource (`closedDrivers = []`, `shutdownImageLoaders = []`,
       `closedHttpClients = []`).
    2. Second call directly on `st1` is a strict no-op:
       `st2.heap = st1.heap ∧ st2.jvmHeap = st1.jvmHeap`. -/
theorem desktopUiGraph_close_scope_isolated_and_idempotent
    (tracerId appArgsId uiArgsId : Nat) (traceEnabled : Bool) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := traceEnabled }
    let mkUiInit (s : DmgState) : DmgState :=
      let (uiAddr, jh') := s.jvmHeap.allocFast (.instance dmgClsUiGraphImpl [])
      dmgInit [(0, .heapRef uiAddr), (1, .heapRef 0), (2, .ext (.uiGraphArgs uiArgsId))] jh' s.heap
    ∃ stApp stUi st1 st2,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stApp) ∧
      Jvm.runJvmRes dmgHooks 50 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        (mkUiInit stApp) = some (.unit, stUi) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
        (fun _ _ => none) 200 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
        (dmgReset stUi [(0, .heapRef 3)]) = some (.returned .unit, st1) ∧
      Jvm.runJvmResWithHandlers dmgHooks DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
        (fun _ _ => none) 20 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
        (dmgReset st1 [(0, .heapRef 3)]) = some (.returned .unit, st2) ∧
      hasLifecycleClosed st1.jvmHeap 3 dmgClsUiGraphImpl 5 1 = true ∧
      hasLifecycleClosed st1.jvmHeap 0 dmgClsAppGraphImpl 2 0 = true ∧
      st1.heap.addedLifecycleChildrenRev.reverse = [(2, 3, 5)] ∧
      st1.heap.closedChildrenOfRev.reverse = [5] ∧
      st1.heap.removedLifecycleChildrenRev.reverse = [(2, 5)] ∧
      st1.heap.closedDriversRev = [] ∧
      st1.heap.shutdownImageLoadersRev = [] ∧
      st1.heap.closedHttpClientsRev = [] ∧
      st1.heap.openedTraceSectionsRev.reverse =
        (if traceEnabled then ["DesktopUiGraph.close"] else []) ∧
      st1.heap.closedTraceSectionsRev.reverse =
        (if traceEnabled then ["DesktopUiGraph.close"] else []) ∧
      st2.heap = st1.heap ∧
      st2.jvmHeap = st1.jvmHeap := by
  intro jh0 st0 mkUiInit
  cases traceEnabled
  · obtain ⟨sA, sU, s1, hA, hU, h1, hp⟩ :=
      dmg_run_init_ui_then_close DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
        650 50 200
        DesktopApplicationGraph_Impl_init_prog
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
        st0 rfl mkUiInit (fun s => dmgReset s [(0, .heapRef 3)])
        (fun _ => rfl) (fun _ => rfl)
        .unit .unit (.returned .unit)
        summarizeUiClose
        (true, true, [(2, 3, 5)], [5], [(2, 5)], [], [], [], [], [])
        (by jvm_rfl)
    dsimp only [summarizeUiClose] at hp
    rcases Prod.mk.inj hp with ⟨hUiCl, hp⟩
    rcases Prod.mk.inj hp with ⟨hAppOpen, hp⟩
    rcases Prod.mk.inj hp with ⟨hAdd, hp⟩
    rcases Prod.mk.inj hp with ⟨hCh, hp⟩
    rcases Prod.mk.inj hp with ⟨hRem, hp⟩
    rcases Prod.mk.inj hp with ⟨hDrv, hp⟩
    rcases Prod.mk.inj hp with ⟨hImg, hp⟩
    rcases Prod.mk.inj hp with ⟨hHttp, hp⟩
    rcases Prod.mk.inj hp with ⟨hOp, hCl⟩
    obtain ⟨s2, h2, hHeapEq, hJhEq⟩ := dmg_uiGraph_close_already_closed_noop s1 3 5 hUiCl
    exact ⟨sA, sU, s1, s2, hA, hU, h1, h2, hUiCl, hAppOpen, hAdd, hCh, hRem,
      hDrv, hImg, hHttp, hOp, hCl, hHeapEq, hJhEq⟩
  · obtain ⟨sA, sU, s1, hA, hU, h1, hp⟩ :=
      dmg_run_init_ui_then_close DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_handlers
        650 50 200
        DesktopApplicationGraph_Impl_init_prog
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_close_prog
        st0 rfl mkUiInit (fun s => dmgReset s [(0, .heapRef 3)])
        (fun _ => rfl) (fun _ => rfl)
        .unit .unit (.returned .unit)
        summarizeUiClose
        (true, true, [(2, 3, 5)], [5], [(2, 5)], [], [], [],
         ["DesktopUiGraph.close"], ["DesktopUiGraph.close"])
        (by jvm_rfl)
    dsimp only [summarizeUiClose] at hp
    rcases Prod.mk.inj hp with ⟨hUiCl, hp⟩
    rcases Prod.mk.inj hp with ⟨hAppOpen, hp⟩
    rcases Prod.mk.inj hp with ⟨hAdd, hp⟩
    rcases Prod.mk.inj hp with ⟨hCh, hp⟩
    rcases Prod.mk.inj hp with ⟨hRem, hp⟩
    rcases Prod.mk.inj hp with ⟨hDrv, hp⟩
    rcases Prod.mk.inj hp with ⟨hImg, hp⟩
    rcases Prod.mk.inj hp with ⟨hHttp, hp⟩
    rcases Prod.mk.inj hp with ⟨hOp, hCl⟩
    obtain ⟨s2, h2, hHeapEq, hJhEq⟩ := dmg_uiGraph_close_already_closed_noop s1 3 5 hUiCl
    exact ⟨sA, sU, s1, s2, hA, hU, h1, h2, hUiCl, hAppOpen, hAdd, hCh, hRem,
      hDrv, hImg, hHttp, hOp, hCl, hHeapEq, hJhEq⟩

/-! ### Universal Theorem 2 — Same-Instance Singleton Identity (`DoubleCheck`) -/

private theorem desktopApplicationGraph_doubleCheck_singleton_identity_traceOff
    (tracerId appArgsId uiArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := false }
    ∃ stInit stUpd stCreate stUiInit stPrefs stAppUi,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmRes dmgHooks 60 DesktopApplicationGraph_Impl_getAppUpdatables_prog
        (dmgReset stInit [(0, .heapRef 0)]) =
        some (.ext (.updatablesSet [
          (2, "DefaultComposeLifePreferences"),
          (4, "Updatable"),
          (11, "PatternCollectionRepositoryImpl"),
          (1, "OkioDiskPreferencesDataStore")]), stUpd) ∧
      Jvm.runJvmRes dmgHooks 40 DesktopApplicationGraph_Impl_create_prog
        (dmgReset stUpd [(0, .heapRef 0), (1, .ext (.uiGraphArgs uiArgsId))]) =
        some (.heapRef 3, stCreate) ∧
      Jvm.runJvmRes dmgHooks 50 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        (dmgReset stCreate [(0, .heapRef 3), (1, .heapRef 0),
          (2, .ext (.uiGraphArgs uiArgsId))]) =
        some (.unit, stUiInit) ∧
      Jvm.runJvmRes dmgHooks 30 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifePreferences_prog
        (dmgReset stUiInit [(0, .heapRef 3)]) =
        some (.ext (.singletonInstance 2 "DefaultComposeLifePreferences"), stPrefs) ∧
      Jvm.runJvmResWithHandlers dmgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
        (dmgReset stPrefs [(0, .heapRef 3)]) =
        some (.returned (.ext (.composeLifeAppUi 40 41)), stAppUi) ∧
      appScopeSingletonFields.all (isDoubleCheckField stAppUi.jvmHeap 0) = true ∧
      stAppUi.heap.builderCapacity = some (4, 0) ∧
      stAppUi.heap.builderProvidersRev.reverse = [2, 4, 11, 1] ∧
      stAppUi.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" =
        some (.heapRef 0) ∧
      stAppUi.heap.singletonInstantiationsRev.reverse = [
        (2, "DefaultComposeLifePreferences"),
        (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"),
        (1, "OkioDiskPreferencesDataStore")] ∧
      (dmgLookupTp stAppUi.heap.tracedProviders 40).map Prod.snd =
        (fieldDoubleCheckId? stAppUi.jvmHeap 0 "defaultComposeLifePreferencesProvider").map
          DmgRef.doubleCheck := by
  intro jh0 st0
  obtain ⟨s0, s1, s2, s3, s4, s5, h0, h1, h2, h3, h4, h5, hp⟩ :=
    dmg_run_singleton_chain
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
      650 60 40 50 30 200
      DesktopApplicationGraph_Impl_init_prog
      DesktopApplicationGraph_Impl_getAppUpdatables_prog
      DesktopApplicationGraph_Impl_create_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifePreferences_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
      st0 rfl
      (fun s => dmgReset s [(0, .heapRef 0)])
      (fun s => dmgReset s [(0, .heapRef 0), (1, .ext (.uiGraphArgs uiArgsId))])
      (fun s => dmgReset s [(0, .heapRef 3), (1, .heapRef 0),
        (2, .ext (.uiGraphArgs uiArgsId))])
      (fun s => dmgReset s [(0, .heapRef 3)])
      (fun s => dmgReset s [(0, .heapRef 3)])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      .unit
      (.ext (.updatablesSet [
        (2, "DefaultComposeLifePreferences"),
        (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"),
        (1, "OkioDiskPreferencesDataStore")]))
      (.heapRef 3)
      .unit
      (.ext (.singletonInstance 2 "DefaultComposeLifePreferences"))
      (.returned (.ext (.composeLifeAppUi 40 41)))
      summarizeSingletonChain
      (true, some (4, 0), [2, 4, 11, 1], some 0,
       [(2, "DefaultComposeLifePreferences"), (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"), (1, "OkioDiskPreferencesDataStore")],
       some (.doubleCheck 2), some 2)
      (by jvm_rfl)
  dsimp only [summarizeSingletonChain] at hp
  rcases Prod.mk.inj hp with ⟨hDcAll, hp⟩
  rcases Prod.mk.inj hp with ⟨hCap, hp⟩
  rcases Prod.mk.inj hp with ⟨hProvs, hp⟩
  rcases Prod.mk.inj hp with ⟨hBack, hp⟩
  rcases Prod.mk.inj hp with ⟨hInst, hp⟩
  rcases Prod.mk.inj hp with ⟨hDel40, hPrefsField⟩
  have hBack' : s5.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" = some (.heapRef 0) := by
    unfold fieldHeapAddr? at hBack
    cases hrf : s5.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" with
    | none => simp [hrf] at hBack
    | some v => cases v <;> simp [hrf] at hBack ⊢; exact hBack
  exact ⟨s0, s1, s2, s3, s4, s5, h0, h1, h2, h3, h4, h5,
    hDcAll, hCap, hProvs, hBack', hInst, by simp [hDel40, hPrefsField]⟩

private theorem desktopApplicationGraph_doubleCheck_singleton_identity_traceOn
    (tracerId appArgsId uiArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := true }
    ∃ stInit stUpd stCreate stUiInit stPrefs stAppUi,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmRes dmgHooks 60 DesktopApplicationGraph_Impl_getAppUpdatables_prog
        (dmgReset stInit [(0, .heapRef 0)]) =
        some (.ext (.updatablesSet [
          (2, "DefaultComposeLifePreferences"),
          (4, "Updatable"),
          (11, "PatternCollectionRepositoryImpl"),
          (1, "OkioDiskPreferencesDataStore")]), stUpd) ∧
      Jvm.runJvmRes dmgHooks 40 DesktopApplicationGraph_Impl_create_prog
        (dmgReset stUpd [(0, .heapRef 0), (1, .ext (.uiGraphArgs uiArgsId))]) =
        some (.heapRef 3, stCreate) ∧
      Jvm.runJvmRes dmgHooks 50 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        (dmgReset stCreate [(0, .heapRef 3), (1, .heapRef 0),
          (2, .ext (.uiGraphArgs uiArgsId))]) =
        some (.unit, stUiInit) ∧
      Jvm.runJvmRes dmgHooks 30 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifePreferences_prog
        (dmgReset stUiInit [(0, .heapRef 3)]) =
        some (.ext (.singletonInstance 2 "DefaultComposeLifePreferences"), stPrefs) ∧
      Jvm.runJvmResWithHandlers dmgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
        (dmgReset stPrefs [(0, .heapRef 3)]) =
        some (.returned (.ext (.composeLifeAppUi 40 41)), stAppUi) ∧
      appScopeSingletonFields.all (isDoubleCheckField stAppUi.jvmHeap 0) = true ∧
      stAppUi.heap.builderCapacity = some (4, 0) ∧
      stAppUi.heap.builderProvidersRev.reverse = [2, 4, 11, 1] ∧
      stAppUi.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" =
        some (.heapRef 0) ∧
      stAppUi.heap.singletonInstantiationsRev.reverse = [
        (2, "DefaultComposeLifePreferences"),
        (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"),
        (1, "OkioDiskPreferencesDataStore")] ∧
      (dmgLookupTp stAppUi.heap.tracedProviders 40).map Prod.snd =
        (fieldDoubleCheckId? stAppUi.jvmHeap 0 "defaultComposeLifePreferencesProvider").map
          DmgRef.doubleCheck := by
  intro jh0 st0
  obtain ⟨s0, s1, s2, s3, s4, s5, h0, h1, h2, h3, h4, h5, hp⟩ :=
    dmg_run_singleton_chain
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
      650 60 40 50 30 200
      DesktopApplicationGraph_Impl_init_prog
      DesktopApplicationGraph_Impl_getAppUpdatables_prog
      DesktopApplicationGraph_Impl_create_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifePreferences_prog
      DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
      st0 rfl
      (fun s => dmgReset s [(0, .heapRef 0)])
      (fun s => dmgReset s [(0, .heapRef 0), (1, .ext (.uiGraphArgs uiArgsId))])
      (fun s => dmgReset s [(0, .heapRef 3), (1, .heapRef 0),
        (2, .ext (.uiGraphArgs uiArgsId))])
      (fun s => dmgReset s [(0, .heapRef 3)])
      (fun s => dmgReset s [(0, .heapRef 3)])
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      .unit
      (.ext (.updatablesSet [
        (2, "DefaultComposeLifePreferences"),
        (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"),
        (1, "OkioDiskPreferencesDataStore")]))
      (.heapRef 3)
      .unit
      (.ext (.singletonInstance 2 "DefaultComposeLifePreferences"))
      (.returned (.ext (.composeLifeAppUi 40 41)))
      summarizeSingletonChain
      (true, some (4, 0), [2, 4, 11, 1], some 0,
       [(2, "DefaultComposeLifePreferences"), (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"), (1, "OkioDiskPreferencesDataStore")],
       some (.doubleCheck 2), some 2)
      (by jvm_rfl)
  dsimp only [summarizeSingletonChain] at hp
  rcases Prod.mk.inj hp with ⟨hDcAll, hp⟩
  rcases Prod.mk.inj hp with ⟨hCap, hp⟩
  rcases Prod.mk.inj hp with ⟨hProvs, hp⟩
  rcases Prod.mk.inj hp with ⟨hBack, hp⟩
  rcases Prod.mk.inj hp with ⟨hInst, hp⟩
  rcases Prod.mk.inj hp with ⟨hDel40, hPrefsField⟩
  have hBack' : s5.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" = some (.heapRef 0) := by
    unfold fieldHeapAddr? at hBack
    cases hrf : s5.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" with
    | none => simp [hrf] at hBack
    | some v => cases v <;> simp [hrf] at hBack ⊢; exact hBack
  exact ⟨s0, s1, s2, s3, s4, s5, h0, h1, h2, h3, h4, h5,
    hDcAll, hCap, hProvs, hBack', hInst, by simp [hDel40, hPrefsField]⟩

/-- **Theorem 2 (End-to-end `DoubleCheck` singleton identity across `appUpdatables` & `DesktopUiGraph`)**:
    Chaining the real lifted Metro JVM bytecode methods in sequence without mocked intermediate
    states:
    1. `DesktopApplicationGraph$Impl.<init>` wraps all 20 `@SingleIn(AppScope::class)` providers
       (including `defaultComposeLifePreferencesProvider` at `dcId 2`,
       `providesDiskCacheShutdownIntoUpdatableProvider` at `dcId 4`,
       `patternCollectionRepositoryImplProvider` at `dcId 11`, and
       `okioDiskPreferencesDataStoreProvider` at `dcId 1`) in `DoubleCheck` cells.
    2. `DesktopApplicationGraph$Impl.getAppUpdatables()` passes those EXACT 4 `DoubleCheck`
       provider fields (`[2, 4, 11, 1]`) into `SetFactory.builder(4, 0)` and resolves the 4-element
       `Set<Updatable>` whose first element is `(2, "DefaultComposeLifePreferences")`, caching all 4
       singletons.
    3. `DesktopApplicationGraph$Impl.create(uiGraphArguments)` + `DesktopUiGraphImpl.<init>`
       constructs `DesktopUiGraphImpl` (`heapRef 3`) pointing back to the EXACT SAME
       `DesktopApplicationGraph$Impl` (`heapRef 0`).
    4. `DesktopUiGraphImpl.getComposeLifePreferences()` invokes the **EXACT SAME `DoubleCheck`
       instance** (`dcId 2`) as `getAppUpdatables()`, hitting the `DoubleCheck` cache and returning
       `.ext (.singletonInstance 2 "DefaultComposeLifePreferences")` with **ZERO re-instantiation**.
    5. `DesktopUiGraphImpl.getComposeLifeAppUi()` wraps that **EXACT SAME `DoubleCheck`
       instance** (`dcId 2`) in its `DefaultComposeLifePreferences` `TracedProvider` (`tpId 40`) and
       passes it to `ComposeLifeAppUi$MetroFactory.newInstance`. -/
theorem desktopApplicationGraph_doubleCheck_singleton_identity
    (tracerId appArgsId uiArgsId : Nat) (traceEnabled : Bool) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let st0 := dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
      (2, .ext (.appGraphArgs appArgsId))] jh0 { traceEnabled := traceEnabled }
    ∃ stInit stUpd stCreate stUiInit stPrefs stAppUi,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog st0 =
        some (.unit, stInit) ∧
      Jvm.runJvmRes dmgHooks 60 DesktopApplicationGraph_Impl_getAppUpdatables_prog
        (dmgReset stInit [(0, .heapRef 0)]) =
        some (.ext (.updatablesSet [
          (2, "DefaultComposeLifePreferences"),
          (4, "Updatable"),
          (11, "PatternCollectionRepositoryImpl"),
          (1, "OkioDiskPreferencesDataStore")]), stUpd) ∧
      Jvm.runJvmRes dmgHooks 40 DesktopApplicationGraph_Impl_create_prog
        (dmgReset stUpd [(0, .heapRef 0), (1, .ext (.uiGraphArgs uiArgsId))]) =
        some (.heapRef 3, stCreate) ∧
      Jvm.runJvmRes dmgHooks 50 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_init_prog
        (dmgReset stCreate [(0, .heapRef 3), (1, .heapRef 0),
          (2, .ext (.uiGraphArgs uiArgsId))]) =
        some (.unit, stUiInit) ∧
      Jvm.runJvmRes dmgHooks 30 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifePreferences_prog
        (dmgReset stUiInit [(0, .heapRef 3)]) =
        some (.ext (.singletonInstance 2 "DefaultComposeLifePreferences"), stPrefs) ∧
      Jvm.runJvmResWithHandlers dmgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
        (dmgReset stPrefs [(0, .heapRef 3)]) =
        some (.returned (.ext (.composeLifeAppUi 40 41)), stAppUi) ∧
      appScopeSingletonFields.all (isDoubleCheckField stAppUi.jvmHeap 0) = true ∧
      stAppUi.heap.builderCapacity = some (4, 0) ∧
      stAppUi.heap.builderProvidersRev.reverse = [2, 4, 11, 1] ∧
      stAppUi.jvmHeap.readField? (.heapRef 3) "desktopApplicationGraphImpl" =
        some (.heapRef 0) ∧
      stAppUi.heap.singletonInstantiationsRev.reverse = [
        (2, "DefaultComposeLifePreferences"),
        (4, "Updatable"),
        (11, "PatternCollectionRepositoryImpl"),
        (1, "OkioDiskPreferencesDataStore")] ∧
      (dmgLookupTp stAppUi.heap.tracedProviders 40).map Prod.snd =
        (fieldDoubleCheckId? stAppUi.jvmHeap 0 "defaultComposeLifePreferencesProvider").map
          DmgRef.doubleCheck := by
  cases traceEnabled
  · exact desktopApplicationGraph_doubleCheck_singleton_identity_traceOff tracerId appArgsId uiArgsId
  · exact desktopApplicationGraph_doubleCheck_singleton_identity_traceOn tracerId appArgsId uiArgsId

/-! ### Universal Theorem 3 — Zero `UiScope` Leaks into `AppScope` & Non-Null Factory/UI Outputs -/

private theorem desktopApplicationGraph_init_no_ui_scope_leak
    (tracerId appArgsId : Nat) :
    let jhApp := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ stInit,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId))] jhApp) =
        some (.unit, stInit) ∧
      appGraphHasNoUiScopeLeak stInit.jvmHeap stInit.heap 0 = true := by
  intro jhApp
  jvm_prove

/-- **Theorem 3 (Zero `UiScope` leaks into `AppScope` & non-null `Factory.create` / `DesktopUiGraph` outputs)**:
    1. `DesktopApplicationGraph$Factory$Impl.create(tracer, appArgs)` returns a non-null
       `DesktopApplicationGraph$Impl` (`heapRef 1 ≠ .null`) and delegates through the synthetic
       3-arg constructor `DesktopApplicationGraph_Impl_init_1_prog` to
       `DesktopApplicationGraph_Impl_init_prog`.
    2. Every field written onto `DesktopApplicationGraph$Impl` by `DesktopApplicationGraph_Impl_init_prog`
       satisfies `appGraphHasNoUiScopeLeak = true` (zero `UiGraphArguments` / `WindowState` /
       `Clipboard` / `DesktopUiGraph` references anywhere in `AppScope`).
    3. `DesktopUiGraphImpl.getUiUpdatables()` invokes `SetFactory.empty()` and returns the exact
       empty `Set<Updatable>` (`.ext (.updatablesSet [])`, no dropped bindings).
    4. `DesktopUiGraphImpl.getComposeLifeAppUi()` returns a non-null `ComposeLifeAppUi` constructed
       via `ComposeLifeAppUi$MetroFactory.newInstance` (for both `traceEnabled = false` and `true`).
    5. `DesktopUiGraphImpl.create(uiWithLoadedPreferencesGraphArguments)` returns a non-null
       `UiWithLoadedPreferencesGraphImpl` linked back to `uiGraph` and its arguments. -/
theorem desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs
    (tracerId appArgsId uiArgsId loadedPrefsArgsId : Nat) (traceEnabled : Bool) :
    let jhFac := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsFactoryImpl [])).2
    let jhApp := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    let jhUi :=
      let (appAddr, j1) := ({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [
        ("defaultComposeLifePreferencesProvider", .ext (.doubleCheckRef 2))])
      let (ctxAddr, j2) := j1.allocFast (.instance dmgClsTraceContext [
        ("tracer", .ext (.tracer tracerId)), ("category", .str "dev.zacsweers.metro"),
        ("graphName", .str "DesktopUiGraph"), ("graphPath", .str "DesktopApplicationGraph.DesktopUiGraph")])
      (j2.allocFast (.instance dmgClsUiGraphImpl [
        ("desktopApplicationGraphImpl", .heapRef appAddr),
        ("uiGraphArgumentsInstance", .ext (.uiGraphArgs uiArgsId)),
        ("metroTraceContext", .heapRef ctxAddr)])).2
    (∃ stFac,
      Jvm.runJvmRes dmgHooks 30 DesktopApplicationGraph_Factory_Impl_create_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId))] jhFac) =
        some (.heapRef 1, stFac) ∧
      stFac.heap.lastAppGraphInit3 = some (1, .tracer tracerId, .appArgs appArgsId)) ∧
    (∃ stInit1,
      Jvm.runJvmRes dmgHooks 15 DesktopApplicationGraph_Impl_init_1_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId)), (3, .null)] jhApp) =
        some (.unit, stInit1) ∧
      stInit1.heap.lastAppGraphInit2 = some (0, .tracer tracerId, .appArgs appArgsId)) ∧
    (∃ stInit,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId))] jhApp) =
        some (.unit, stInit) ∧
      appGraphHasNoUiScopeLeak stInit.jvmHeap stInit.heap 0 = true) ∧
    (∃ stUiUpd,
      Jvm.runJvmRes dmgHooks 35 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getUiUpdatables_prog
        (dmgInit [(0, .heapRef 2)] jhUi) =
        some (.ext (.updatablesSet []), stUiUpd)) ∧
    (∃ stAppUi,
      Jvm.runJvmResWithHandlers dmgHooks
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_handlers
        (fun _ _ => none) 200
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getComposeLifeAppUi_prog
        (dmgInit [(0, .heapRef 2)] jhUi { traceEnabled := traceEnabled }) =
        some (.returned (.ext (.composeLifeAppUi 0 1)), stAppUi)) ∧
    (∃ stLoaded,
      Jvm.runJvmRes dmgHooks 35 DesktopApplicationGraph_Impl_DesktopUiGraphImpl_create_prog
        (dmgInit [(0, .heapRef 2), (1, .ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))] jhUi) =
        some (.heapRef 3, stLoaded) ∧
      stLoaded.jvmHeap.readField? (.heapRef 3) "desktopUiGraphImpl" = some (.heapRef 2) ∧
      stLoaded.jvmHeap.readField? (.heapRef 3) "uiWithLoadedPreferencesGraphArgumentsInstance" =
        some (.ext (.uiWithLoadedPrefsArgs loadedPrefsArgsId))) := by
  intro jhFac jhApp jhUi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · exact desktopApplicationGraph_init_no_ui_scope_leak tracerId appArgsId
  · jvm_prove
  · cases traceEnabled <;> jvm_prove
  · jvm_prove

/-- **Concrete Negative Witnesses for `appGraphHasNoUiScopeLeak`**:
    Proves that `appGraphHasNoUiScopeLeak` actively traverses `.doubleCheckRef`,
    `.tracedProviderRef`, `MetroFactory` dependency lists, `ProviderKt.providerOf`, and nested
    `.heapRef` objects rather than skipping them:
    1. Injecting a `DesktopUiGraphImpl` instance inside a `.doubleCheckRef` field (via
       `DoubleCheck -> TracedProvider -> providerOf(.heap uiAddr)`) makes
       `appGraphHasNoUiScopeLeak = false`.
    2. Injecting a `UiGraphArguments` (`.uiArgs`) inside a `TracedProvider`'s factory dependency
       list makes `appGraphHasNoUiScopeLeak = false`.
    3. Injecting a `UiWithLoadedPreferencesGraph` / `UiScope` provider inside a `.doubleCheckRef`
       field makes `appGraphHasNoUiScopeLeak = false`.
    4. Injecting a `DesktopUiGraphImpl` inside a nested `.heapRef` holder object's field makes
       `appGraphHasNoUiScopeLeak = false`. -/
theorem appGraphHasNoUiScopeLeak_rejects_injected_ui_leaks :
    -- 1. DesktopUiGraphImpl hidden behind DoubleCheck -> TracedProvider -> providerOf(.heap 1)
    (let jh :=
      let (_, j1) := ({} : Jvm.JvmHeap DmgExt).allocFast
        (.instance dmgClsAppGraphImpl [("leakedProvider", .ext (.doubleCheckRef 0))])
      (j1.allocFast (.instance dmgClsUiGraphImpl [])).2
     let hp : DmgHeap := {
       doubleChecks := [(0, "SomeAppBinding", none)]
       doubleCheckDelegates := [(0, .tracedProvider 0)]
       tracedProviders := [(0, "SomeAppBinding", .providerOf (.heap 1))]
     }
     appGraphHasNoUiScopeLeak jh hp 0 = false) ∧
    -- 2. UiGraphArguments hidden behind TracedProvider -> MetroFactory(deps := [.uiArgs 7])
    (let jh :=
      (({} : Jvm.JvmHeap DmgExt).allocFast
        (.instance dmgClsAppGraphImpl [("leakedTracedProvider", .ext (.tracedProviderRef 0))])).2
     let hp : DmgHeap := {
       tracedProviders := [(0, "AppService", .factory 0)]
       factories := [(0, "com/alexvanyo/composelife/AppService$MetroFactory", [.uiArgs 7])]
     }
     appGraphHasNoUiScopeLeak jh hp 0 = false) ∧
    -- 3. UiWithLoadedPreferencesGraph / UiScope binding wrapped in DoubleCheck
    (let jh :=
      (({} : Jvm.JvmHeap DmgExt).allocFast
        (.instance dmgClsAppGraphImpl [("loadedPrefsProvider", .ext (.doubleCheckRef 0))])).2
     let hp : DmgHeap := {
       doubleChecks := [(0, "UiWithLoadedPreferencesGraph", none)]
       doubleCheckDelegates := [(0, .tracedProvider 0)]
       tracedProviders := [(0, "UiWithLoadedPreferencesGraph", .providerOf .nullRef)]
     }
     appGraphHasNoUiScopeLeak jh hp 0 = false) ∧
    -- 4. DesktopUiGraphImpl hidden inside a nested .heapRef holder object
    (let jh :=
      let (_, j1) := ({} : Jvm.JvmHeap DmgExt).allocFast
        (.instance dmgClsAppGraphImpl [("holder", .heapRef 1)])
      let (_, j2) := j1.allocFast
        (.instance "com/alexvanyo/composelife/AppHolder" [("child", .heapRef 2)])
      (j2.allocFast (.instance dmgClsUiGraphImpl [])).2
     appGraphHasNoUiScopeLeak jh {} 0 = false) := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-! ### Universal Theorem 4 — Production-Only Wiring & Dispatcher Confinement -/

/-- **Theorem 4 (Production-only wiring & `DefaultComposeLifeDispatchers` confinement)**:
    Executing `DesktopApplicationGraph_Impl_init_prog` for any `tracerId` and `appArgsId`:
    1. Wires the exact 37 production Metro factories (`expectedDesktopProductionFactories`),
       including `DefaultComposeLifeDispatchers`, `DefaultComposeLifePreferences`,
       `OkioDiskPreferencesDataStore`, `DesktopComposeLifeDriver`,
       `PatternCollectionRepositoryImpl`, `FlatLeanHashLifeAlgorithm`, `HashLifeAlgorithm`,
       `LeanHashLifeAlgorithm`, `ClockBindings`, `LoggerBindings`, `FileSystemBindings`,
       `NetworkBindings`, `ImageLoaderBindings`, `RandomBindings`.
    2. **Zero `Test*` / `Fake*` bindings**: every wired factory class satisfies
       `isProductionFactoryClass cls = true` (starts with `"com/alexvanyo/composelife/"`,
       contains neither `"Test"` nor `"Fake"`).
    3. **Dispatcher confinement**: all 11 dispatcher-consuming production factories receive the
       **exact same** `defaultComposeLifeDispatchersProvider` `DoubleCheck` instance (`dcId 0`). -/
theorem desktopApplicationGraph_production_wiring_and_dispatcher_confinement
    (tracerId appArgsId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ stInit,
      Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
          (2, .ext (.appGraphArgs appArgsId))] jh0) =
        some (.unit, stInit) ∧
      stInit.heap.wiredFactoriesRev.reverse.map Prod.fst = expectedDesktopProductionFactories ∧
      stInit.heap.wiredFactoriesRev.reverse.length = 37 ∧
      stInit.heap.wiredFactoriesRev.reverse.all (fun p => isProductionFactoryClass p.1) = true ∧
      fieldDoubleCheckId? stInit.jvmHeap 0 "defaultComposeLifeDispatchersProvider" = some 0 ∧
      isDoubleCheckField stInit.jvmHeap 0 "defaultComposeLifeDispatchersProvider" = true ∧
      allDispatcherConsumersReceive stInit.heap.wiredFactoriesRev.reverse 0 = true := by
  intro jh0
  have hRun :
      ∃ stInit,
        Jvm.runJvmRes dmgHooks 650 DesktopApplicationGraph_Impl_init_prog
          (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
            (2, .ext (.appGraphArgs appArgsId))] jh0) =
          some (.unit, stInit) ∧
        stInit.heap.wiredFactoriesRev.reverse.map Prod.fst = expectedDesktopProductionFactories ∧
        fieldDoubleCheckId? stInit.jvmHeap 0 "defaultComposeLifeDispatchersProvider" = some 0 ∧
        isDoubleCheckField stInit.jvmHeap 0 "defaultComposeLifeDispatchersProvider" = true ∧
        allDispatcherConsumersReceive stInit.heap.wiredFactoriesRev.reverse 0 = true := by
    jvm_prove
  obtain ⟨stInit, hExec, hFacs, hDispId, hDispDc, hDispAll⟩ := hRun
  have hLen : stInit.heap.wiredFactoriesRev.reverse.length = 37 := by
    have h := congrArg List.length hFacs
    simpa [expectedDesktopProductionFactories] using h
  have hProd : stInit.heap.wiredFactoriesRev.reverse.all (fun p => isProductionFactoryClass p.1) = true := by
    have h := congrArg (fun xs => xs.all isProductionFactoryClass) hFacs
    simpa [List.all_map, Function.comp] using h.trans expectedDesktopProductionFactories_all_production
  exact ⟨stInit, hExec, hFacs, hLen, hProd, hDispId, hDispDc, hDispAll⟩

/-! ### Complete Method-Level Coverage for All Remaining Lifted Metro DI Graph Methods -/

/-- `DesktopApplicationGraph$Factory$Impl.<init>()` calls `Object.<init>()` and returns. -/
theorem desktopAppGraph_Factory_Impl_init_equiv :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsFactoryImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 10 DesktopApplicationGraph_Factory_Impl_init_prog
        (dmgInit [(0, .heapRef 0)] jh0) = some (.unit, endSt) := by
  jvm_prove

/-- `DesktopApplicationGraph$Factory$Impl.<clinit>()` constructs the singleton `INSTANCE` and
    stores it in static field `DesktopApplicationGraph$Factory$Impl.INSTANCE`. -/
theorem desktopAppGraph_Factory_Impl_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 15 DesktopApplicationGraph_Factory_Impl_clinit_prog
        (dmgInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? dmgClsFactoryImpl "INSTANCE" = some (.heapRef 0) := by
  jvm_prove

/-- `DesktopApplicationGraph$Impl.<clinit>()` initializes `$stable = 8`. -/
theorem desktopAppGraph_Impl_clinit_equiv :
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 10 DesktopApplicationGraph_Impl_clinit_prog
        (dmgInit []) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? dmgClsAppGraphImpl "$stable" = some (.i32 8) := by
  jvm_prove

/-- `DesktopApplicationGraph$Impl.closeDriver(Lazy)` delegates to
    `DesktopApplicationGraph.closeDriver(Lazy)`. -/
theorem desktopAppGraph_Impl_closeDriver_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 10 DesktopApplicationGraph_Impl_closeDriver_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.closedDriversRev = [dcId] := by
  jvm_prove

/-- `DesktopApplicationGraph$Impl.shutdownImageLoader(Lazy)` delegates to
    `DesktopApplicationGraph.shutdownImageLoader(Lazy)`. -/
theorem desktopAppGraph_Impl_shutdownImageLoader_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 10 DesktopApplicationGraph_Impl_shutdownImageLoader_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.shutdownImageLoadersRev = [dcId] := by
  jvm_prove

/-- `DesktopApplicationGraph$Impl.closeHttpClient(Lazy)` delegates to
    `DesktopApplicationGraph.closeHttpClient(Lazy)`. -/
theorem desktopAppGraph_Impl_closeHttpClient_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 10 DesktopApplicationGraph_Impl_closeHttpClient_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.closedHttpClientsRev = [dcId] := by
  jvm_prove

/-- `DesktopApplicationGraph$DefaultImpls.closeDriver` validates `composeLifeDriver` non-null and
    delegates to `DesktopApplicationGraph.access$closeDriver$jd`. -/
theorem desktopAppGraph_DefaultImpls_closeDriver_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 15 DesktopApplicationGraph_DefaultImpls_closeDriver_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.closedDriversRev = [dcId] := by
  jvm_prove

/-- `DesktopApplicationGraph$DefaultImpls.shutdownImageLoader` validates `imageLoader` non-null and
    delegates to `DesktopApplicationGraph.access$shutdownImageLoader$jd`. -/
theorem desktopAppGraph_DefaultImpls_shutdownImageLoader_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 15 DesktopApplicationGraph_DefaultImpls_shutdownImageLoader_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.shutdownImageLoadersRev = [dcId] := by
  jvm_prove

/-- `DesktopApplicationGraph$DefaultImpls.closeHttpClient` validates `httpClient` non-null and
    delegates to `DesktopApplicationGraph.access$closeHttpClient$jd`. -/
theorem desktopAppGraph_DefaultImpls_closeHttpClient_equiv (dcId : Nat) :
    let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast (.instance dmgClsAppGraphImpl [])).2
    ∃ endSt,
      Jvm.runJvmRes dmgHooks 15 DesktopApplicationGraph_DefaultImpls_closeHttpClient_prog
        (dmgInit [(0, .heapRef 0), (1, .ext (.lazyWrapper dcId))] jh0) =
        some (.unit, endSt) ∧
      endSt.heap.closedHttpClientsRev = [dcId] := by
  jvm_prove

/-- Kotlin synthetic `$annotations` marker methods on `DesktopApplicationGraph$DefaultImpls`,
    `DesktopApplicationGraph$Impl`, `DesktopUiGraphImpl`, and `DesktopUiGraph$DefaultImpls` are
    pure no-op returns. -/
theorem desktopMetroDiGraphs_annotations_markers_equiv :
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_DefaultImpls_getAppUpdatables_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_Impl_getAppUpdatables_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_Impl_getProvidesDiskCacheShutdownIntoUpdatableProvider_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_Impl_getProvidesCellsFetcherFactoryIntoFetcherFactoriesProvider_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_Impl_getProvidesCellsKeyerIntoKeyersProvider_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopApplicationGraph_Impl_DesktopUiGraphImpl_getUiUpdatables_annotations_prog
        (dmgInit []) = some (.unit, s)) ∧
    (∃ s, Jvm.runJvmRes dmgHooks 5
        DesktopUiGraph_DefaultImpls_getUiUpdatables_annotations_prog
        (dmgInit []) = some (.unit, s)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end DesktopApp.KotlinJvmVerification

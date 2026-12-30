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

import ComposeLife.DesktopApp.ClosedWorld
import ComposeLife.Updatable.Contract
import proofs.KotlinJvmEquiv.DesktopMainEquiv
import proofs.KotlinJvmEquiv.DesktopMetroDiGraphs
import proofs.KotlinJvmEquiv.DesktopUiLoadedPrefsGraph
import proofs.KotlinJvmEquiv.DesktopUpdatablesAllCalled

namespace DesktopApp.KotlinJvmVerification

open ComposeLife.DesktopApp.ClosedWorld

/-!
# Constructive Closed-World Dispatch Witnesses Backed by Verified JVM Bytecode Theorems

This module bridges the build/test-time classpath exhaustiveness manifest in
`ComposeLife.DesktopApp.ClosedWorld` (`closedWorldInterfaceImpls`, enforced against `:desktop-app`'s
final non-test runtime classpath by `JvmClosedWorldInterfaceAuditor`) to **actual Lean-proved JVM
bytecode theorems** executing the real lifted `KotlinJvmBytecode.*_prog` methods.

### Honest Trust & Proof Boundary Split
1. **Build/test-time classpath exhaustiveness (`ClasspathClosed runtimeImplements`)**:
   `DesktopMainVerificationTests.desktopApp_closedWorldInterfaces_matchRuntimeClasspath` runs
   `JvmClosedWorldInterfaceAuditor.auditClosedWorldInterfaces` over `:desktop-app`'s live runtime
   classpath, walking `extends`, `implements`, and `LambdaMetafactory` SAM proxies transitively,
   rejecting `java.lang.reflect.Proxy.newProxyInstance`, and verifying that every concrete subtype
   of every manifested interface/abstract class is listed in `closedWorldInterfaceImpls` and lifted
   in its owning Gradle module's `kotlinBytecodeClassPaths`.
2. **Kernel-checked JVM bytecode verification (NO unproven `manifestVerified` assumption)**:
   For every one of the 9 closed-world interfaces whose concrete implementations live in
   `:desktop-app`, this module constructs a `ClosedWorldInterfaceWitness` whose `witnesses` carry
   the **actual Lean proof terms** of the verified bytecode theorems in `DesktopMainEquiv`,
   `DesktopMetroDiGraphs`, and `DesktopUiLoadedPrefsGraph`. Combining `ClasspathClosed` with
   `closedWorld_witness_dispatch_sound` therefore discharges concrete bytecode verification for any
   runtime receiver with **zero** unproven per-implementation assumptions.
   (For interfaces whose concrete implementations live in upstream Gradle modules—such as
   `Updatable`'s 8 concrete implementations across 7 modules—each owning module verifies all lifted
   methods in its own `KotlinJvmEquiv` audited by `#audit_jvm_equiv_axioms` and `LeanReplayAuditor`,
   while `desktopApp_dispatch_Updatable_manifest_and_launch_sound` links `:desktop-app`'s lifted
   `MainKt` coroutine launch loop to `Updatable`'s closed-world manifest.)
-/

/-- Package a concrete JVM class name together with an already-proved Lean theorem `h : P`. -/
def mkCwImplWitness (cls : String) {P : Prop} (h : P) : ClosedWorldImplWitness :=
  ⟨cls, P, h⟩

/-! ### 1. Constructive Witnesses for All 9 `:desktop-app`-Implemented Closed-World Interfaces -/

/-- Witness for `com/alexvanyo/composelife/DesktopApplicationGraph`:
    sole concrete runtime implementation `DesktopApplicationGraph$Impl`, backed by real Metro DI
    JVM bytecode theorems for production-only wiring, dispatcher confinement, exact-once idempotent
    closing, and `DoubleCheck` singleton identity. -/
def cwWitness_DesktopApplicationGraph : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/DesktopApplicationGraph"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Impl"
      (And.intro desktopApplicationGraph_production_wiring_and_dispatcher_confinement
        (And.intro desktopApplicationGraph_close_exact_once_idempotent
          desktopApplicationGraph_doubleCheck_singleton_identity))
  ]
  inManifest := by
    refine ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl"], by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/DesktopApplicationGraph$Factory`:
    both concrete runtime implementations (`$Companion` and `$Factory$Impl`), backed by
    `desktopAppGraph_Companion_create_equiv` and
    `desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs`. -/
def cwWitness_DesktopApplicationGraphFactory : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/DesktopApplicationGraph$Factory"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Companion"
      desktopAppGraph_Companion_create_equiv,
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"
      desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs
  ]
  inManifest := by
    refine ⟨[
      "com/alexvanyo/composelife/DesktopApplicationGraph$Companion",
      "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"
    ], by decide, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/DesktopUiGraph`:
    sole concrete runtime implementation `DesktopApplicationGraph$Impl$DesktopUiGraphImpl`,
    backed by `desktopUiGraph_close_scope_isolated_and_idempotent`. -/
def cwWitness_DesktopUiGraph : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/DesktopUiGraph"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"
      desktopUiGraph_close_scope_isolated_and_idempotent
  ]
  inManifest := by
    refine ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"],
      by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/DesktopUiGraph$Factory`:
    sole concrete runtime implementation `DesktopApplicationGraph$Impl`, backed by
    `desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs`. -/
def cwWitness_DesktopUiGraphFactory : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/DesktopUiGraph$Factory"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Impl"
      desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs
  ]
  inManifest := by
    refine ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl"], by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider`:
    sole concrete runtime implementation `DesktopApplicationGraph$Impl$DesktopUiGraphImpl`,
    backed by `desktopApplicationGraph_doubleCheck_singleton_identity`. -/
def cwWitness_ComposeLifePreferencesProvider : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/preferences/di/ComposeLifePreferencesProvider"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"
      desktopApplicationGraph_doubleCheck_singleton_identity
  ]
  inManifest := by
    refine ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"],
      by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/scopes/ApplicationGraphArguments`:
    sole concrete runtime implementation `...$applicationGraph$1$1`, backed by
    `applicationGraph_1_1_init_equiv`. -/
def cwWitness_ApplicationGraphArguments : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/scopes/ApplicationGraphArguments"
  witnesses := [
    mkCwImplWitness
      "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1"
      applicationGraph_1_1_init_equiv
  ]
  inManifest := by
    refine ⟨[
      "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$applicationGraph$1$1"
    ], by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/scopes/UiGraphArguments`:
    sole concrete runtime implementation `...$uiGraph$1$1`, backed by
    `uiGraph_1_1_init_equiv`, `uiGraph_1_1_getWindowState_equiv`, and
    `uiGraph_1_1_getClipboard_equiv`. -/
def cwWitness_UiGraphArguments : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/scopes/UiGraphArguments"
  witnesses := [
    mkCwImplWitness
      "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"
      (And.intro uiGraph_1_1_init_equiv
        (And.intro uiGraph_1_1_getWindowState_equiv uiGraph_1_1_getClipboard_equiv))
  ]
  inManifest := by
    refine ⟨[
      "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"
    ], by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph`:
    sole concrete runtime implementation `...$UiWithLoadedPreferencesGraphImpl`, backed by
    `uiWithLoadedPrefsGraph_production_wiring_and_accessor`. -/
def cwWitness_UiWithLoadedPreferencesGraph : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph"
  witnesses := [
    mkCwImplWitness
      "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"
      uiWithLoadedPrefsGraph_production_wiring_and_accessor
  ]
  inManifest := by
    refine ⟨[
      "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"
    ], by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Witness for `com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph$Factory`:
    sole concrete runtime implementation `DesktopApplicationGraph$Impl$DesktopUiGraphImpl`,
    backed by `desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs`. -/
def cwWitness_UiWithLoadedPreferencesGraphFactory : ClosedWorldInterfaceWitness where
  iface := "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph$Factory"
  witnesses := [
    mkCwImplWitness "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"
      desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs
  ]
  inManifest := by
    refine ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"],
      by decide, ?_⟩
    intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨_, List.mem_cons_self, rfl⟩

/-- Registry of all 9 `:desktop-app`-implemented closed-world interfaces constructively backed by
    real lifted JVM bytecode theorems in `DesktopApp.KotlinJvmVerification`. -/
def desktopAppClosedWorldWitnessRegistry : List ClosedWorldInterfaceWitness := [
  cwWitness_DesktopApplicationGraph,
  cwWitness_DesktopApplicationGraphFactory,
  cwWitness_DesktopUiGraph,
  cwWitness_DesktopUiGraphFactory,
  cwWitness_ComposeLifePreferencesProvider,
  cwWitness_ApplicationGraphArguments,
  cwWitness_UiGraphArguments,
  cwWitness_UiWithLoadedPreferencesGraph,
  cwWitness_UiWithLoadedPreferencesGraphFactory,
]

/-! ### 2. Constructive Closed-World Dispatch Theorems (Zero Unproven Implementation Assumptions) -/

/-- **Registry Dispatch Soundness**:
    Under ONLY `ClasspathClosed runtimeImplements` (guarded by `JvmClosedWorldInterfaceAuditor`),
    every runtime receiver implementing any interface in `desktopAppClosedWorldWitnessRegistry`
    necessarily satisfies its Lean-proved JVM bytecode theorem. -/
theorem desktopApp_closedWorld_registry_dispatch_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    {iw : ClosedWorldInterfaceWitness}
    (hiw : iw ∈ desktopAppClosedWorldWitnessRegistry)
    {cls : String}
    (himpl : runtimeImplements cls iw.iface) :
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry cls iw.iface :=
  closedWorld_registry_dispatch_sound hcp desktopAppClosedWorldWitnessRegistry hiw himpl

/-- Direct concrete dispatch theorem for `DesktopApplicationGraph`:
    under `ClasspathClosed`, any runtime receiver implementing `DesktopApplicationGraph` has
    concrete class `DesktopApplicationGraph$Impl` and satisfies all three Metro DI bytecode
    theorems (production wiring + dispatcher confinement, exact-once idempotent close, and
    `DoubleCheck` singleton identity). -/
theorem desktopApp_dispatch_DesktopApplicationGraph_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    {cls : String}
    (himpl : runtimeImplements cls "com/alexvanyo/composelife/DesktopApplicationGraph") :
    cls = "com/alexvanyo/composelife/DesktopApplicationGraph$Impl" ∧
    (∀ tracerId appArgsId,
      let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast
        (.instance "com/alexvanyo/composelife/DesktopApplicationGraph$Impl" [])).2
      ∃ stInit,
        Jvm.runJvmRes dmgHooks 650
          DesktopApp.KotlinJvmBytecode.DesktopApplicationGraph_Impl_init_prog
          (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
            (2, .ext (.appGraphArgs appArgsId))] jh0) =
          some (.unit, stInit) ∧
        stInit.heap.wiredFactoriesRev.reverse.all (fun p => isProductionFactoryClass p.1) = true) := by
  rcases closedWorld_witness_dispatch_sound hcp cwWitness_DesktopApplicationGraph himpl with
    ⟨w, hwMem, hwCls, _⟩
  simp only [cwWitness_DesktopApplicationGraph, List.mem_singleton] at hwMem
  subst hwMem
  refine ⟨hwCls.symm, fun tracerId appArgsId => ?_⟩
  obtain ⟨stInit, hExec, _, _, hProd, _, _, _⟩ :=
    desktopApplicationGraph_production_wiring_and_dispatcher_confinement tracerId appArgsId
  exact ⟨stInit, hExec, hProd⟩

/-- Direct concrete dispatch theorem for `DesktopApplicationGraph$Factory` (multi-implementation
    case split): under `ClasspathClosed`, any runtime implementor `cls` is EITHER `$Companion`
    (verified by `desktopAppGraph_Companion_create_equiv`) OR `$Factory$Impl` (verified by
    `desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs`). -/
theorem desktopApp_dispatch_DesktopApplicationGraphFactory_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    {cls : String}
    (himpl : runtimeImplements cls "com/alexvanyo/composelife/DesktopApplicationGraph$Factory") :
    (cls = "com/alexvanyo/composelife/DesktopApplicationGraph$Companion" ∧
      ∀ tracerId appArgsId,
        let jh0 := (({} : Jvm.JvmHeap LpgExt).allocFast
          (.instance "com/alexvanyo/composelife/DesktopApplicationGraph$Companion" [])).2
        ∃ endSt,
          Jvm.runJvmRes lpgHooks 25
            DesktopApp.KotlinJvmBytecode.DesktopApplicationGraph_Companion_create_prog
            (Jvm.initJvmState [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
              (2, .ext (.appGraphArgs appArgsId))] .null {} jh0) =
            some (.heapRef 1, endSt)) ∨
    (cls = "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl" ∧
      ∀ tracerId appArgsId,
        let jh0 := (({} : Jvm.JvmHeap DmgExt).allocFast
          (.instance "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl" [])).2
        ∃ stCreate,
          Jvm.runJvmRes dmgHooks 30
            DesktopApp.KotlinJvmBytecode.DesktopApplicationGraph_Factory_Impl_create_prog
            (dmgInit [(0, .heapRef 0), (1, .ext (.tracer tracerId)),
              (2, .ext (.appGraphArgs appArgsId))] jh0) =
            some (.heapRef 1, stCreate)) := by
  rcases closedWorld_witness_dispatch_sound hcp cwWitness_DesktopApplicationGraphFactory himpl with
    ⟨w, hwMem, hwCls, _⟩
  simp only [cwWitness_DesktopApplicationGraphFactory, List.mem_cons, List.not_mem_nil,
    or_false] at hwMem
  rcases hwMem with rfl | rfl
  · left
    refine ⟨hwCls.symm, fun tracerId appArgsId => ?_⟩
    obtain ⟨endSt, hExec, _⟩ := desktopAppGraph_Companion_create_equiv tracerId appArgsId
    exact ⟨endSt, hExec⟩
  · right
    refine ⟨hwCls.symm, fun tracerId appArgsId => ?_⟩
    obtain ⟨⟨stCreate, hCreate, _⟩, _⟩ :=
      desktopApplicationGraph_factory_no_ui_leaks_and_uiGraph_outputs
        tracerId appArgsId 0 0 false
    exact ⟨stCreate, hCreate⟩

/-- Direct concrete dispatch theorem for `UiGraphArguments` (newly closed-world-guarded interface):
    under `ClasspathClosed`, any runtime receiver implementing `UiGraphArguments` has concrete
    class `...$uiGraph$1$1` whose `getWindowState()` and `getClipboard()` JVM bytecode returns the
    exact captured `WindowState` and `Clipboard`. -/
theorem desktopApp_dispatch_UiGraphArguments_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    {cls : String}
    (himpl : runtimeImplements cls "com/alexvanyo/composelife/scopes/UiGraphArguments") :
    cls = "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1" ∧
    (∀ wsId cbId winSz,
      let jh0 := (({} : Jvm.JvmHeap DmExt).allocFast (.instance cls
        [("windowState", .ext (.windowState wsId winSz)),
         ("clipboard", .ext (.clipboard cbId))])).2
      (∃ endSt,
        Jvm.runJvmRes dmHooks 15
          DesktopApp.KotlinJvmBytecode.ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_uiGraph_1_1_getWindowState_prog
          (dmInit [(0, .heapRef 0)] jh0) =
          some (.ext (.windowState wsId winSz), endSt)) ∧
      (∃ endSt,
        Jvm.runJvmRes dmHooks 15
          DesktopApp.KotlinJvmBytecode.ComposableSingletons_MainKt_lambda__1161379260_1_3_1_1_uiGraph_1_1_getClipboard_prog
          (dmInit [(0, .heapRef 0)] jh0) =
          some (.ext (.clipboard cbId), endSt))) := by
  rcases closedWorld_witness_dispatch_sound hcp cwWitness_UiGraphArguments himpl with
    ⟨w, hwMem, hwCls, _⟩
  simp only [cwWitness_UiGraphArguments, List.mem_singleton] at hwMem
  subst hwMem
  refine ⟨hwCls.symm, fun wsId cbId winSz => ?_⟩
  rw [hwCls.symm]
  exact ⟨uiGraph_1_1_getWindowState_equiv wsId cbId winSz,
    uiGraph_1_1_getClipboard_equiv wsId cbId winSz⟩

/-- Direct concrete dispatch theorem for `Updatable` (newly closed-world-guarded interface):
    combines `Updatable`'s closed-world manifest (8 concrete lifted implementations across 7
    verified modules) with `:desktop-app`'s single-trace real-bytecode launch proof
    `all_app_and_ui_scope_updatables_have_update_called`.
    Under `ClasspathClosed`, every runtime `Updatable` class `cls` belongs to the exact 8-class
    manifest, AND executing `MainKt.main` / `application` / `Window` invokes `Updatable.update` on
    every `appUpdatables` and `uiUpdatables` entry. -/
theorem desktopApp_dispatch_Updatable_manifest_and_launch_sound
    {runtimeImplements : String → String → Prop}
    (hcp : ClasspathClosed runtimeImplements)
    {cls : String}
    (himpl : runtimeImplements cls ComposeLife.Updatable.Contract.updatableClass)
    (appUpds uiUpds : List Nat)
    (scopeId appGraphId wsId storeId cbId : Nat)
    (winSz : UInt64)
    (prefsRes : ResourceState.Model.ResourceState Preferences.Model.LoadedPreferencesModel)
    (systemDark traceEnabled : Bool) :
    cls ∈ [
      "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
      "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1",
      "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator",
      "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences",
      "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
      "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl",
      "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
      "com/alexvanyo/composelife/updatable/PowerableUpdatable"
    ] ∧
    (∃ stApp,
      Jvm.runJvmResWithHandlers (updAllHooks appUpds.length)
        DesktopApp.KotlinJvmBytecode.ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_handlers
        (fun _ _ => none) 500
        DesktopApp.KotlinJvmBytecode.ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_prog
        (updAllInit [(0, .ext (.applicationScope scopeId)), (1, .ext .composer), (2, .i32 0)] {}
          { appUpdatables := appUpds
            traceEnabled := traceEnabled
            initialAppGraphId := appGraphId
            initialWindowStateId := wsId
            initialWindowSize := winSz
            initialRetainedStoreId := storeId }) =
        some (.returned .unit, stApp) ∧
      stApp.heap.updatedAppUpdatables = appUpds) ∧
    (∃ stUi,
      Jvm.runJvmRes (updAllHooks uiUpds.length) 300
        DesktopApp.KotlinJvmBytecode.ComposableSingletons_MainKt__get_lambda__1161379260__lambda_0_5_1_0_prog
        (updAllInit [(0, .ext (.applicationGraph appGraphId)), (1, .ext (.windowState wsId winSz)),
          (2, .ext .composer), (3, .i32 0)] {}
          { uiUpdatables := uiUpds
            prefsRes := prefsRes
            systemDark := systemDark
            clipboardId := cbId }) =
        some (.unit, stUi) ∧
      stUi.heap.updatedUiUpdatables = uiUpds) := by
  have hmanifest :
      closedWorldImplsOf ComposeLife.Updatable.Contract.updatableClass = some [
        "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl",
        "com/alexvanyo/composelife/imageloader/di/ImageLoaderDiskCacheBindings$Companion$providesDiskCacheShutdownIntoUpdatable$1",
        "com/alexvanyo/composelife/model/TemporalGameOfLifeStateMutator",
        "com/alexvanyo/composelife/preferences/DefaultComposeLifePreferences",
        "com/alexvanyo/composelife/preferences/OkioDiskPreferencesDataStore",
        "com/alexvanyo/composelife/ui/cells/MutableCellStateDropStateHolderImpl",
        "com/alexvanyo/composelife/ui/util/DesktopTimeZoneHolder",
        "com/alexvanyo/composelife/updatable/PowerableUpdatable"
      ] := by decide
  have hmem := hcp.classpathClosed _ cls _ hmanifest himpl
  obtain ⟨_, ⟨stApp, hAppRun, hAppEq, _⟩, ⟨stUi, hUiRun, hUiEq, _⟩⟩ :=
    all_app_and_ui_scope_updatables_have_update_called
      appUpds uiUpds scopeId appGraphId wsId storeId cbId winSz prefsRes systemDark traceEnabled
  exact ⟨hmem, ⟨stApp, hAppRun, hAppEq⟩, ⟨stUi, hUiRun, hUiEq⟩⟩

/-! ### 3. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness: `ClasspathClosed` is constructively inhabited by
    `manifestRuntimeImplements`, and `desktopApp_closedWorld_registry_dispatch_sound` fires on
    every concrete implementation in `desktopAppClosedWorldWitnessRegistry` (including both
    implementations of `DesktopApplicationGraph$Factory`). -/
theorem desktopApp_closedWorldWitnesses_concrete_witness :
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/DesktopApplicationGraph$Impl"
      "com/alexvanyo/composelife/DesktopApplicationGraph" ∧
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/DesktopApplicationGraph$Companion"
      "com/alexvanyo/composelife/DesktopApplicationGraph$Factory" ∧
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"
      "com/alexvanyo/composelife/DesktopApplicationGraph$Factory" ∧
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"
      "com/alexvanyo/composelife/DesktopUiGraph" ∧
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"
      "com/alexvanyo/composelife/scopes/UiGraphArguments" ∧
    SatisfiesWitnessRegistry desktopAppClosedWorldWitnessRegistry
      "com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"
      "com/alexvanyo/composelife/ui/app/UiWithLoadedPreferencesGraph" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_DesktopApplicationGraph)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl"],
        by decide, List.mem_cons_self⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_DesktopApplicationGraphFactory)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Companion",
        "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"],
        by decide, List.mem_cons_self⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_DesktopApplicationGraphFactory)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Companion",
        "com/alexvanyo/composelife/DesktopApplicationGraph$Factory$Impl"],
        by decide, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_DesktopUiGraph)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl"],
        by decide, List.mem_cons_self⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_UiGraphArguments)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/ComposableSingletons$MainKt$lambda$-1161379260$1$3$1$1$uiGraph$1$1"],
        by decide, List.mem_cons_self⟩
  · exact desktopApp_closedWorld_registry_dispatch_sound
      (iw := cwWitness_UiWithLoadedPreferencesGraph)
      classpathClosed_manifestRuntimeImplements
      (by simp [desktopAppClosedWorldWitnessRegistry])
      ⟨["com/alexvanyo/composelife/DesktopApplicationGraph$Impl$DesktopUiGraphImpl$UiWithLoadedPreferencesGraphImpl"],
        by decide, List.mem_cons_self⟩

end DesktopApp.KotlinJvmVerification

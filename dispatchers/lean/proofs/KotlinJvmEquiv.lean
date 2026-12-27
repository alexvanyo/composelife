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
import ComposeLife.Dispatchers.Contract
import KotlinJvmBytecode

/-!
# Root JVM Bytecode Equivalence Audit for `:dispatchers`

Verifies all 7 `:dispatchers` desktop JVM `.class` files (23 methods, 121 JVM instructions):
- `ComposeLifeDispatchers` (interface)
- `DefaultComposeLifeDispatchers` (`<init>`, `getDefault`, `getMain`, `getMainImmediate`,
  `getUnconfined`, `getIO`, `IOWithLimitedParallelism`, `getCellTicker`)
- `DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15` & `$DefaultImpls`
- `DefaultComposeLifeDispatchers$MetroFactory` & `$Companion`
- `metro.hints.ComAlexvanyoComposelifeDispatchersDefaultComposeLifeDispatchersDev_zacsweers_metro_AppScopeKt`
and discharges `ComposeLife.Dispatchers.Contract.DispatchersCalleeContract`.
-/

namespace Dispatchers.KotlinJvmVerification
open Dispatchers.JvmVerification
open Dispatchers.KotlinJvmBytecode
open ComposeLife.Dispatchers.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero dispatchersBaseHooks := ⟨rfl⟩

/-- Layer-1 intra-module `invokespecial` dispatcher delegating primary `<init>()V` constructors
to their real lifted bytecode. -/
def dispatchersLayer1StepInvokeSpecial (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dispatchersBaseHooks 40 DefaultComposeLifeDispatchers_init_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_MetroFactory_init_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_MetroFactory_Companion_init_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => dispatchersStepInvokeSpecial st cls method desc

def dispatchersLayer1Hooks : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersBaseHooks with
    stepInvokeSpecial := dispatchersLayer1StepInvokeSpecial }

/-- Layer-2 intra-module `invokespecial` dispatcher delegating synthetic `(DefaultConstructorMarker)V`
constructors to their real lifted bytecode. -/
def dispatchersLayer2StepInvokeSpecial (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes dispatchersLayer1Hooks 15 DefaultComposeLifeDispatchers_MetroFactory_init_1_prog
          (initDispatchersJvmState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => dispatchersLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", marker :: self :: rest =>
      match Jvm.runJvmRes dispatchersLayer1Hooks 15 DefaultComposeLifeDispatchers_MetroFactory_Companion_init_1_prog
          (initDispatchersJvmState [(0, self), (1, marker)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => dispatchersLayer1StepInvokeSpecial st cls method desc
  | _ => dispatchersLayer1StepInvokeSpecial st cls method desc

def dispatchersLayer2Hooks : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersLayer1Hooks with
    stepInvokeSpecial := dispatchersLayer2StepInvokeSpecial }

/-- Layer-3 intra-module `invokevirtual` dispatcher delegating `MetroFactory$Companion.create` and
`MetroFactory$Companion.newInstance` to their real lifted bytecode. -/
def dispatchersLayer3StepInvokeVirtual (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "()Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory;",
        self :: rest =>
      match Jvm.runJvmRes dispatchersLayer2Hooks 20
          DefaultComposeLifeDispatchers_MetroFactory_Companion_create_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "()Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes dispatchersLayer2Hooks 45
          DefaultComposeLifeDispatchers_MetroFactory_Companion_newInstance_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dispatchersStepInvokeVirtual st cls method desc

def dispatchersLayer3Hooks : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersLayer2Hooks with
    stepInvokeVirtual := dispatchersLayer3StepInvokeVirtual }

/-- Full intra-module dispatch hooks delegating bridge `MetroFactory.invoke()Ljava/lang/Object;`
to the real lifted `MetroFactory.invoke()LDefaultComposeLifeDispatchers;` bytecode. -/
def dispatchersDispatchStepInvokeVirtual (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers;",
        self :: rest =>
      match Jvm.runJvmRes dispatchersLayer3Hooks 20 DefaultComposeLifeDispatchers_MetroFactory_invoke_prog
          (initDispatchersJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dispatchersLayer3StepInvokeVirtual st cls method desc

def dispatchersDispatchHooks : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersLayer3Hooks with
    stepInvokeVirtual := dispatchersDispatchStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero dispatchersLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero dispatchersLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero dispatchersLayer3Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero dispatchersDispatchHooks := ⟨rfl⟩

/-- Forwarding bridge hooks for verifying that `access$bindsAsComposeLifeDispatchers$jd` and
`DefaultImpls.bindsAsComposeLifeDispatchers` faithfully forward `(this, instance)` and return
the delegated binding result. -/
def dispatchersBridgeStepInvokeSpecial (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15" =>
    match method, desc, st.stack with
    | "bindsAsComposeLifeDispatchers",
        "(Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        inst :: _recv :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := inst :: rest })
    | _, _, _ => .inr none
  | _ => dispatchersStepInvokeSpecial st cls method desc

def dispatchersBridgeHooks0 : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersBaseHooks with
    stepInvokeSpecial := dispatchersBridgeStepInvokeSpecial }

def dispatchersBridgeStepInvokeStatic (st : DispatchersState) (cls method desc : String) :
    Sum (Option DispatchersState) (Option DispatchersVal) :=
  match cls with
  | "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15" =>
    match method, desc, st.stack with
    | "access$bindsAsComposeLifeDispatchers$jd",
        "(Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15;Lcom/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers;)Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;",
        inst :: recv :: rest =>
      match Jvm.runJvmRes dispatchersBridgeHooks0 10
          DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsComposeLifeDispatchers_jd_prog
          (initDispatchersJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dispatchersStepInvokeStatic st cls method desc

def dispatchersBridgeHooks : Jvm.JvmHooks DispatchersExt DispatchersHeap :=
  { dispatchersBridgeHooks0 with
    stepInvokeStatic := dispatchersBridgeStepInvokeStatic }

local instance : Jvm.HasDefaultIsZero dispatchersBridgeHooks0 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero dispatchersBridgeHooks := ⟨rfl⟩

/-- Executes the lifted `MetroContribution.bindsAsComposeLifeDispatchers` bytecode when invoked
via `invokespecial` from `access$bindsAsComposeLifeDispatchers$jd`, propagating the thrown
`IllegalStateException("Never called")`. -/
def dispatchersThrowOnBindsAsSpecial : Jvm.JvmThrowHook DispatchersExt DispatchersHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokespecial
        "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15"
        "bindsAsComposeLifeDispatchers" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers dispatchersBaseHooks [] (fun _ _ => none) 20
          DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsComposeLifeDispatchers_prog
          (initDispatchersJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-- Executes the lifted `access$bindsAsComposeLifeDispatchers$jd` bytecode when invoked via
`invokestatic` from `DefaultImpls.bindsAsComposeLifeDispatchers`, propagating the thrown
`IllegalStateException("Never called")`. -/
def dispatchersThrowOnBindsAsAccessStatic : Jvm.JvmThrowHook DispatchersExt DispatchersHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokestatic
        "com/alexvanyo/composelife/dispatchers/DefaultComposeLifeDispatchers$MetroContributionToDevzacsweersmetroappScopeocf15"
        "access$bindsAsComposeLifeDispatchers$jd" _,
        inst :: recv :: _ =>
      match Jvm.runJvmResWithHandlers dispatchersBaseHooks [] dispatchersThrowOnBindsAsSpecial 15
          DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsComposeLifeDispatchers_jd_prog
          (initDispatchersJvmState [(0, recv), (1, inst)] st.heap st.jvmHeap) with
      | some (.thrown exVal, endSt) => some (exVal, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

/-- Canonical heap containing an initialized `DefaultComposeLifeDispatchers` instance at addr 0. -/
def mkInitializedDispatchersHeap : Jvm.JvmHeap DispatchersExt :=
  let jh0 : Jvm.JvmHeap DispatchersExt := {}
  (jh0.allocFast (.instance clsDefaultComposeLifeDispatchers
    [("Default", .ext (.dispatcher .default)),
     ("Main", .ext (.dispatcher .main)),
     ("MainImmediate", .ext (.dispatcher .mainImmediate)),
     ("Unconfined", .ext (.dispatcher .unconfined)),
     ("IO", .ext (.dispatcher .io)),
     ("CellTicker", .ext (.dispatcher .empty))])).2

/-- Canonical heap containing `MetroFactory.Companion` initialized at addr 0. -/
def mkInitializedFactoryCompanionHeap : Jvm.JvmHeap DispatchersExt :=
  let jh0 : Jvm.JvmHeap DispatchersExt := {}
  let (cAddr, jh1) := jh0.allocFast (.instance clsMetroFactoryCompanion [])
  jh1.setStatic clsMetroFactory "Companion" (.heapRef cAddr)

/-! ### 1. `DefaultComposeLifeDispatchers` (8 methods) -/

/-- `DefaultComposeLifeDispatchers.<init>()` initializes `Default`, `Main`, `MainImmediate`,
`Unconfined`, `IO`, and `CellTicker` from `Dispatchers.*` and `EmptyCoroutineContext`. -/
theorem defaultComposeLifeDispatchers_init_equiv (hp : DispatchersHeap) :
    let jh0 := (({} : Jvm.JvmHeap DispatchersExt).allocFast
      (.instance clsDefaultComposeLifeDispatchers [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 40 DefaultComposeLifeDispatchers_init_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "Default" = some (.ext (.dispatcher .default)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "Main" = some (.ext (.dispatcher .main)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "IO" = some (.ext (.dispatcher .io)) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem defaultComposeLifeDispatchers_getDefault_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getDefault_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .default), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_getMain_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getMain_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .main), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_getMainImmediate_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getMainImmediate_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .mainImmediate), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_getUnconfined_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getUnconfined_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .unconfined), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_getIO_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getIO_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .io), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_ioWithLimitedParallelism_equiv
    (parallelism : UInt32) (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 15 DefaultComposeLifeDispatchers_IOWithLimitedParallelism_prog
        (initDispatchersJvmState [(0, .heapRef 0), (1, .i32 parallelism)] hp
          mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher (.ioLimited parallelism)), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

theorem defaultComposeLifeDispatchers_getCellTicker_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getCellTicker_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap) =
        some (.ext (.dispatcher .empty), endSt) := by
  dsimp only [mkInitializedDispatchersHeap]
  jvm_prove

/-! ### 2. `DefaultComposeLifeDispatchers$MetroFactory$Companion` (4 methods) -/

theorem metroFactory_companion_init_equiv (hp : DispatchersHeap) :
    let jh0 := (({} : Jvm.JvmHeap DispatchersExt).allocFast (.instance clsMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_MetroFactory_Companion_init_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem metroFactory_companion_init_marker_equiv (hp : DispatchersHeap) :
    let jh0 := (({} : Jvm.JvmHeap DispatchersExt).allocFast (.instance clsMetroFactoryCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 15
        DefaultComposeLifeDispatchers_MetroFactory_Companion_init_1_prog
        (initDispatchersJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem metroFactory_companion_create_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 20
        DefaultComposeLifeDispatchers_MetroFactory_Companion_create_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedFactoryCompanionHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsMetroFactory []) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- `MetroFactory.Companion.newInstance()` allocates and initializes a `DefaultComposeLifeDispatchers`
with all 6 standard contexts populated accurately. -/
theorem metroFactory_companion_newInstance_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 45
        DefaultComposeLifeDispatchers_MetroFactory_Companion_newInstance_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedFactoryCompanionHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Default" = some (.ext (.dispatcher .default)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Main" = some (.ext (.dispatcher .main)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "IO" = some (.ext (.dispatcher .io)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 3. `DefaultComposeLifeDispatchers$MetroFactory` (7 methods) -/

theorem metroFactory_init_equiv (hp : DispatchersHeap) :
    let jh0 := (({} : Jvm.JvmHeap DispatchersExt).allocFast (.instance clsMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_MetroFactory_init_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem metroFactory_init_marker_equiv (hp : DispatchersHeap) :
    let jh0 := (({} : Jvm.JvmHeap DispatchersExt).allocFast (.instance clsMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 15 DefaultComposeLifeDispatchers_MetroFactory_init_1_prog
        (initDispatchersJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_prove

theorem metroFactory_clinit_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 20 DefaultComposeLifeDispatchers_MetroFactory_clinit_prog
        (initDispatchersJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsMetroFactory "Companion" = some (.heapRef 0) := by
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroFactory_create_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 20 DefaultComposeLifeDispatchers_MetroFactory_create_prog
        (initDispatchersJvmState [] hp mkInitializedFactoryCompanionHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsMetroFactory []) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroFactory_newInstance_equiv (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 45
        DefaultComposeLifeDispatchers_MetroFactory_newInstance_prog
        (initDispatchersJvmState [] hp mkInitializedFactoryCompanionHeap) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Default" = some (.ext (.dispatcher .default)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Main" = some (.ext (.dispatcher .main)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "IO" = some (.ext (.dispatcher .io)) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem metroFactory_invoke_equiv (hp : DispatchersHeap) :
    let jh0 := (mkInitializedFactoryCompanionHeap.allocFast (.instance clsMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 45 DefaultComposeLifeDispatchers_MetroFactory_invoke_prog
        (initDispatchersJvmState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Default" = some (.ext (.dispatcher .default)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Main" = some (.ext (.dispatcher .main)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "IO" = some (.ext (.dispatcher .io)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem metroFactory_invokeBridge_equiv (hp : DispatchersHeap) :
    let jh0 := (mkInitializedFactoryCompanionHeap.allocFast (.instance clsMetroFactory [])).2
    ∃ endSt,
      Jvm.runJvmRes dispatchersDispatchHooks 45 DefaultComposeLifeDispatchers_MetroFactory_invoke_1_prog
        (initDispatchersJvmState [(0, .heapRef 1)] hp jh0) = some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Default" = some (.ext (.dispatcher .default)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Main" = some (.ext (.dispatcher .main)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "IO" = some (.ext (.dispatcher .io)) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  dsimp only [mkInitializedFactoryCompanionHeap]
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Metro Contribution, DefaultImpls & Hint Classes (4 methods) -/

theorem metroContribution_bindsAsComposeLifeDispatchers_throws_neverCalled (hp : DispatchersHeap) :
    let jh0 : Jvm.JvmHeap DispatchersExt :=
      { objects := #[.instance clsDefaultComposeLifeDispatchers [], .instance clsMetroContribution []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers dispatchersBaseHooks [] (fun _ _ => none) 20
        DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_bindsAsComposeLifeDispatchers_prog
        (initDispatchersJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called") := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroContribution_access_bindsAs_jd_forwards (hp : DispatchersHeap) :
    let jh0 : Jvm.JvmHeap DispatchersExt :=
      { objects := #[.instance clsDefaultComposeLifeDispatchers [], .instance clsMetroContribution []] }
    ∃ endSt,
      Jvm.runJvmRes dispatchersBridgeHooks 10
        DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsComposeLifeDispatchers_jd_prog
        (initDispatchersJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem metroContribution_access_bindsAs_jd_throws_neverCalled (hp : DispatchersHeap) :
    let jh0 : Jvm.JvmHeap DispatchersExt :=
      { objects := #[.instance clsDefaultComposeLifeDispatchers [], .instance clsMetroContribution []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers dispatchersBaseHooks [] dispatchersThrowOnBindsAsSpecial 15
        DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_access_bindsAsComposeLifeDispatchers_jd_prog
        (initDispatchersJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called") := by
  jvm_prove

theorem metroContribution_defaultImpls_bindsAs_forwards (hp : DispatchersHeap) :
    let jh0 : Jvm.JvmHeap DispatchersExt :=
      { objects := #[.instance clsDefaultComposeLifeDispatchers [], .instance clsMetroContribution []] }
    ∃ endSt,
      Jvm.runJvmRes dispatchersBridgeHooks 15
        DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsComposeLifeDispatchers_prog
        (initDispatchersJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.heapRef 0, endSt) := by
  jvm_prove

theorem metroContribution_defaultImpls_bindsAs_throws_neverCalled (hp : DispatchersHeap) :
    let jh0 : Jvm.JvmHeap DispatchersExt :=
      { objects := #[.instance clsDefaultComposeLifeDispatchers [], .instance clsMetroContribution []] }
    ∃ endSt,
      Jvm.runJvmResWithHandlers dispatchersBaseHooks [] dispatchersThrowOnBindsAsAccessStatic 20
        DefaultComposeLifeDispatchers_MetroContributionToDevzacsweersmetroappScopeocf15_DefaultImpls_bindsAsComposeLifeDispatchers_prog
        (initDispatchersJvmState [(0, .heapRef 1), (1, .heapRef 0)] hp jh0) =
        some (.thrown (.heapRef 2), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called") := by
  jvm_prove

theorem metroHint_defaultComposeLifeDispatchers_appScope_throws_neverCalled
    (tag : Nat) (hp : DispatchersHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dispatchersBaseHooks [] (fun _ _ => none) 20
        ComAlexvanyoComposelifeDispatchersDefaultComposeLifeDispatchersDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDispatchersJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### 5. End-to-End Factory Lifecycle Soundness & Contract Discharge -/

/-- End-to-end soundness: `MetroFactory.<clinit>()` → `MetroFactory.create()` → `factory.invoke()`
produces a `DefaultComposeLifeDispatchers` instance whose 6 context fields match `Dispatchers.*`
and `EmptyCoroutineContext`. -/
theorem dispatchers_end_to_end_clinit_create_invoke_sound (hp : DispatchersHeap) :
    ∃ s1 s2 s3,
      Jvm.runJvmRes dispatchersDispatchHooks 20 DefaultComposeLifeDispatchers_MetroFactory_clinit_prog
        (initDispatchersJvmState [] hp {}) = some (.unit, s1) ∧
      Jvm.runJvmRes dispatchersDispatchHooks 20 DefaultComposeLifeDispatchers_MetroFactory_create_prog
        (initDispatchersJvmState [] s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      Jvm.runJvmRes dispatchersDispatchHooks 45 DefaultComposeLifeDispatchers_MetroFactory_invoke_prog
        (initDispatchersJvmState [(0, .heapRef 1)] s2.heap s2.jvmHeap) =
        some (.heapRef 2, s3) ∧
      s3.jvmHeap.readField? (.heapRef 2) "Default" = some (.ext (.dispatcher .default)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "Main" = some (.ext (.dispatcher .main)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "MainImmediate" = some (.ext (.dispatcher .mainImmediate)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "Unconfined" = some (.ext (.dispatcher .unconfined)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "IO" = some (.ext (.dispatcher .io)) ∧
      s3.jvmHeap.readField? (.heapRef 2) "CellTicker" = some (.ext (.dispatcher .empty)) := by
  have h1 : ∃ s1, Jvm.runJvmRes dispatchersDispatchHooks 20
      DefaultComposeLifeDispatchers_MetroFactory_clinit_prog
      (initDispatchersJvmState [] hp {}) = some (.unit, s1) ∧
      s1.jvmHeap = mkInitializedFactoryCompanionHeap ∧
      s1.heap = hp := by
    dsimp only [mkInitializedFactoryCompanionHeap]
    jvm_to_fast
    · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h1 with ⟨s1, hs1, hjh1, hhp1⟩
  have h2 : ∃ s2, Jvm.runJvmRes dispatchersDispatchHooks 20
      DefaultComposeLifeDispatchers_MetroFactory_create_prog
      (initDispatchersJvmState [] s1.heap s1.jvmHeap) = some (.heapRef 1, s2) ∧
      s2.jvmHeap = (mkInitializedFactoryCompanionHeap.allocFast (.instance clsMetroFactory [])).2 ∧
      s2.heap = hp := by
    rw [hjh1, hhp1]
    dsimp only [mkInitializedFactoryCompanionHeap]
    jvm_to_fast
    · dsimp only [initDispatchersJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  rcases h2 with ⟨s2, hs2, hjh2, hhp2⟩
  have h3 := metroFactory_invoke_equiv hp
  rw [← hjh2, ← hhp2] at h3
  rcases h3 with ⟨s3, hs3, hDef, hMain, hMainImm, hUnc, hIo, hCell⟩
  exact ⟨s1, s2, s3, hs1, hs2, hs3, hDef, hMain, hMainImm, hUnc, hIo, hCell⟩

/-- Discharge of `DispatchersCalleeContract` against the compiled `:dispatchers` JVM bytecode. -/
theorem dispatchersCalleeContract_discharged :
    DispatchersCalleeContract
      (Ext := DispatchersExt) (Heap := DispatchersHeap)
      (.ext (.dispatcher .default))
      (.ext (.dispatcher .main))
      (.ext (.dispatcher .mainImmediate))
      (.ext (.dispatcher .unconfined))
      (.ext (.dispatcher .io))
      (.ext (.dispatcher .empty))
      (fun p => .ext (.dispatcher (.ioLimited p)))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getDefault_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getMain_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getMainImmediate_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getUnconfined_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getIO_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun hp => (Jvm.runJvmRes dispatchersBaseHooks 10 DefaultComposeLifeDispatchers_getCellTicker_prog
        (initDispatchersJvmState [(0, .heapRef 0)] hp mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap))
      (fun p hp => (Jvm.runJvmRes dispatchersBaseHooks 15
        DefaultComposeLifeDispatchers_IOWithLimitedParallelism_prog
        (initDispatchersJvmState [(0, .heapRef 0), (1, .i32 p)] hp
          mkInitializedDispatchersHeap)).map
        fun (v, st) => (v, st.heap)) where
  getDefaultReturnsDefault hp := by
    rcases defaultComposeLifeDispatchers_getDefault_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  getMainReturnsMain hp := by
    rcases defaultComposeLifeDispatchers_getMain_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  getMainImmediateReturnsMainImmediate hp := by
    rcases defaultComposeLifeDispatchers_getMainImmediate_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  getUnconfinedReturnsUnconfined hp := by
    rcases defaultComposeLifeDispatchers_getUnconfined_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  getIOReturnsIO hp := by
    rcases defaultComposeLifeDispatchers_getIO_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  getCellTickerReturnsEmpty hp := by
    rcases defaultComposeLifeDispatchers_getCellTicker_equiv hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩
  ioLimitedDelegatesToIO p hp := by
    rcases defaultComposeLifeDispatchers_ioWithLimitedParallelism_equiv p hp with ⟨endSt, h⟩
    exact ⟨endSt.heap, by simp [h]⟩

end Dispatchers.KotlinJvmVerification

#audit_jvm_equiv_axioms Dispatchers.KotlinJvmVerification Dispatchers.KotlinJvmBytecode

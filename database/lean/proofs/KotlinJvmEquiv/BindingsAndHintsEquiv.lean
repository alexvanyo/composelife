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
import proofs.KotlinJvmEquiv.IdsAndAdapters
import proofs.KotlinJvmEquiv.DriverAndLifecycleEquiv

/-!
# JVM Bytecode Equivalence Proofs for `:database` DI Bindings, Provides Factories, and Metro Hints

Formally verifies all 84 methods across:
1. `di/AdapterBindings` + `$Companion` + `ProvidesCellStateAdapterMetroFactory` (+ `$Companion`)
   + `ProvidesPatternCollectionAdapterMetroFactory` (+ `$Companion`) (25 methods)
2. `di/DatabaseBindings` + `$Companion` + `ProvidesDatabaseMetroFactory` (+ `$Companion`) (14 methods)
3. `di/DriverBindings` + `$Companion` + `ProvidesDriverMetroFactory` (+ `$Companion`) (14 methods)
4. `di/QueriesBindings` + `$Companion` + `ProvidesCellStateQueriesMetroFactory` (+ `$Companion`)
   + `ProvidesPatternCollectionQueriesMetroFactory` (+ `$Companion`) (25 methods)
5. All 6 `metro/hints/*Dev_zacsweers_metro_AppScopeKt` hint stubs (6 methods)
-/

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode

set_option maxRecDepth 4000

def clsAdapterBindings : String := "com/alexvanyo/composelife/database/di/AdapterBindings"
def clsAdapterBindingsComp : String := "com/alexvanyo/composelife/database/di/AdapterBindings$Companion"
def clsProvCsAdapterFactory : String :=
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory"
def clsProvCsAdapterFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory$Companion"
def clsProvPcAdapterFactory : String :=
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory"
def clsProvPcAdapterFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory$Companion"

def clsDatabaseBindings : String := "com/alexvanyo/composelife/database/di/DatabaseBindings"
def clsDatabaseBindingsComp : String := "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion"
def clsProvDbFactory : String :=
  "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory"
def clsProvDbFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory$Companion"

def clsDriverBindings : String := "com/alexvanyo/composelife/database/di/DriverBindings"
def clsDriverBindingsComp : String := "com/alexvanyo/composelife/database/di/DriverBindings$Companion"
def clsProvDrvFactory : String :=
  "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory"
def clsProvDrvFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory$Companion"

def clsQueriesBindings : String := "com/alexvanyo/composelife/database/di/QueriesBindings"
def clsQueriesBindingsComp : String := "com/alexvanyo/composelife/database/di/QueriesBindings$Companion"
def clsProvCsQFactory : String :=
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory"
def clsProvCsQFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory$Companion"
def clsProvPcQFactory : String :=
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory"
def clsProvPcQFactoryComp : String :=
  "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory$Companion"

/-- Layer-1 `invokespecial` dispatcher delegating adapter constructors, bindings companion `<init>`,
    and primary `Provides*MetroFactory` / `$Companion` `<init>` constructors to lifted bytecode. -/
def bindLayer1StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellState$Adapter" =>
    match method, desc, st.stack with
    | "<init>", "(Lapp/cash/sqldelight/ColumnAdapter;Lapp/cash/sqldelight/ColumnAdapter;)V",
        pcA :: idA :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 20 CellState_Adapter_init_prog
          (initDbJvmState [(0, self), (1, idA), (2, pcA)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollection$Adapter" =>
    match method, desc, st.stack with
    | "<init>", "(Lapp/cash/sqldelight/ColumnAdapter;Lapp/cash/sqldelight/ColumnAdapter;Lapp/cash/sqldelight/ColumnAdapter;)V",
        errA :: okA :: idA :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 25 PatternCollection_Adapter_init_prog
          (initDbJvmState [(0, self), (1, idA), (2, okA), (3, errA)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 AdapterBindings_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V", p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 DatabaseBindings_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)V",
        p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 20 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2), (3, p3)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 DriverBindings_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 DriverBindings_Companion_ProvidesDriverMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 QueriesBindings_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p1 :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => driverLayer3Hooks.stepInvokeSpecial st cls method desc

def bindLayer1Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { driverLayer3Hooks with stepInvokeSpecial := bindLayer1StepInvokeSpecial }

/-- Layer-2 dispatcher delegating synthetic `(..., DefaultConstructorMarker)V` constructors and
    `*Bindings$Companion.provides*$ComposeLife_database` calls to their lifted bytecode. -/
def bindLayer2StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2), (3, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2), (3, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2), (3, p3), (4, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 DriverBindings_Companion_ProvidesDriverMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p1), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => bindLayer1StepInvokeSpecial st cls method desc
  | _ => bindLayer1StepInvokeSpecial st cls method desc

def bindLayer2StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion" =>
    match method, desc, st.stack with
    | "providesCellStateAdapter$ComposeLife_database",
        "(Lcom/alexvanyo/composelife/database/CellStateIdAdapter;Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;)Lcom/alexvanyo/composelife/database/CellState$Adapter;",
        pcA :: csA :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 25 AdapterBindings_Companion_providesCellStateAdapter_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, csA), (2, pcA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesPatternCollectionAdapter$ComposeLife_database",
        "(Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;Lcom/alexvanyo/composelife/database/InstantAdapter;)Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;",
        instA :: pcA :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 25 AdapterBindings_Companion_providesPatternCollectionAdapter_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, pcA), (2, instA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion" =>
    match method, desc, st.stack with
    | "providesDatabase$ComposeLife_database",
        "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;",
        pcA :: csA :: drv :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 30 DatabaseBindings_Companion_providesDatabase_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, drv), (2, csA), (3, pcA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion" =>
    match method, desc, st.stack with
    | "providesDriver$ComposeLife_database",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDriver;)Lapp/cash/sqldelight/db/SqlDriver;",
        drv :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 DriverBindings_Companion_providesDriver_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion" =>
    match method, desc, st.stack with
    | "providesCellStateQueries$ComposeLife_database",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;)Lcom/alexvanyo/composelife/database/CellStateQueries;",
        db :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_providesCellStateQueries_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, db)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesPatternCollectionQueries$ComposeLife_database",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;)Lcom/alexvanyo/composelife/database/PatternCollectionQueries;",
        db :: self :: rest =>
      match Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_providesPatternCollectionQueries_ComposeLife_database_prog
          (initDbJvmState [(0, self), (1, db)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => bindLayer1Hooks.stepInvokeVirtual st cls method desc

def bindLayer2Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { bindLayer1Hooks with
    stepInvokeSpecial := bindLayer2StepInvokeSpecial
    stepInvokeVirtual := bindLayer2StepInvokeVirtual }

/-- Layer-3 `invokevirtual` dispatcher delegating `Provides*MetroFactory$Companion.create/provides*`
    calls to their lifted bytecode. -/
def bindLayer3StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory;",
        p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 25 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesCellStateAdapter",
        "(Lcom/alexvanyo/composelife/database/CellStateIdAdapter;Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;)Lcom/alexvanyo/composelife/database/CellState$Adapter;",
        pcA :: csA :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 25 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_providesCellStateAdapter_prog
          (initDbJvmState [(0, self), (1, csA), (2, pcA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory;",
        p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 25 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesPatternCollectionAdapter",
        "(Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;Lcom/alexvanyo/composelife/database/InstantAdapter;)Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;",
        instA :: pcA :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 25 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_providesPatternCollectionAdapter_prog
          (initDbJvmState [(0, self), (1, pcA), (2, instA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory;",
        p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 25 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1), (2, p2), (3, p3)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesDatabase",
        "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;",
        pcA :: csA :: drv :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 30 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_providesDatabase_prog
          (initDbJvmState [(0, self), (1, drv), (2, csA), (3, pcA)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesDriver",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDriver;)Lapp/cash/sqldelight/db/SqlDriver;",
        drv :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_providesDriver_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesCellStateQueries",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;)Lcom/alexvanyo/composelife/database/CellStateQueries;",
        db :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_providesCellStateQueries_prog
          (initDbJvmState [(0, self), (1, db)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory;",
        p1 :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p1)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "providesPatternCollectionQueries",
        "(Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;)Lcom/alexvanyo/composelife/database/PatternCollectionQueries;",
        db :: self :: rest =>
      match Jvm.runJvmRes bindLayer2Hooks 20 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_providesPatternCollectionQueries_prog
          (initDbJvmState [(0, self), (1, db)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => bindLayer2StepInvokeVirtual st cls method desc

def bindLayer3Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { bindLayer2Hooks with stepInvokeVirtual := bindLayer3StepInvokeVirtual }

/-- Layer-4 `invokevirtual` dispatcher delegating bridged `invoke()Ljava/lang/Object;` calls
    to typed `invoke()` methods on all 6 `Provides*MetroFactory` classes. -/
def bindLayer4StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesCellStateAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/CellState$Adapter;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 25 AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/di/AdapterBindings$Companion$ProvidesPatternCollectionAdapterMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 25 AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/di/DatabaseBindings$Companion$ProvidesDatabaseMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 30 DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/di/DriverBindings$Companion$ProvidesDriverMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lapp/cash/sqldelight/db/SqlDriver;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 20 DriverBindings_Companion_ProvidesDriverMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesCellStateQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/CellStateQueries;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 20 QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/di/QueriesBindings$Companion$ProvidesPatternCollectionQueriesMetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/PatternCollectionQueries;", self :: rest =>
      match Jvm.runJvmRes bindLayer3Hooks 20 QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => bindLayer3StepInvokeVirtual st cls method desc
  | _ => bindLayer3StepInvokeVirtual st cls method desc

def bindLayer4Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { bindLayer3Hooks with stepInvokeVirtual := bindLayer4StepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero dbBaseHooks := ⟨rfl⟩

-- ============================================================================
-- 1. AdapterBindings + ProvidesCellStateAdapterMetroFactory +
--    ProvidesPatternCollectionAdapterMetroFactory (25 methods)
-- ============================================================================

theorem adapterBindings_companion_and_clinit_equiv (hp : DbHeap) :
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsAdapterBindingsComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 AdapterBindings_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 AdapterBindings_Companion_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAdapterBindingsComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 5)
     ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 AdapterBindings_clinit_prog
        (initDbJvmState [] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsAdapterBindings "Companion" = some (.heapRef 5)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionIdAdapter [])).2
     ∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 25 AdapterBindings_Companion_providesCellStateAdapter_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 99), (1, .heapRef 0), (2, .heapRef 1)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .heapRef 1), ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsInstantAdapter [])).2
     ∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 25 AdapterBindings_Companion_providesPatternCollectionAdapter_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 99), (1, .heapRef 0), (2, .heapRef 1)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("lastSuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("idAdapter", .heapRef 0)])) := by
  jvm_prove

theorem providesCellStateAdapterMetroFactory_all_equiv (hp : DbHeap) :
    let hpP := { hp with providerValues := [("cs", .heapRef 0), ("pc", .heapRef 1)] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsAdapterFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsAdapterFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15
       AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "cs")), (2, .ext (.provider "pc"))] hp jh0) =
       some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "cellStateIdAdapter" = some (.ext (.provider "cs")) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "patternCollectionIdAdapter" = some (.ext (.provider "pc"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsAdapterFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "cs")), (2, .ext (.provider "pc")), (3, .null)] hp jh0) =
       some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvCsAdapterFactory "Companion" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.provider "cs")), (2, .ext (.provider "pc"))] hp {}) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellStateIdAdapter" = some (.ext (.provider "cs"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh2 := jh1.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_Companion_providesCellStateAdapter_prog
        (initDbJvmState [(0, .heapRef 98), (1, .heapRef 0), (2, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .heapRef 1), ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvCsAdapterFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "cs")), (1, .ext (.provider "pc"))] hp jh0) =
        some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh2 := (jh1.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_providesCellStateAdapter_prog
        (initDbJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .heapRef 1), ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvCsAdapterFactory
       [("cellStateIdAdapter", .ext (.provider "cs")),
        ("patternCollectionIdAdapter", .ext (.provider "pc"))])).2
     let jh3 := (jh2.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .heapRef 1), ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvCsAdapterFactory
       [("cellStateIdAdapter", .ext (.provider "cs")),
        ("patternCollectionIdAdapter", .ext (.provider "pc"))])).2
     let jh3 := (jh2.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 25
        AdapterBindings_Companion_ProvidesCellStateAdapterMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsCellStateAdapter
        [("patternCollectionIdAdapter", .heapRef 1), ("idAdapter", .heapRef 0)])) := by
  jvm_prove

theorem providesPatternCollectionAdapterMetroFactory_all_equiv (hp : DbHeap) :
    let hpP := { hp with providerValues := [("pc", .heapRef 0), ("inst", .heapRef 1)] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcAdapterFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcAdapterFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15
       AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "pc")), (2, .ext (.provider "inst"))] hp jh0) =
       some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "patternCollectionIdAdapter" = some (.ext (.provider "pc")) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "instantAdapter" = some (.ext (.provider "inst"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcAdapterFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "pc")), (2, .ext (.provider "inst")), (3, .null)] hp jh0) =
       some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvPcAdapterFactory "Companion" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.provider "pc")), (2, .ext (.provider "inst"))] hp {}) =
        some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsInstantAdapter [])).2
     let jh2 := jh1.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_Companion_providesPatternCollectionAdapter_prog
        (initDbJvmState [(0, .heapRef 98), (1, .heapRef 0), (2, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("lastSuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvPcAdapterFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "pc")), (1, .ext (.provider "inst"))] hp jh0) =
        some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsInstantAdapter [])).2
     let jh2 := (jh1.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_providesPatternCollectionAdapter_prog
        (initDbJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("lastSuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsInstantAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvPcAdapterFactory
       [("patternCollectionIdAdapter", .ext (.provider "pc")),
        ("instantAdapter", .ext (.provider "inst"))])).2
     let jh3 := (jh2.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("lastSuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("idAdapter", .heapRef 0)])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionIdAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsInstantAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvPcAdapterFactory
       [("patternCollectionIdAdapter", .ext (.provider "pc")),
        ("instantAdapter", .ext (.provider "inst"))])).2
     let jh3 := (jh2.setStatic clsAdapterBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcAdapterFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 25
        AdapterBindings_Companion_ProvidesPatternCollectionAdapterMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsPatternCollectionAdapter
        [("lastUnsuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("lastSuccessfulSynchronizationTimestampAdapter", .heapRef 1),
         ("idAdapter", .heapRef 0)])) := by
  jvm_prove

-- ============================================================================
-- 2. DatabaseBindings + ProvidesDatabaseMetroFactory (14 methods)
-- ============================================================================

theorem databaseBindings_and_providesDatabaseMetroFactory_all_equiv (drvId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues :=
      [("drv", .ext (.sqlDriver drvId)), ("csA", .heapRef 0), ("pcA", .heapRef 1)] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDatabaseBindingsComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 DatabaseBindings_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 DatabaseBindings_Companion_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDatabaseBindingsComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsDatabaseBindingsComp "$$INSTANCE" (.heapRef 5)
     ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 DatabaseBindings_clinit_prog
        (initDbJvmState [] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDatabaseBindings "Companion" = some (.heapRef 5)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter [])).2
     let jh2 := jh1.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 30 DatabaseBindings_Companion_providesDatabase_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 98), (1, .ext (.sqlDriver drvId)), (2, .heapRef 0), (3, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellStateQueries" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "patternCollectionQueries" = some (.heapRef 4)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDbFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDbFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 20
       DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_init_prog
       (initDbJvmState
         [(0, .heapRef 0), (1, .ext (.provider "drv")), (2, .ext (.provider "csA")), (3, .ext (.provider "pcA"))]
         hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDbFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_init_1_prog
       (initDbJvmState
         [(0, .heapRef 0), (1, .ext (.provider "drv")), (2, .ext (.provider "csA")),
          (3, .ext (.provider "pcA")), (4, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvDbFactory "Companion" = some (.heapRef 0)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 25
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_create_prog
        (initDbJvmState
          [(0, .heapRef 99), (1, .ext (.provider "drv")), (2, .ext (.provider "csA")), (3, .ext (.provider "pcA"))]
          hp {}) = some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter [])).2
     let jh2 := (jh1.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)).setStatic
        clsDatabaseBindingsComp "$$INSTANCE" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 30
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_Companion_providesDatabase_prog
        (initDbJvmState [(0, .heapRef 97), (1, .ext (.sqlDriver drvId)), (2, .heapRef 0), (3, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellStateQueries" = some (.heapRef 3)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvDbFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 25
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "drv")), (1, .ext (.provider "csA")), (2, .ext (.provider "pcA"))] hp jh0) =
        some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter [])).2
     let jh2 := ((jh1.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)).setStatic
        clsDatabaseBindingsComp "$$INSTANCE" (.heapRef 98)).setStatic clsProvDbFactory "Companion" (.heapRef 97)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 30
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_providesDatabase_prog
        (initDbJvmState [(0, .ext (.sqlDriver drvId)), (1, .heapRef 0), (2, .heapRef 1)] hp jh2) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellStateQueries" = some (.heapRef 3)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvDbFactory
       [("driver", .ext (.provider "drv")),
        ("cellStateAdapter", .ext (.provider "csA")),
        ("patternCollectionAdapter", .ext (.provider "pcA"))])).2
     let jh3 := ((jh2.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)).setStatic
        clsDatabaseBindingsComp "$$INSTANCE" (.heapRef 98)).setStatic clsProvDbFactory "Companion" (.heapRef 97)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 30
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "cellStateQueries" = some (.heapRef 4)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter [])).2
     let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter [])).2
     let jh2 := (jh1.alloc (.instance clsProvDbFactory
       [("driver", .ext (.provider "drv")),
        ("cellStateAdapter", .ext (.provider "csA")),
        ("patternCollectionAdapter", .ext (.provider "pcA"))])).2
     let jh3 := ((jh2.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)).setStatic
        clsDatabaseBindingsComp "$$INSTANCE" (.heapRef 98)).setStatic clsProvDbFactory "Companion" (.heapRef 97)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 30
        DatabaseBindings_Companion_ProvidesDatabaseMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 2)] hpP jh3) = some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "cellStateQueries" = some (.heapRef 4)) := by
  jvm_prove

-- ============================================================================
-- 3. DriverBindings + ProvidesDriverMetroFactory (14 methods)
-- ============================================================================

theorem driverBindings_and_providesDriverMetroFactory_all_equiv (drvId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("cld", .ext (.composeLifeDriver drvId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDriverBindingsComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 DriverBindings_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 DriverBindings_Companion_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDriverBindingsComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsDriverBindingsComp "$$INSTANCE" (.heapRef 5)
     ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 DriverBindings_clinit_prog
        (initDbJvmState [] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDriverBindings "Companion" = some (.heapRef 5)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 DriverBindings_Companion_providesDriver_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.ext (.sqlDriver drvId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDrvFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDrvFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15
       DriverBindings_Companion_ProvidesDriverMetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "cld"))] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvDrvFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       DriverBindings_Companion_ProvidesDriverMetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "cld")), (2, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        DriverBindings_Companion_ProvidesDriverMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvDrvFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsProvDrvFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.provider "cld"))] hp {}) = some (.heapRef 0, endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsDriverBindingsComp "$$INSTANCE" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_Companion_providesDriver_prog
        (initDbJvmState [(0, .heapRef 98), (1, .ext (.composeLifeDriver drvId))] hp jh0) =
        some (.ext (.sqlDriver drvId), endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvDrvFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "cld"))] hp jh0) = some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).setStatic clsDriverBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvDrvFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_providesDriver_prog
        (initDbJvmState [(0, .ext (.composeLifeDriver drvId))] hp jh0) =
        some (.ext (.sqlDriver drvId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvDrvFactory [("composeLifeDriver", .ext (.provider "cld"))])).2
     let jh1 := (jh0.setStatic clsDriverBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvDrvFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.sqlDriver drvId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvDrvFactory [("composeLifeDriver", .ext (.provider "cld"))])).2
     let jh1 := (jh0.setStatic clsDriverBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvDrvFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 20
        DriverBindings_Companion_ProvidesDriverMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.sqlDriver drvId), endSt)) := by
  jvm_prove

-- ============================================================================
-- 4. QueriesBindings + ProvidesCellStateQueriesMetroFactory +
--    ProvidesPatternCollectionQueriesMetroFactory (25 methods)
-- ============================================================================

theorem queriesBindings_companion_and_clinit_equiv (dbId : Nat) (hp : DbHeap) :
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsQueriesBindingsComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 QueriesBindings_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsQueriesBindingsComp "$$INSTANCE" = some (.heapRef 0)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 5)
     ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 QueriesBindings_clinit_prog
        (initDbJvmState [] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsQueriesBindings "Companion" = some (.heapRef 5)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_providesCellStateQueries_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDatabase dbId))] hp {}) =
        some (.ext (.cellStateQueries dbId), endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15 QueriesBindings_Companion_providesPatternCollectionQueries_ComposeLife_database_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDatabase dbId))] hp {}) =
        some (.ext (.patternCollectionQueries dbId), endSt)) := by
  jvm_prove

theorem providesCellStateQueriesMetroFactory_all_equiv (dbId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("db", .ext (.composeLifeDatabase dbId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsQFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsQFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15
       QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "db"))] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvCsQFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "db")), (2, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvCsQFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsProvCsQFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.provider "db"))] hp {}) = some (.heapRef 0, endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_Companion_providesCellStateQueries_prog
        (initDbJvmState [(0, .heapRef 98), (1, .ext (.composeLifeDatabase dbId))] hp jh0) =
        some (.ext (.cellStateQueries dbId), endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvCsQFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "db"))] hp jh0) = some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_providesCellStateQueries_prog
        (initDbJvmState [(0, .ext (.composeLifeDatabase dbId))] hp jh0) =
        some (.ext (.cellStateQueries dbId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvCsQFactory [("composeLifeDatabase", .ext (.provider "db"))])).2
     let jh1 := (jh0.setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.cellStateQueries dbId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvCsQFactory [("composeLifeDatabase", .ext (.provider "db"))])).2
     let jh1 := (jh0.setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvCsQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 20
        QueriesBindings_Companion_ProvidesCellStateQueriesMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.cellStateQueries dbId), endSt)) := by
  jvm_prove

theorem providesPatternCollectionQueriesMetroFactory_all_equiv (dbId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("db", .ext (.composeLifeDatabase dbId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcQFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10
       QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcQFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15
       QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "db"))] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsProvPcQFactory [])).2
     ∃ endSt, Jvm.runJvmRes bindLayer1Hooks 15
       QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "db")), (2, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer1Hooks 15
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsProvPcQFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsProvPcQFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.provider "db"))] hp {}) = some (.heapRef 0, endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer2Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_Companion_providesPatternCollectionQueries_prog
        (initDbJvmState [(0, .heapRef 98), (1, .ext (.composeLifeDatabase dbId))] hp jh0) =
        some (.ext (.patternCollectionQueries dbId), endSt)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsProvPcQFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "db"))] hp jh0) = some (.heapRef 0, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_providesPatternCollectionQueries_prog
        (initDbJvmState [(0, .ext (.composeLifeDatabase dbId))] hp jh0) =
        some (.ext (.patternCollectionQueries dbId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvPcQFactory [("composeLifeDatabase", .ext (.provider "db"))])).2
     let jh1 := (jh0.setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer3Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.patternCollectionQueries dbId), endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
       (.instance clsProvPcQFactory [("composeLifeDatabase", .ext (.provider "db"))])).2
     let jh1 := (jh0.setStatic clsQueriesBindingsComp "$$INSTANCE" (.heapRef 99)).setStatic
        clsProvPcQFactory "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes bindLayer4Hooks 20
        QueriesBindings_Companion_ProvidesPatternCollectionQueriesMetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.ext (.patternCollectionQueries dbId), endSt)) := by
  jvm_prove

-- ============================================================================
-- 5. All 6 Metro AppScope Hint Stubs (6 methods)
-- ============================================================================

theorem metroHints_all_throw_neverCalled (hp : DbHeap) :
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDesktopComposeLifeDriverBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDiAdapterBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDiComposeLifeDriverLifecycleDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDiDatabaseBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDiDriverBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) ∧
    (∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        ComAlexvanyoComposelifeDatabaseDiQueriesBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDbJvmState [(0, .ext .unit)] hp {}) = some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called")) := by
  jvm_prove

end Database.KotlinJvmVerification

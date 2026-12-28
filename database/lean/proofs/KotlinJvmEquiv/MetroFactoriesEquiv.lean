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
import proofs.KotlinJvmEquiv.QueriesWrappers
import proofs.KotlinJvmEquiv.DriverAndLifecycleEquiv

/-!
# JVM Bytecode Equivalence Proofs for `:database` Class `$MetroFactory` Classes

Formally verifies all 66 methods across the 6 direct `@Inject` MetroFactory + Companion pairs:
1. `CellStateIdAdapter$MetroFactory` & `$Companion` (11 methods)
2. `PatternCollectionIdAdapter$MetroFactory` & `$Companion` (11 methods)
3. `InstantAdapter$MetroFactory` & `$Companion` (11 methods)
4. `CellStateQueriesWrapper$MetroFactory` & `$Companion` (11 methods)
5. `PatternCollectionQueriesWrapper$MetroFactory` & `$Companion` (11 methods)
6. `DesktopComposeLifeDriver$MetroFactory` & `$Companion` (11 methods)
-/

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode

set_option maxRecDepth 4000

def clsCsIdFactory : String := "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory"
def clsCsIdFactoryComp : String := "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory$Companion"
def clsPcIdFactory : String := "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory"
def clsPcIdFactoryComp : String := "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory$Companion"
def clsInstFactory : String := "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory"
def clsInstFactoryComp : String := "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory$Companion"
def clsCsWrapFactory : String := "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory"
def clsCsWrapFactoryComp : String := "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory$Companion"
def clsPcWrapFactory : String := "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory"
def clsPcWrapFactoryComp : String := "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory$Companion"
def clsDrvFactory : String := "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory"
def clsDrvFactoryComp : String := "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory$Companion"

/-- Layer-1 `invokespecial` dispatcher delegating target constructors and primary factory/companion
    `<init>` constructors to their real lifted bytecode. -/
def mfLayer1StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateIdAdapter" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/InstantAdapter" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/CellStateQueries;)V", q :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 CellStateQueriesWrapper_init_prog
          (initDbJvmState [(0, self), (1, q)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/database/PatternCollectionQueries;)V", q :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 PatternCollectionQueriesWrapper_init_prog
          (initDbJvmState [(0, self), (1, q)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver" =>
    match method, desc, st.stack with
    | "<init>", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)V", d :: self :: rest =>
      match Jvm.runJvmRes driverLayer3Hooks 60 DesktopComposeLifeDriver_init_prog
          (initDbJvmState [(0, self), (1, d)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_MetroFactory_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_MetroFactory_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_MetroFactory_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 CellStateQueriesWrapper_MetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 CellStateQueriesWrapper_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 PatternCollectionQueriesWrapper_MetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 PatternCollectionQueriesWrapper_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;)V", p :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriver_MetroFactory_init_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 DesktopComposeLifeDriver_MetroFactory_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | _ => driverLayer3Hooks.stepInvokeSpecial st cls method desc

def mfLayer1Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { driverLayer3Hooks with stepInvokeSpecial := mfLayer1StepInvokeSpecial }

/-- Layer-2 `invokespecial` dispatcher delegating synthetic `(..., DefaultConstructorMarker)V`
    constructors to their real lifted bytecode. -/
def mfLayer2StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 CellStateIdAdapter_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 CellStateIdAdapter_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionIdAdapter_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 InstantAdapter_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 InstantAdapter_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 CellStateQueriesWrapper_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 CellStateQueriesWrapper_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionQueriesWrapper_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionQueriesWrapper_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory" =>
    match method, desc, st.stack with
    | "<init>", "(Ldev/zacsweers/metro/Provider;Lkotlin/jvm/internal/DefaultConstructorMarker;)V",
        m :: p :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 DesktopComposeLifeDriver_MetroFactory_init_1_prog
          (initDbJvmState [(0, self), (1, p), (2, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V", m :: self :: rest =>
      match Jvm.runJvmRes mfLayer1Hooks 15 DesktopComposeLifeDriver_MetroFactory_Companion_init_1_prog
          (initDbJvmState [(0, self), (1, m)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => mfLayer1StepInvokeSpecial st cls method desc
  | _ => mfLayer1StepInvokeSpecial st cls method desc

def mfLayer2Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { mfLayer1Hooks with stepInvokeSpecial := mfLayer2StepInvokeSpecial }

/-- Layer-3 `invokevirtual` dispatcher delegating `Companion.create` and `Companion.newInstance`
    calls to their lifted bytecode. -/
def mfLayer3StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "()Lcom/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 CellStateIdAdapter_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "()Lcom/alexvanyo/composelife/database/CellStateIdAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 CellStateIdAdapter_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "()Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "()Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "()Lcom/alexvanyo/composelife/database/InstantAdapter$MetroFactory;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 InstantAdapter_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "()Lcom/alexvanyo/composelife/database/InstantAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 15 InstantAdapter_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory;",
        p :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 CellStateQueriesWrapper_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "(Lcom/alexvanyo/composelife/database/CellStateQueries;)Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;",
        q :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 CellStateQueriesWrapper_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self), (1, q)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory;",
        p :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "(Lcom/alexvanyo/composelife/database/PatternCollectionQueries;)Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;",
        q :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self), (1, q)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create", "(Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory;",
        p :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 DesktopComposeLifeDriver_MetroFactory_Companion_create_prog
          (initDbJvmState [(0, self), (1, p)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance", "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;)Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;",
        d :: self :: rest =>
      match Jvm.runJvmRes mfLayer2Hooks 20 DesktopComposeLifeDriver_MetroFactory_Companion_newInstance_prog
          (initDbJvmState [(0, self), (1, d)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => mfLayer2Hooks.stepInvokeVirtual st cls method desc

def mfLayer3Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { mfLayer2Hooks with stepInvokeVirtual := mfLayer3StepInvokeVirtual }

/-- Layer-4 `invokevirtual` dispatcher delegating bridged `invoke()Ljava/lang/Object;` calls
    to typed `invoke()` methods. -/
def mfLayer4StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/CellStateIdAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 15 CellStateIdAdapter_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionIdAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/PatternCollectionIdAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 15 PatternCollectionIdAdapter_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/InstantAdapter$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/InstantAdapter;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 15 InstantAdapter_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 20 CellStateQueriesWrapper_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;", self :: rest =>
      match Jvm.runJvmRes mfLayer3Hooks 20 DesktopComposeLifeDriver_MetroFactory_invoke_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (r, endSt) => .inl (some { st with pc := st.pc + 1, stack := r :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => mfLayer3StepInvokeVirtual st cls method desc
  | _ => mfLayer3StepInvokeVirtual st cls method desc

def mfLayer4Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { mfLayer3Hooks with stepInvokeVirtual := mfLayer4StepInvokeVirtual }

-- ============================================================================
-- 1. CellStateIdAdapter$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem cellStateIdAdapter_metroFactory_all_equiv (hp : DbHeap) :
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsIdFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsIdFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 CellStateIdAdapter_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsIdFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellStateIdAdapter_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsIdFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 CellStateIdAdapter_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 CellStateIdAdapter_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCsIdFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCsIdFactoryComp [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 CellStateIdAdapter_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCsIdFactory [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 CellStateIdAdapter_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 CellStateIdAdapter_MetroFactory_create_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCsIdFactory [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 CellStateIdAdapter_MetroFactory_newInstance_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 CellStateIdAdapter_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 15 CellStateIdAdapter_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateIdAdapter [])) := by
  jvm_prove

-- ============================================================================
-- 2. PatternCollectionIdAdapter$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem patternCollectionIdAdapter_metroFactory_all_equiv (hp : DbHeap) :
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcIdFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcIdFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcIdFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollectionIdAdapter_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcIdFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionIdAdapter_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionIdAdapter_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPcIdFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPcIdFactoryComp [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPcIdFactory [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionIdAdapter_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPatternCollectionIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 PatternCollectionIdAdapter_MetroFactory_create_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPcIdFactory [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 PatternCollectionIdAdapter_MetroFactory_newInstance_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPatternCollectionIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 PatternCollectionIdAdapter_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPatternCollectionIdAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcIdFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 15 PatternCollectionIdAdapter_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsPatternCollectionIdAdapter [])) := by
  jvm_prove

-- ============================================================================
-- 3. InstantAdapter$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem instantAdapter_metroFactory_all_equiv (hp : DbHeap) :
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInstFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInstFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 InstantAdapter_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInstFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 InstantAdapter_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInstFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 InstantAdapter_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 InstantAdapter_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsInstFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstFactoryComp [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 InstantAdapter_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstFactory [])) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 InstantAdapter_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0)] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstantAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsInstFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 InstantAdapter_MetroFactory_create_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstFactory [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsInstFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 InstantAdapter_MetroFactory_newInstance_prog
        (initDbJvmState [] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstantAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsInstFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 15 InstantAdapter_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstantAdapter [])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsInstFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 15 InstantAdapter_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 10)] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsInstantAdapter [])) := by
  jvm_prove

-- ============================================================================
-- 4. CellStateQueriesWrapper$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem cellStateQueriesWrapper_metroFactory_all_equiv (qId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("q", .ext (.cellStateQueries qId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 CellStateQueriesWrapper_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 CellStateQueriesWrapper_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15 CellStateQueriesWrapper_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q"))] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 CellStateQueriesWrapper_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q")), (2, .null)] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 CellStateQueriesWrapper_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCsWrapFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsCsWrapFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 CellStateQueriesWrapper_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q"))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 CellStateQueriesWrapper_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.cellStateQueries qId))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 CellStateQueriesWrapper_MetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "q"))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsCsWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 CellStateQueriesWrapper_MetroFactory_newInstance_prog
        (initDbJvmState [(0, .ext (.cellStateQueries qId))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactory [("queries", .ext (.provider "q"))])).2
     let jh1 := jh0.setStatic clsCsWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 CellStateQueriesWrapper_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCsWrapFactory [("queries", .ext (.provider "q"))])).2
     let jh1 := jh0.setStatic clsCsWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 20 CellStateQueriesWrapper_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])) := by
  jvm_prove

-- ============================================================================
-- 5. PatternCollectionQueriesWrapper$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem patternCollectionQueriesWrapper_metroFactory_all_equiv (qId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("q", .ext (.patternCollectionQueries qId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 PatternCollectionQueriesWrapper_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionQueriesWrapper_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15 PatternCollectionQueriesWrapper_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q"))] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 PatternCollectionQueriesWrapper_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q")), (2, .null)] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 PatternCollectionQueriesWrapper_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPcWrapFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsPcWrapFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "q"))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.patternCollectionQueries qId))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "q"))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "queries" = some (.ext (.provider "q"))) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsPcWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_newInstance_prog
        (initDbJvmState [(0, .ext (.patternCollectionQueries qId))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactory [("queries", .ext (.provider "q"))])).2
     let jh1 := jh0.setStatic clsPcWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPcWrapFactory [("queries", .ext (.provider "q"))])).2
     let jh1 := jh0.setStatic clsPcWrapFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 20 PatternCollectionQueriesWrapper_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 =
        some (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])) := by
  jvm_prove

-- ============================================================================
-- 6. DesktopComposeLifeDriver$MetroFactory & $Companion (11 methods)
-- ============================================================================

theorem desktopComposeLifeDriver_metroFactory_all_equiv (dispId : Nat) (hp : DbHeap) :
    let hpP := { hp with providerValues := [("d", .ext (.dispatchers dispId))] }
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 10 DesktopComposeLifeDriver_MetroFactory_Companion_init_prog
       (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactoryComp [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 DesktopComposeLifeDriver_MetroFactory_Companion_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .null)] hp jh0) = some (.unit, endSt)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactory [])).2
     ∃ endSt, Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriver_MetroFactory_init_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "d"))] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider "d"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactory [])).2
     ∃ endSt, Jvm.runJvmRes mfLayer1Hooks 15 DesktopComposeLifeDriver_MetroFactory_init_1_prog
       (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "d")), (2, .null)] hp jh0) = some (.unit, endSt) ∧
       endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider "d"))) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 15 DesktopComposeLifeDriver_MetroFactory_clinit_prog
        (initDbJvmState [] hp {}) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDrvFactory "Companion" = some (.heapRef 0) ∧
      endSt.jvmHeap.getStatic? clsDrvFactory "$stable" = some (.i32 8)) ∧
    (∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 DesktopComposeLifeDriver_MetroFactory_Companion_create_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.provider "d"))] hp {}) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider "d"))) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer2Hooks 20 DesktopComposeLifeDriver_MetroFactory_Companion_newInstance_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.dispatchers dispId))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "sqlDriver" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "schema" = some (.ext .databaseSchema)) ∧
    (let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsDrvFactory "Companion" (.heapRef 99)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 DesktopComposeLifeDriver_MetroFactory_create_prog
        (initDbJvmState [(0, .ext (.provider "d"))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "dispatchers" = some (.ext (.provider "d"))) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).setStatic clsDrvFactory "Companion" (.heapRef 99)).setStatic
        clsComposeLifeDatabase "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 DesktopComposeLifeDriver_MetroFactory_newInstance_prog
        (initDbJvmState [(0, .ext (.dispatchers dispId))] hp jh0) = some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "sqlDriver" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "schema" = some (.ext .databaseSchema)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactory [("dispatchers", .ext (.provider "d"))])).2
     let jh1 := (jh0.setStatic clsDrvFactory "Companion" (.heapRef 99)).setStatic
        clsComposeLifeDatabase "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes mfLayer3Hooks 20 DesktopComposeLifeDriver_MetroFactory_invoke_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "sqlDriver" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "schema" = some (.ext .databaseSchema)) ∧
    (let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDrvFactory [("dispatchers", .ext (.provider "d"))])).2
     let jh1 := (jh0.setStatic clsDrvFactory "Companion" (.heapRef 99)).setStatic
        clsComposeLifeDatabase "Companion" (.heapRef 98)
     ∃ endSt,
      Jvm.runJvmRes mfLayer4Hooks 20 DesktopComposeLifeDriver_MetroFactory_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0)] hpP jh1) = some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "sqlDriver" = some (.heapRef 2) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "schema" = some (.ext .databaseSchema)) := by
  jvm_prove

end Database.KotlinJvmVerification

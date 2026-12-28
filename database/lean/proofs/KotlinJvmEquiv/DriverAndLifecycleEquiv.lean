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
import ComposeLife.Database.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.IdsAndAdapters

/-!
# JVM Bytecode Equivalence Proofs for `:database` Driver, Lifecycle, and Database Impl

Formally verifies all 28 methods across:
- `com.alexvanyo.composelife.database.ComposeLifeDatabase` & `$Companion`
- `com.alexvanyo.composelife.database.database.ComposeLifeDatabaseImpl` & `ComposeLifeDatabaseImplKt`
- `com.alexvanyo.composelife.database.DesktopComposeLifeDriver` & `$sqlDriver$2`
- `com.alexvanyo.composelife.database.DesktopComposeLifeDriverBindings` & `$DefaultImpls`
- `com.alexvanyo.composelife.database.di.ComposeLifeDriverLifecycle` & `$DefaultImpls`
and discharges `ComposeLife.Database.Contract.DriverLifecycleContract`.
-/

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode
open ComposeLife.Database.Contract

set_option maxRecDepth 4000

local instance : Jvm.HasDefaultIsZero dbBaseHooks := ⟨rfl⟩

def clsDesktopDriverBindings : String :=
  "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings"

/-- Layer-1 `invokespecial` dispatcher delegating `CellStateQueries.<init>`,
    `PatternCollectionQueries.<init>`, `ComposeLifeDatabase$Companion.<init>`,
    `DesktopComposeLifeDriver$sqlDriver$2.<init>`, `ComposeLifeDriverLifecycle.closeDriver`,
    and `DesktopComposeLifeDriverBindings.getBind` to their lifted bytecode. -/
def driverLayer1StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/CellStateQueries" =>
    match method, desc, st.stack with
    | "<init>", "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;)V",
        adapter :: drv :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 20 CellStateQueries_init_prog
          (initDbJvmState [(0, self), (1, drv), (2, adapter)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueries" =>
    match method, desc, st.stack with
    | "<init>", "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)V",
        adapter :: drv :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 20 PatternCollectionQueries_init_prog
          (initDbJvmState [(0, self), (1, drv), (2, adapter)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/ComposeLifeDatabase$Companion" =>
    match method, desc, st.stack with
    | "<init>", "()V", self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 10 ComposeLifeDatabase_Companion_init_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$sqlDriver$2" =>
    match method, desc, st.stack with
    | "<init>", "(Lkotlin/coroutines/Continuation;)V", cont :: .heapRef addr :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriver_sqlDriver_2_init_prog
          (initDbJvmState [(0, .heapRef addr), (1, cont)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        let jh' := endSt.jvmHeap.writeField addr "label" (.i32 0)
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := jh' })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/ComposeLifeDriverLifecycle" =>
    match method, desc, st.stack with
    | "closeDriver", "(Lkotlin/Lazy;)V", lazyDrv :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 25 ComposeLifeDriverLifecycle_closeDriver_prog
          (initDbJvmState [(0, self), (1, lazyDrv)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" =>
    match method, desc, st.stack with
    | "getBind",
        "(Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;)Lcom/alexvanyo/composelife/database/ComposeLifeDriver;",
        drv :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriverBindings_getBind_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dbBaseHooks.stepInvokeSpecial st cls method desc

def driverLayer1Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { dbBaseHooks with stepInvokeSpecial := driverLayer1StepInvokeSpecial }

/-- Layer-2 dispatcher delegating `ComposeLifeDatabaseImpl.<init>`,
    `DesktopComposeLifeDriver$sqlDriver$2.create/invokeSuspend`,
    `ComposeLifeDriverLifecycle.access$closeDriver$jd`, and
    `DesktopComposeLifeDriverBindings.access$getBind$jd` to their lifted bytecode. -/
def driverLayer2StepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/database/ComposeLifeDatabaseImpl" =>
    match method, desc, st.stack with
    | "<init>",
        "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)V",
        pcAdapter :: csAdapter :: drv :: self :: rest =>
      match Jvm.runJvmRes driverLayer1Hooks 35 ComposeLifeDatabaseImpl_init_prog
          (initDbJvmState [(0, self), (1, drv), (2, csAdapter), (3, pcAdapter)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => driverLayer1StepInvokeSpecial st cls method desc
  | _ => driverLayer1StepInvokeSpecial st cls method desc

def driverLayer2StepInvokeStatic (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/database/ComposeLifeDatabaseImplKt" =>
    match method, desc, st.stack with
    | "getSchema", "(Lkotlin/reflect/KClass;)Lapp/cash/sqldelight/db/SqlSchema;", kcls :: rest =>
      match Jvm.runJvmRes driverLayer1Hooks 15 ComposeLifeDatabaseImplKt_getSchema_prog
          (initDbJvmState [(0, kcls)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lkotlin/reflect/KClass;Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;",
        pcAdapter :: csAdapter :: drv :: kcls :: rest =>
      let h2 : Jvm.JvmHooks DbExt DbHeap :=
        { driverLayer1Hooks with stepInvokeSpecial := driverLayer2StepInvokeSpecial }
      match Jvm.runJvmRes h2 30 ComposeLifeDatabaseImplKt_newInstance_prog
          (initDbJvmState [(0, kcls), (1, drv), (2, csAdapter), (3, pcAdapter)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/di/ComposeLifeDriverLifecycle" =>
    match method, desc, st.stack with
    | "access$closeDriver$jd",
        "(Lcom/alexvanyo/composelife/database/di/ComposeLifeDriverLifecycle;Lkotlin/Lazy;)V",
        lazyDrv :: self :: rest =>
      match Jvm.runJvmRes driverLayer1Hooks 15 ComposeLifeDriverLifecycle_access_closeDriver_jd_prog
          (initDbJvmState [(0, self), (1, lazyDrv)] st.heap st.jvmHeap) with
      | some (.unit, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | _ => .inr none
    | _, _, _ => .inr none
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" =>
    match method, desc, st.stack with
    | "access$getBind$jd",
        "(Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings;Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;)Lcom/alexvanyo/composelife/database/ComposeLifeDriver;",
        drv :: self :: rest =>
      match Jvm.runJvmRes driverLayer1Hooks 15 DesktopComposeLifeDriverBindings_access_getBind_jd_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dbBaseHooks.stepInvokeStatic st cls method desc

def driverLayer2StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$sqlDriver$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: drv :: self :: rest =>
      match Jvm.runJvmRes driverLayer1Hooks 20 DesktopComposeLifeDriver_sqlDriver_2_create_prog
          (initDbJvmState [(0, self), (1, drv), (2, cont)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", res :: self :: rest =>
      match Jvm.runJvmRes dbBaseHooks 45 DesktopComposeLifeDriver_sqlDriver_2_invokeSuspend_prog
          (initDbJvmState [(0, self), (1, res)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => .inr none
  | _ => dbBaseHooks.stepInvokeVirtual st cls method desc

def driverLayer2Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { driverLayer1Hooks with
    stepInvokeSpecial := driverLayer2StepInvokeSpecial
    stepInvokeStatic := driverLayer2StepInvokeStatic
    stepInvokeVirtual := driverLayer2StepInvokeVirtual }

/-- Layer-3 dispatcher delegating `ComposeLifeDatabase$Companion.getSchema`,
    `ComposeLifeDatabase$Companion.invoke`, and `DesktopComposeLifeDriver$sqlDriver$2.invoke`
    to their lifted bytecode. -/
def driverLayer3StepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls with
  | "com/alexvanyo/composelife/database/ComposeLifeDatabase$Companion" =>
    match method, desc, st.stack with
    | "getSchema", "()Lapp/cash/sqldelight/db/SqlSchema;", self :: rest =>
      match Jvm.runJvmRes driverLayer2Hooks 15 ComposeLifeDatabase_Companion_getSchema_prog
          (initDbJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke",
        "(Lapp/cash/sqldelight/db/SqlDriver;Lcom/alexvanyo/composelife/database/CellState$Adapter;Lcom/alexvanyo/composelife/database/PatternCollection$Adapter;)Lcom/alexvanyo/composelife/database/ComposeLifeDatabase;",
        pcAdapter :: csAdapter :: drv :: self :: rest =>
      match Jvm.runJvmRes driverLayer2Hooks 30 ComposeLifeDatabase_Companion_invoke_prog
          (initDbJvmState [(0, self), (1, drv), (2, csAdapter), (3, pcAdapter)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => driverLayer2StepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/database/DesktopComposeLifeDriver$sqlDriver$2" =>
    match method, desc, st.stack with
    | "invoke",
        "(Lcom/eygraber/sqldelight/androidx/driver/AndroidxSqliteConfigurableDriver;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: drv :: self :: rest =>
      match Jvm.runJvmRes driverLayer2Hooks 20 DesktopComposeLifeDriver_sqlDriver_2_invoke_prog
          (initDbJvmState [(0, self), (1, drv), (2, cont)] st.heap st.jvmHeap) with
      | some (retVal, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := retVal :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => driverLayer2StepInvokeVirtual st cls method desc
  | _ => driverLayer2StepInvokeVirtual st cls method desc

def driverLayer3Hooks : Jvm.JvmHooks DbExt DbHeap :=
  { driverLayer2Hooks with stepInvokeVirtual := driverLayer3StepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero driverLayer1Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero driverLayer2Hooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero driverLayer3Hooks := ⟨rfl⟩

-- ============================================================================
-- 1. ComposeLifeDatabase & ComposeLifeDatabase$Companion & ComposeLifeDatabaseImpl* (11 methods)
-- ============================================================================

theorem composeLifeDatabase_companion_init_equiv (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsComposeLifeDatabaseCompanion [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 ComposeLifeDatabase_Companion_init_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.unit, endSt) := by
  jvm_prove

theorem composeLifeDatabase_companion_clinit_equiv (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer1Hooks 15 ComposeLifeDatabase_Companion_clinit_prog
        (initDbJvmState [] hp {}) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsComposeLifeDatabaseCompanion "$$INSTANCE" = some (.heapRef 0) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsComposeLifeDatabaseCompanion []) := by
  jvm_prove

theorem composeLifeDatabase_clinit_equiv (compVal : DbVal) (hp : DbHeap) :
    let jh0 := ({} : Jvm.JvmHeap DbExt).setStatic clsComposeLifeDatabaseCompanion "$$INSTANCE" compVal
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 ComposeLifeDatabase_clinit_prog
        (initDbJvmState [] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsComposeLifeDatabase "Companion" = some compVal := by
  jvm_prove

theorem composeLifeDatabaseImplKt_getSchema_equiv (cls : String) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer1Hooks 15 ComposeLifeDatabaseImplKt_getSchema_prog
        (initDbJvmState [(0, .ext (.kclass cls))] hp {}) =
        some (.ext .databaseSchema, endSt) := by
  jvm_prove

theorem composeLifeDatabase_companion_getSchema_equiv (selfVal : DbVal) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer2Hooks 15 ComposeLifeDatabase_Companion_getSchema_prog
        (initDbJvmState [(0, selfVal)] hp {}) =
        some (.ext .databaseSchema, endSt) := by
  jvm_prove

theorem composeLifeDatabase_companion_allTableNames_equiv (selfVal : DbVal) (hp : DbHeap) :
    ∃ listAddr arrAddr endSt,
      Jvm.runJvmRes dbBaseHooks 25 ComposeLifeDatabase_Companion_allTableNames_prog
        (initDbJvmState [(0, selfVal)] hp {}) =
        some (.heapRef listAddr, endSt) ∧
      endSt.jvmHeap.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]) ∧
      endSt.jvmHeap.get? arrAddr =
        some (.objArray "java/lang/String" #[.str "cellState", .str "patternCollection"]) := by
  refine ⟨1, 0, ?_⟩
  jvm_prove

theorem composeLifeDatabaseImpl_init_equiv
    (drvId : Nat) (csAdapterId pcAdapterId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsComposeLifeDatabaseImpl [])).2
    let jh1 := (jh0.alloc (.instance clsCellStateAdapter
      [("idAdapter", .ext (.columnAdapter csAdapterId)),
       ("patternCollectionIdAdapter", .ext (.columnAdapter pcAdapterId))])).2
    let jh2 := (jh1.alloc (.instance clsPatternCollectionAdapter
      [("idAdapter", .ext (.columnAdapter pcAdapterId)),
       ("lastSuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId)),
       ("lastUnsuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes driverLayer1Hooks 35 ComposeLifeDatabaseImpl_init_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, .ext (.sqlDriver drvId)),
           (2, .heapRef 1), (3, .heapRef 2)] hp jh2) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "cellStateQueries" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "patternCollectionQueries" = some (.heapRef 4) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsCellStateQueries
        [("cellStateAdapter", .heapRef 1), ("driver", .ext (.sqlDriver drvId))]) ∧
      endSt.jvmHeap.get? 4 = some (.instance clsPatternCollectionQueries
        [("patternCollectionAdapter", .heapRef 2), ("driver", .ext (.sqlDriver drvId))]) := by
  jvm_prove

theorem composeLifeDatabaseImpl_getCellStateQueries_equiv
    (qVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsComposeLifeDatabaseImpl [("cellStateQueries", qVal)])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 ComposeLifeDatabaseImpl_getCellStateQueries_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (qVal, endSt) := by
  jvm_prove

theorem composeLifeDatabaseImpl_getPatternCollectionQueries_equiv
    (qVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsComposeLifeDatabaseImpl [("patternCollectionQueries", qVal)])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 ComposeLifeDatabaseImpl_getPatternCollectionQueries_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (qVal, endSt) := by
  jvm_prove

theorem composeLifeDatabaseImplKt_newInstance_equiv
    (drvId csAdapterId pcAdapterId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter
      [("idAdapter", .ext (.columnAdapter csAdapterId)),
       ("patternCollectionIdAdapter", .ext (.columnAdapter pcAdapterId))])).2
    let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter
      [("idAdapter", .ext (.columnAdapter pcAdapterId)),
       ("lastSuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId)),
       ("lastUnsuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes driverLayer2Hooks 30 ComposeLifeDatabaseImplKt_newInstance_prog
        (initDbJvmState
          [(0, .ext (.kclass clsComposeLifeDatabase)), (1, .ext (.sqlDriver drvId)),
           (2, .heapRef 0), (3, .heapRef 1)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellStateQueries" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "patternCollectionQueries" = some (.heapRef 4) := by
  jvm_prove

theorem composeLifeDatabase_companion_invoke_equiv
    (selfVal : DbVal) (drvId csAdapterId pcAdapterId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateAdapter
      [("idAdapter", .ext (.columnAdapter csAdapterId)),
       ("patternCollectionIdAdapter", .ext (.columnAdapter pcAdapterId))])).2
    let jh1 := (jh0.alloc (.instance clsPatternCollectionAdapter
      [("idAdapter", .ext (.columnAdapter pcAdapterId)),
       ("lastSuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId)),
       ("lastUnsuccessfulSynchronizationTimestampAdapter", .ext (.columnAdapter csAdapterId))])).2
    ∃ endSt,
      Jvm.runJvmRes driverLayer2Hooks 30 ComposeLifeDatabase_Companion_invoke_prog
        (initDbJvmState
          [(0, selfVal), (1, .ext (.sqlDriver drvId)),
           (2, .heapRef 0), (3, .heapRef 1)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "cellStateQueries" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 2) "patternCollectionQueries" = some (.heapRef 4) := by
  jvm_prove

-- ============================================================================
-- 2. DesktopComposeLifeDriver & $sqlDriver$2 & Bindings (14 methods)
-- ============================================================================

theorem desktopComposeLifeDriver_sqlDriver_2_init_equiv
    (contId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDesktopDriverSqlDriver2 [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriver_sqlDriver_2_init_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.unit, endSt) := by
  jvm_prove

theorem desktopComposeLifeDriver_sqlDriver_2_create_equiv
    (selfVal : DbVal) (drvId contId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer1Hooks 20 DesktopComposeLifeDriver_sqlDriver_2_create_prog
        (initDbJvmState
          [(0, selfVal), (1, .ext (.configurableDriver drvId)), (2, .ext (.continuation contId))] hp {}) =
        some (.heapRef 0, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance clsDesktopDriverSqlDriver2
          [("L$0", .ext (.configurableDriver drvId)), ("label", .i32 0)]) := by
  jvm_prove

/-- `DesktopComposeLifeDriver$sqlDriver$2.invokeSuspend` enables foreign key constraints
    (`setForeignKeyConstraintsEnabled(true)`) on the configurable driver and returns `Unit`
    when the suspend call completes synchronously. -/
theorem desktopComposeLifeDriver_sqlDriver_2_invokeSuspend_sync_equiv
    (drvId : Nat) (hp : DbHeap) (hfk : hp.fkReturnsSuspended = false) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsDesktopDriverSqlDriver2
        [("label", .i32 0), ("L$0", .ext (.configurableDriver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 45 DesktopComposeLifeDriver_sqlDriver_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.foreignKeysEnabled = hp.foreignKeysEnabled ++ [(drvId, true)] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) := by
  cases hp with
  | mk ops rowId pI fI hI awS insS updS txR clD lgC fkE fkS pVals =>
    dsimp only at hfk; subst hfk
    jvm_prove

/-- When `setForeignKeyConstraintsEnabled(true)` suspends, `invokeSuspend` returns
    `COROUTINE_SUSPENDED` after recording the foreign-key enable call and advancing `label := 1`. -/
theorem desktopComposeLifeDriver_sqlDriver_2_invokeSuspend_suspended_equiv
    (drvId : Nat) (hp : DbHeap) (hfk : hp.fkReturnsSuspended = true) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsDesktopDriverSqlDriver2
        [("label", .i32 0), ("L$0", .ext (.configurableDriver drvId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 45 DesktopComposeLifeDriver_sqlDriver_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.foreignKeysEnabled = hp.foreignKeysEnabled ++ [(drvId, true)] ∧
      endSt.jvmHeap.readField? (.heapRef 0) "label" = some (.i32 1) := by
  cases hp with
  | mk ops rowId pI fI hI awS insS updS txR clD lgC fkE fkS pVals =>
    dsimp only at hfk; subst hfk
    jvm_prove

/-- Resuming `DesktopComposeLifeDriver$sqlDriver$2.invokeSuspend` at `label = 1` returns `Unit`. -/
theorem desktopComposeLifeDriver_sqlDriver_2_invokeSuspend_resume_equiv
    (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsDesktopDriverSqlDriver2 [("label", .i32 1), ("L$0", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 DesktopComposeLifeDriver_sqlDriver_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.ext .unit, endSt) := by
  jvm_prove

/-- Invalid `label` in `DesktopComposeLifeDriver$sqlDriver$2.invokeSuspend` throws `IllegalStateException`. -/
theorem desktopComposeLifeDriver_sqlDriver_2_invokeSuspend_invalid_label_throws
    (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsDesktopDriverSqlDriver2 [("label", .i32 2), ("L$0", .null)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 30
        DesktopComposeLifeDriver_sqlDriver_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext .unit)] hp jh0) =
        some (.thrown (.heapRef 1), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "message" =
        some (.str "call to 'resume' before 'invoke' with coroutine") := by
  jvm_prove

theorem desktopComposeLifeDriver_sqlDriver_2_invoke_equiv
    (selfVal : DbVal) (drvId contId : Nat) (hp : DbHeap) (hfk : hp.fkReturnsSuspended = false) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer2Hooks 20 DesktopComposeLifeDriver_sqlDriver_2_invoke_prog
        (initDbJvmState
          [(0, selfVal), (1, .ext (.configurableDriver drvId)), (2, .ext (.continuation contId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.foreignKeysEnabled = hp.foreignKeysEnabled ++ [(drvId, true)] := by
  cases hp with
  | mk ops rowId pI fI hI awS insS updS txR clD lgC fkE fkS pVals =>
    dsimp only at hfk; subst hfk
    jvm_prove

theorem desktopComposeLifeDriver_sqlDriver_2_invoke_1_equiv
    (selfVal : DbVal) (drvId contId : Nat) (hp : DbHeap) (hfk : hp.fkReturnsSuspended = false) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer3Hooks 20 DesktopComposeLifeDriver_sqlDriver_2_invoke_1_prog
        (initDbJvmState
          [(0, selfVal), (1, .ext (.configurableDriver drvId)), (2, .ext (.continuation contId))] hp {}) =
        some (.ext .unit, endSt) ∧
      endSt.heap.foreignKeysEnabled = hp.foreignKeysEnabled ++ [(drvId, true)] := by
  cases hp with
  | mk ops rowId pI fI hI awS insS updS txR clD lgC fkE fkS pVals =>
    dsimp only at hfk; subst hfk
    jvm_prove

theorem desktopComposeLifeDriver_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 DesktopComposeLifeDriver_clinit_prog (initDbJvmState [] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsDesktopComposeLifeDriver "$stable" = some (.i32 8) := by
  jvm_prove

theorem desktopComposeLifeDriver_awaitDriverReady_equiv (selfVal contVal : DbVal)
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hclean : jh.getStatic? "kotlin/Unit" "INSTANCE" = none) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 DesktopComposeLifeDriver_awaitDriverReady_prog
        (initDbJvmState [(0, selfVal), (1, contVal)] hp jh) = some (.ext .unit, endSt) := by
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, DesktopComposeLifeDriver_awaitDriverReady_prog]
  rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp)
    (by unfold Jvm.stepInstr; dsimp only; rw [hclean]; rfl) rfl]
  jvm_auto_step

theorem desktopComposeLifeDriver_getSqlDriver_equiv (drvVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsDesktopComposeLifeDriver [("sqlDriver", drvVal)])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 DesktopComposeLifeDriver_getSqlDriver_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (drvVal, endSt) := by
  jvm_prove

theorem desktopComposeLifeDriver_sqlDriver_lambda_0_equiv
    (dispId : Nat) (parallelism : UInt32) (unusedStr : String) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 DesktopComposeLifeDriver_sqlDriver_lambda_0_prog
        (initDbJvmState [(0, .ext (.dispatchers dispId)), (1, .i32 parallelism), (2, .str unusedStr)] hp jh) =
        some (.ext (.coroutineDispatcher parallelism), endSt) := by
  jvm_prove

/-- `DesktopComposeLifeDriver.<init>` constructs an in-memory `AndroidxSqliteDriver` backed by
    `BundledSQLiteDriver`, `ComposeLifeDatabase.Schema`, WAL `MultipleReadersSingleWriter`
    concurrency model dispatching through `sqlDriver$lambda$0`, and `onConfigure` enabling
    foreign-key constraints. -/
theorem desktopComposeLifeDriver_init_equiv (dispId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsDesktopComposeLifeDriver [])).2
    let jh1 := jh0.setStatic clsComposeLifeDatabase "Companion" (.heapRef 99)
    ∃ endSt,
      Jvm.runJvmRes driverLayer3Hooks 60 DesktopComposeLifeDriver_init_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.dispatchers dispId))] hp jh1) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "sqlDriver" = some (.heapRef 1) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "databaseType" = some (.ext .memoryDatabaseType) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "schema" = some (.ext .databaseSchema) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "configuration" = some (.heapRef 3) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "onConfigure" = some (.heapRef 5) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "concurrencyModel" = some (.heapRef 4) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "isWal" = some (.i32 1) ∧
      endSt.jvmHeap.readField? (.heapRef 4) "dispatcherProvider" =
        some (.ext (.lambda2 "sqlDriver$lambda$0" dispId)) := by
  jvm_prove

private def driverThrowHookOnGetBind : Jvm.JvmThrowHook DbExt DbHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokespecial "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" "getBind" _,
        drv :: self :: _ =>
      match Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
          DesktopComposeLifeDriverBindings_getBind_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (.thrown exc, endSt) => some (exc, endSt.jvmHeap, endSt.heap)
      | _ => none
    | .invokestatic "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" "access$getBind$jd" _,
        drv :: self :: _ =>
      match Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
          DesktopComposeLifeDriverBindings_getBind_prog
          (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
      | some (.thrown exc, endSt) => some (exc, endSt.jvmHeap, endSt.heap)
      | _ => none
    | _, _ => none

theorem desktopComposeLifeDriverBindings_getBind_throws (drvId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] (fun _ _ => none) 15
        DesktopComposeLifeDriverBindings_getBind_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_prove

theorem desktopComposeLifeDriverBindings_access_getBind_jd_throws (drvId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] driverThrowHookOnGetBind 15
        DesktopComposeLifeDriverBindings_access_getBind_jd_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_prove

theorem desktopComposeLifeDriverBindings_defaultImpls_getBind_throws (drvId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dbBaseHooks [] driverThrowHookOnGetBind 15
        DesktopComposeLifeDriverBindings_DefaultImpls_getBind_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_prove

theorem desktopComposeLifeDriverBindings_defaultImpls_getBind_annotations_equiv
    (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 5 DesktopComposeLifeDriverBindings_DefaultImpls_getBind_annotations_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_prove

private def driverGetBindForwardHooks1 : Jvm.JvmHooks DbExt DbHeap :=
  { dbBaseHooks with
    stepInvokeSpecial := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" =>
        match method, desc, st.stack with
        | "getBind",
            "(Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;)Lcom/alexvanyo/composelife/database/ComposeLifeDriver;",
            drv :: _self :: rest =>
          .inl (some { st with pc := st.pc + 1, stack := drv :: rest })
        | _, _, _ => dbBaseHooks.stepInvokeSpecial st cls method desc
      | _ => dbBaseHooks.stepInvokeSpecial st cls method desc }

private def driverGetBindForwardHooks2 : Jvm.JvmHooks DbExt DbHeap :=
  { driverGetBindForwardHooks1 with
    stepInvokeStatic := fun st cls method desc =>
      match cls with
      | "com/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings" =>
        match method, desc, st.stack with
        | "access$getBind$jd",
            "(Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriverBindings;Lcom/alexvanyo/composelife/database/DesktopComposeLifeDriver;)Lcom/alexvanyo/composelife/database/ComposeLifeDriver;",
            drv :: self :: rest =>
          match Jvm.runJvmRes driverGetBindForwardHooks1 10
              DesktopComposeLifeDriverBindings_access_getBind_jd_prog
              (initDbJvmState [(0, self), (1, drv)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some { st with
              pc := st.pc + 1
              stack := retVal :: rest
              heap := endSt.heap
              jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => driverGetBindForwardHooks1.stepInvokeStatic st cls method desc
      | _ => driverGetBindForwardHooks1.stepInvokeStatic st cls method desc }

local instance : Jvm.HasDefaultIsZero driverGetBindForwardHooks1 := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero driverGetBindForwardHooks2 := ⟨rfl⟩

theorem desktopComposeLifeDriverBindings_access_getBind_jd_forwards (drvId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverGetBindForwardHooks1 10
        DesktopComposeLifeDriverBindings_access_getBind_jd_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.ext (.composeLifeDriver drvId), endSt) := by
  jvm_prove

theorem desktopComposeLifeDriverBindings_defaultImpls_getBind_forwards (drvId : Nat) (hp : DbHeap) :
    ∃ endSt,
      Jvm.runJvmRes driverGetBindForwardHooks2 15
        DesktopComposeLifeDriverBindings_DefaultImpls_getBind_prog
        (initDbJvmState [(0, .heapRef 99), (1, .ext (.composeLifeDriver drvId))] hp {}) =
        some (.ext (.composeLifeDriver drvId), endSt) := by
  jvm_prove

-- ============================================================================
-- 3. ComposeLifeDriverLifecycle & $DefaultImpls (3 methods)
-- ============================================================================

/-- **Safety Theorem (No Spurious Initialization on Shutdown)**:
    When `composeLifeDriver.isInitialized()` is `false`, `ComposeLifeDriverLifecycle.closeDriver`
    returns immediately without calling `getValue()` and without closing any `SqlDriver`. -/
theorem composeLifeDriverLifecycle_closeDriver_uninitialized_equiv
    (selfVal : DbVal) (drvId : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 ComposeLifeDriverLifecycle_closeDriver_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.lazyDriver false drvId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.closedDrivers = hp.closedDrivers ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls := by
  jvm_prove

/-- **Liveness Theorem (Clean Driver Shutdown)**:
    When `composeLifeDriver.isInitialized()` is `true`, `ComposeLifeDriverLifecycle.closeDriver`
    reads the initialized `ComposeLifeDriver` via `getValue()`, obtains its `sqlDriver`, and
    closes it cleanly. -/
theorem composeLifeDriverLifecycle_closeDriver_initialized_equiv
    (selfVal : DbVal) (drvId : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 25 ComposeLifeDriverLifecycle_closeDriver_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.lazyDriver true drvId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.closedDrivers = hp.closedDrivers ++ [drvId] ∧
      endSt.heap.lazyGetValueCalls = hp.lazyGetValueCalls + 1 := by
  jvm_prove

theorem composeLifeDriverLifecycle_access_closeDriver_jd_equiv
    (selfVal : DbVal) (isInit : Bool) (drvId : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer1Hooks 15 ComposeLifeDriverLifecycle_access_closeDriver_jd_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.lazyDriver isInit drvId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.closedDrivers =
        (if isInit then hp.closedDrivers ++ [drvId] else hp.closedDrivers) ∧
      endSt.heap.lazyGetValueCalls =
        (if isInit then hp.lazyGetValueCalls + 1 else hp.lazyGetValueCalls) := by
  cases isInit <;> jvm_prove

theorem composeLifeDriverLifecycle_defaultImpls_closeDriver_equiv
    (selfVal : DbVal) (isInit : Bool) (drvId : Nat) (hp : DbHeap) (jh : Jvm.JvmHeap DbExt) :
    ∃ endSt,
      Jvm.runJvmRes driverLayer2Hooks 15 ComposeLifeDriverLifecycle_DefaultImpls_closeDriver_prog
        (initDbJvmState [(0, selfVal), (1, .ext (.lazyDriver isInit drvId))] hp jh) =
        some (.unit, endSt) ∧
      endSt.heap.closedDrivers =
        (if isInit then hp.closedDrivers ++ [drvId] else hp.closedDrivers) ∧
      endSt.heap.lazyGetValueCalls =
        (if isInit then hp.lazyGetValueCalls + 1 else hp.lazyGetValueCalls) := by
  cases isInit <;> jvm_prove

/-- Discharge of `ComposeLife.Database.Contract.DriverLifecycleContract` against compiled
    `ComposeLifeDriverLifecycle.class` JVM bytecode. -/
theorem composeLifeDriverLifecycle_contract (selfVal : DbVal) :
    DriverLifecycleContract
      (Ext := DbExt) (Heap := DbHeap)
      DbHeap.closedDrivers DbHeap.lazyGetValueCalls
      (fun isInit drvId jh hp =>
        (Jvm.runJvmRes dbBaseHooks 25 ComposeLifeDriverLifecycle_closeDriver_prog
          (initDbJvmState [(0, selfVal), (1, .ext (.lazyDriver isInit drvId))] hp jh)).map
          (fun (v, s) => (v, s.jvmHeap, s.heap))) where
  uninitializedNoOp := fun drvId jh hp => by
    obtain ⟨endSt, hrun, hcl, hgv⟩ :=
      composeLifeDriverLifecycle_closeDriver_uninitialized_equiv selfVal drvId hp jh
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun], hcl, hgv⟩
  initializedCloses := fun drvId jh hp => by
    obtain ⟨endSt, hrun, hcl, hgv⟩ :=
      composeLifeDriverLifecycle_closeDriver_initialized_equiv selfVal drvId hp jh
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun], hcl, hgv⟩

end Database.KotlinJvmVerification

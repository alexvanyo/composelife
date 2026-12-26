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

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode

set_option maxRecDepth 4000

/-- 2-level `invokevirtual` dispatcher for data-class `copy` and Metro DI factories. -/
def modelsStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/model/CellStateMetadata" =>
    match method, desc, st.stack with
    | "copy-3GY58TQ",
        "(Lcom/alexvanyo/composelife/database/CellStateId;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;)Lcom/alexvanyo/composelife/data/model/CellStateMetadata;",
        pcId :: auto :: gen :: descStr :: name :: idVal :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 30 CellStateMetadata_copy_prog
          (initDataJvmState
            [(0, self), (1, idVal), (2, name), (3, descStr), (4, gen), (6, auto), (7, pcId)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/model/PatternCollection" =>
    match method, desc, st.stack with
    | "copy-rEf0a3g",
        "(JLjava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Z)Lcom/alexvanyo/composelife/data/model/PatternCollection;",
        isSync :: failMsg :: errTs :: okTs :: url :: idVal :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 30 PatternCollection_copy_prog
          (initDataJvmState
            [(0, self), (1, idVal), (3, url), (4, okTs), (5, errTs), (6, failMsg), (7, isSync)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/model/SaveableCellState" =>
    match method, desc, st.stack with
    | "copy",
        "(Lcom/alexvanyo/composelife/model/CellState;Lcom/alexvanyo/composelife/data/model/CellStateMetadata;)Lcom/alexvanyo/composelife/data/model/SaveableCellState;",
        md :: cs :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 30 SaveableCellState_copy_prog
          (initDataJvmState [(0, self), (1, cs), (2, md)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory;",
        p7 :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 50 CellStateRepositoryImpl_MetroFactory_Companion_create_prog
          (initDataJvmState
            [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, p6), (7, p7)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;)Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;",
        a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 50 CellStateRepositoryImpl_MetroFactory_Companion_newInstance_prog
          (initDataJvmState
            [(0, self), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;", self :: rest =>
      let h1 : Jvm.JvmHooks DataExt DataHeap :=
        { dataBaseHooks with stepInvokeVirtual := fun st' c m d =>
            match c with
            | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$MetroFactory$Companion" =>
              match m, d, st'.stack with
              | "newInstance",
                  "(Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;)Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;",
                  a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: s0 :: r0 =>
                match Jvm.runJvmRes dataBaseHooks 50 CellStateRepositoryImpl_MetroFactory_Companion_newInstance_prog
                    (initDataJvmState
                      [(0, s0), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7)]
                      st'.heap st'.jvmHeap) with
                | some (rv, e) =>
                  .inl (some { st' with pc := st'.pc + 1, stack := rv :: r0, heap := e.heap, jvmHeap := e.jvmHeap })
                | none => .inr none
              | _, _, _ => dataBaseHooks.stepInvokeVirtual st' c m d
            | _ => dataBaseHooks.stepInvokeVirtual st' c m d }
      match Jvm.runJvmRes h1 60 CellStateRepositoryImpl_MetroFactory_invoke_prog
          (initDataJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory$Companion" =>
    match method, desc, st.stack with
    | "create",
        "(Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;Ldev/zacsweers/metro/Provider;)Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory;",
        p8 :: p7 :: p6 :: p5 :: p4 :: p3 :: p2 :: p1 :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_MetroFactory_Companion_create_prog
          (initDataJvmState
            [(0, self), (1, p1), (2, p2), (3, p3), (4, p4), (5, p5), (6, p6), (7, p7), (8, p8)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "newInstance",
        "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;Lkotlin/Lazy;)Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;",
        a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_MetroFactory_Companion_newInstance_prog
          (initDataJvmState
            [(0, self), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7), (8, a8)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory" =>
    match method, desc, st.stack with
    | "invoke", "()Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;", self :: rest =>
      let h1 : Jvm.JvmHooks DataExt DataHeap :=
        { dataBaseHooks with stepInvokeVirtual := fun st' c m d =>
            match c with
            | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$MetroFactory$Companion" =>
              match m, d, st'.stack with
              | "newInstance",
                  "(Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lkotlin/Lazy;Lcom/alexvanyo/composelife/logging/Logger;Lkotlin/time/Clock;Lkotlin/Lazy;)Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;",
                  a8 :: a7 :: a6 :: a5 :: a4 :: a3 :: a2 :: a1 :: s0 :: r0 =>
                match Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_MetroFactory_Companion_newInstance_prog
                    (initDataJvmState
                      [(0, s0), (1, a1), (2, a2), (3, a3), (4, a4), (5, a5), (6, a6), (7, a7), (8, a8)]
                      st'.heap st'.jvmHeap) with
                | some (rv, e) =>
                  .inl (some { st' with pc := st'.pc + 1, stack := rv :: r0, heap := e.heap, jvmHeap := e.jvmHeap })
                | none => .inr none
              | _, _, _ => dataBaseHooks.stepInvokeVirtual st' c m d
            | _ => dataBaseHooks.stepInvokeVirtual st' c m d }
      match Jvm.runJvmRes h1 70 PatternCollectionRepositoryImpl_MetroFactory_invoke_prog
          (initDataJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | _ => dataBaseHooks.stepInvokeVirtual st cls method desc

/-- 2-level `invokestatic` dispatcher for bindings `$DefaultImpls` delegating to `access$*`. -/
def modelsStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplBindings" =>
    match method, desc, st.stack with
    | "access$getBind$jd",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImplBindings;Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/data/CellStateRepository;",
        impl :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImplBindings_access_getBind_jd_prog
          (initDataJvmState [(0, self), (1, impl)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImplBindings" =>
    match method, desc, st.stack with
    | "access$getBind$jd",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImplBindings;Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/data/PatternCollectionRepository;",
        impl :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImplBindings_access_getBind_jd_prog
          (initDataJvmState [(0, self), (1, impl)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$getBindIntoUpdatable$jd",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImplBindings;Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;)Lcom/alexvanyo/composelife/updatable/Updatable;",
        impl :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImplBindings_access_getBindIntoUpdatable_jd_prog
          (initDataJvmState [(0, self), (1, impl)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | _ => dataBaseHooks.stepInvokeStatic st cls method desc

def modelsDispatchHooks : Jvm.JvmHooks DataExt DataHeap :=
  { dataBaseHooks with
    stepInvokeVirtual := modelsStepInvokeVirtual
    stepInvokeStatic := modelsStepInvokeStatic }

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero modelsDispatchHooks := ⟨rfl⟩

/-- Zero-materialization 2-step chaining helper for composing consecutive lifted JVM executions
(e.g. `MetroFactory.create → invoke` and `autosaveCellState → getAutosavedCellState`). -/
theorem runJvmRes_chain_of_fast {α : Type}
    (h1 : Jvm.JvmHooks DataExt DataHeap) (f1 : Nat) (p1 : List JvmInstr) (st0 : DataState) (v1 : DataVal)
    (h2 : Jvm.JvmHooks DataExt DataHeap) (f2 : Nat) (p2 : List JvmInstr)
    (mkSt2 : DataState → DataState) (v2 : DataVal) (proj : DataState → α) (expected : α)
    (hpc1 : st0.pc = 0) (hpc2 : ∀ s, (mkSt2 s).pc = 0)
    (hFast : ((Jvm.runJvmResFast h1 f1 p1 0 p1 st0).bind fun (r1, s1) =>
        (Jvm.runJvmResFast h2 f2 p2 0 p2 (mkSt2 s1)).map fun (r2, s2) =>
          (r1, r2, proj s2)) = some (v1, v2, expected)) :
    ∃ s1 s2,
      Jvm.runJvmRes h1 f1 p1 st0 = some (v1, s1) ∧
      Jvm.runJvmRes h2 f2 p2 (mkSt2 s1) = some (v2, s2) ∧
      proj s2 = expected := by
  cases hr1 : Jvm.runJvmResFast h1 f1 p1 0 p1 st0 with
  | none => rw [hr1] at hFast; cases hFast
  | some p =>
    rcases p with ⟨r1, s1⟩
    rw [hr1] at hFast
    simp only [Option.bind_some] at hFast
    cases hr2 : Jvm.runJvmResFast h2 f2 p2 0 p2 (mkSt2 s1) with
    | none => rw [hr2] at hFast; cases hFast
    | some q =>
      rcases q with ⟨r2, s2⟩
      rw [hr2] at hFast
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hFast
      rcases hFast with ⟨rfl, rfl, rfl⟩
      exact ⟨s1, s2,
        Jvm.runJvmRes_of_runJvmResFast0 h1 f1 p1 st0 (r1, s1) hpc1 hr1,
        Jvm.runJvmRes_of_runJvmResFast0 h2 f2 p2 (mkSt2 s1) (r2, s2) (hpc2 s1) hr2,
        rfl⟩

/-! ### `CellStateMetadata` (20 methods) -/

def mkMetadataHeap (name desc : String) (gen : UInt64) (auto : UInt32) : Jvm.JvmHeap DataExt :=
  let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateId [("value", .i64 7)])).2
  let jh1 := (jh0.allocFast (.instance clsPatternCollectionId [("value", .i64 9)])).2
  (jh1.allocFast (.instance clsCellStateMetadata
    [("id", .heapRef 0), ("name", .str name), ("description", .str desc),
     ("generation", .i64 gen), ("wasAutosaved", .i32 auto), ("patternCollectionId", .heapRef 1)])).2

theorem cellStateMetadata_init_equiv (name desc : String) (gen : UInt64) (auto : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateMetadata [])).2
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 30 CellStateMetadata_init_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .null), (2, .str name), (3, .str desc),
           (4, .i64 gen), (6, .i32 auto), (7, .null)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "generation" = some (.i64 gen) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem cellStateMetadata_init_1_equiv (name desc : String) (gen : UInt64) (auto : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateMetadata [])).2
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 20 CellStateMetadata_init_1_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .null), (2, .str name), (3, .str desc),
           (4, .i64 gen), (6, .i32 auto), (7, .null), (8, .ext .defaultMarker)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "name" = some (.str name) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateMetadata_getters_and_components_equiv (name desc : String) (gen : UInt64) (auto : UInt32) :
    let jh := mkMetadataHeap name desc gen auto
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getId_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.heapRef 0, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getName_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.str name, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getDescription_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.str desc, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getGeneration_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.i64 gen, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getWasAutosaved_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.i32 auto, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_getPatternCollectionId_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component1_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.heapRef 0, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component2_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.str name, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component3_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.str desc, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component4_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.i64 gen, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component5_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.i32 auto, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_component6_prog (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.heapRef 1, e)) := by
  dsimp only [mkMetadataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step)

theorem cellStateMetadata_copy_equiv (name desc : String) (gen : UInt64) (auto : UInt32) :
    let jh := mkMetadataHeap name desc gen auto
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 25 CellStateMetadata_copy_prog
        (initDataJvmState
          [(0, .heapRef 2), (1, .heapRef 0), (2, .str name), (3, .str desc),
           (4, .i64 gen), (6, .i32 auto), (7, .heapRef 1)] {} jh) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "name" = some (.str name) := by
  dsimp only [mkMetadataHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateMetadata_copy_default_equiv (name desc : String) (gen : UInt64) (auto : UInt32) :
    let jh := mkMetadataHeap name desc gen auto
    ∃ endSt,
      Jvm.runJvmRes modelsDispatchHooks 60 CellStateMetadata_copy_3GY58TQ_default_prog
        (initDataJvmState
          [(0, .heapRef 2), (1, .null), (2, .null), (3, .null),
           (4, .i64 0), (6, .i32 0), (7, .null), (8, .i32 63), (9, .null)] {} jh) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 3) "name" = some (.str name) := by
  dsimp only [mkMetadataHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem cellStateMetadata_toString_hashCode_equals_clinit_equiv :
    let jh := mkMetadataHeap "Glider" "Ship" 42 1
    (∃ s e, Jvm.runJvmRes dataBaseHooks 25 CellStateMetadata_toString_prog
      (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.str s, e)) ∧
    (∃ h e, Jvm.runJvmRes dataBaseHooks 80 CellStateMetadata_hashCode_prog
      (initDataJvmState [(0, .heapRef 2)] {} jh) = some (.i32 h, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 60 CellStateMetadata_equals_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 2)] {} jh) = some (.i32 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateMetadata_clinit_prog
      (initDataJvmState [] {} jh) = some (.unit, e)) := by
  dsimp only [mkMetadataHeap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨"CellStateMetadata(id=CellStateId(value=7), name=Glider, description=Ship, generation=42, wasAutosaved=true, patternCollectionId=PatternCollectionId(value=9))", ?_⟩
    jvm_prove
  · refine ⟨((((((7 : UInt32) * 31 + Jvm.javaStringHashCode "Glider") * 31 + Jvm.javaStringHashCode "Ship") * 31 + 42) * 31 + 1231) * 31 + 9), ?_⟩
    jvm_prove
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `PatternCollection` (20 methods) -/

def mkPatternCollectionHeap (id : UInt64) (url : String) (isSync : UInt32) : Jvm.JvmHeap DataExt :=
  (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPatternCollection
    [("id", .i64 id), ("sourceUrl", .str url),
     ("lastSuccessfulSynchronizationTimestamp", .ext (.instant 100)),
     ("lastUnsuccessfulSynchronizationTimestamp", .null),
     ("synchronizationFailureMessage", .null),
     ("isSynchronizing", .i32 isSync)])).2

theorem patternCollection_init_equiv (id : UInt64) (url : String) (isSync : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPatternCollection [])).2
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 30 PatternCollection_init_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .i64 id), (3, .str url), (4, .ext (.instant 100)),
           (5, .null), (6, .null), (7, .i32 isSync)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "sourceUrl" = some (.str url) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem patternCollection_init_1_equiv (id : UInt64) (url : String) (isSync : UInt32) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPatternCollection [])).2
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 20 PatternCollection_init_1_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .i64 id), (3, .str url), (4, .ext (.instant 100)),
           (5, .null), (6, .null), (7, .i32 isSync), (8, .ext .defaultMarker)] {} jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "sourceUrl" = some (.str url) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem patternCollection_getters_and_components_equiv (id : UInt64) (url : String) (isSync : UInt32) :
    let jh := mkPatternCollectionHeap id url isSync
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_getId_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.i64 id, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_getSourceUrl_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.str url, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_getLastSuccessfulSynchronizationTimestamp_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.ext (.instant 100), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_getLastUnsuccessfulSynchronizationTimestamp_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.null, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_getSynchronizationFailureMessage_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.null, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_isSynchronizing_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.i32 isSync, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component1_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.i64 id, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component2_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.str url, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component3_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.ext (.instant 100), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component4_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.null, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component5_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.null, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollection_component6_prog (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.i32 isSync, e)) := by
  dsimp only [mkPatternCollectionHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step)

theorem patternCollection_copy_equiv (id : UInt64) (url : String) (isSync : UInt32) :
    let jh := mkPatternCollectionHeap id url isSync
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 25 PatternCollection_copy_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .i64 id), (3, .str url), (4, .ext (.instant 100)),
           (5, .null), (6, .null), (7, .i32 isSync)] {} jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "sourceUrl" = some (.str url) := by
  dsimp only [mkPatternCollectionHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem patternCollection_copy_default_equiv (id : UInt64) (url : String) (isSync : UInt32) :
    let jh := mkPatternCollectionHeap id url isSync
    ∃ endSt,
      Jvm.runJvmRes modelsDispatchHooks 60 PatternCollection_copy_rEf0a3g_default_prog
        (initDataJvmState
          [(0, .heapRef 0), (1, .i64 0), (3, .null), (4, .null),
           (5, .null), (6, .null), (7, .i32 0), (8, .i32 63), (9, .null)] {} jh) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 1) "sourceUrl" = some (.str url) := by
  dsimp only [mkPatternCollectionHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem patternCollection_toString_hashCode_equals_clinit_equiv :
    let jh := mkPatternCollectionHeap 5 "https://example.com/a.zip" 1
    (∃ s e, Jvm.runJvmRes dataBaseHooks 30 PatternCollection_toString_prog
      (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.str s, e)) ∧
    (∃ h e, Jvm.runJvmRes dataBaseHooks 80 PatternCollection_hashCode_prog
      (initDataJvmState [(0, .heapRef 0)] {} jh) = some (.i32 h, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 60 PatternCollection_equals_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 0)] {} jh) = some (.i32 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollection_clinit_prog
      (initDataJvmState [] {} jh) = some (.unit, e)) := by
  dsimp only [mkPatternCollectionHeap]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨"PatternCollection(id=PatternCollectionId(value=5), sourceUrl=https://example.com/a.zip, lastSuccessfulSynchronizationTimestamp=Instant(100), lastUnsuccessfulSynchronizationTimestamp=null, synchronizationFailureMessage=null, isSynchronizing=true)", ?_⟩
    jvm_prove
  · refine ⟨((((((5 : UInt32) * 31 + Jvm.javaStringHashCode "https://example.com/a.zip") * 31 + 100) * 31 + 0) * 31 + 0) * 31 + 1231), ?_⟩
    jvm_prove
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `SaveableCellState` (11 methods) -/

def mkSaveableHeap (csId : Nat) : Jvm.JvmHeap DataExt :=
  let jh0 := mkMetadataHeap "Glider" "Ship" 42 1
  (jh0.allocFast (.instance clsSaveableCellState
    [("cellState", .ext (.cellStateVal csId)), ("cellStateMetadata", .heapRef 2)])).2

theorem saveableCellState_all_equiv (csId : Nat) :
    let jh := mkSaveableHeap csId
    let jhEmpty := (jh.allocFast (.instance clsSaveableCellState [])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 SaveableCellState_init_prog
      (initDataJvmState [(0, .heapRef 4), (1, .ext (.cellStateVal csId)), (2, .heapRef 2)] {} jhEmpty) =
      some (.unit, e) ∧
      e.jvmHeap.readField? (.heapRef 4) "cellState" = some (.ext (.cellStateVal csId))) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 SaveableCellState_getCellState_prog
      (initDataJvmState [(0, .heapRef 3)] {} jh) = some (.ext (.cellStateVal csId), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 SaveableCellState_getCellStateMetadata_prog
      (initDataJvmState [(0, .heapRef 3)] {} jh) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 SaveableCellState_component1_prog
      (initDataJvmState [(0, .heapRef 3)] {} jh) = some (.ext (.cellStateVal csId), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 SaveableCellState_component2_prog
      (initDataJvmState [(0, .heapRef 3)] {} jh) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 SaveableCellState_copy_prog
      (initDataJvmState [(0, .heapRef 3), (1, .ext (.cellStateVal csId)), (2, .heapRef 2)] {} jh) =
      some (.heapRef 4, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 40 SaveableCellState_copy_default_prog
      (initDataJvmState [(0, .heapRef 3), (1, .null), (2, .null), (3, .i32 3), (4, .null)] {} jh) =
      some (.heapRef 4, e)) ∧
    (∃ s e, Jvm.runJvmRes dataBaseHooks 20 SaveableCellState_toString_prog
      (initDataJvmState [(0, .heapRef 3)] {} (mkSaveableHeap 1)) = some (.str s, e)) ∧
    (∃ h e, Jvm.runJvmRes dataBaseHooks 25 SaveableCellState_hashCode_prog
      (initDataJvmState [(0, .heapRef 3)] {} jh) = some (.i32 h, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 35 SaveableCellState_equals_prog
      (initDataJvmState [(0, .heapRef 3), (1, .heapRef 3)] {} jh) = some (.i32 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 SaveableCellState_clinit_prog
      (initDataJvmState [] {} jh) = some (.unit, e)) := by
  dsimp only [mkSaveableHeap, mkMetadataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · refine ⟨"SaveableCellState(cellState=CellState(1), cellStateMetadata=com/alexvanyo/composelife/data/model/CellStateMetadata)", ?_⟩
    jvm_prove
  · refine ⟨csId.toUInt32 * 31 + 42, ?_⟩
    jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `OpenZip_jvmKt` (1 method) -/

theorem openZip_jvmKt_openZip_equiv (fid : Nat) (zipPath : String) (hp : DataHeap) :
    ∃ endSt,
      Jvm.runJvmRes dataBaseHooks 20 OpenZip_jvmKt_openZip_prog
        (initDataJvmState [(0, .ext (.fileSystem fid)), (1, .ext (.okioPath zipPath))] hp {}) =
        some (.ext (.fileSystem (fid + 100)), endSt) ∧
      endSt.heap.openedZips = zipPath :: hp.openedZips := by
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### DI Bindings & Metro Hints (14 methods) -/

theorem cellStateRepoBindings_all_equiv (hp : DataHeap) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepoBindings [])).2
    let jh1 := (jh0.allocFast (.instance clsCellStateRepositoryImpl [])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateRepositoryImplBindings_DefaultImpls_getBind_annotations_prog
      (initDataJvmState [] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmResWithHandlers dataBaseHooks [] (fun _ _ => none) 25
      CellStateRepositoryImplBindings_getBind_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) =
      some (.thrown (.heapRef 2), e) ∧
      e.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImplBindings_access_getBind_jd_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 20 CellStateRepositoryImplBindings_DefaultImpls_getBind_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollectionRepoBindings_all_equiv (hp : DataHeap) :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPcRepoBindings [])).2
    let jh1 := (jh0.allocFast (.instance clsPatternCollectionRepositoryImpl [])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 5
      PatternCollectionRepositoryImplBindings_DefaultImpls_getBind_annotations_prog
      (initDataJvmState [] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5
      PatternCollectionRepositoryImplBindings_DefaultImpls_getBindIntoUpdatable_annotations_prog
      (initDataJvmState [] hp jh1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmResWithHandlers dataBaseHooks [] (fun _ _ => none) 25
      PatternCollectionRepositoryImplBindings_getBind_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) =
      some (.thrown (.heapRef 2), e) ∧
      e.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmResWithHandlers dataBaseHooks [] (fun _ _ => none) 25
      PatternCollectionRepositoryImplBindings_getBindIntoUpdatable_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) =
      some (.thrown (.heapRef 2), e) ∧
      e.jvmHeap.readField? (.heapRef 2) "message" = some (.str "Never called")) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15
      PatternCollectionRepositoryImplBindings_access_getBind_jd_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15
      PatternCollectionRepositoryImplBindings_access_getBindIntoUpdatable_jd_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 20
      PatternCollectionRepositoryImplBindings_DefaultImpls_getBind_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 20
      PatternCollectionRepositoryImplBindings_DefaultImpls_getBindIntoUpdatable_prog
      (initDataJvmState [(0, .heapRef 0), (1, .heapRef 1)] hp jh1) = some (.heapRef 1, e)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · jvm_prove
  · jvm_prove
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  all_goals (jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step)

theorem metroHint_cellStateRepoBindings_throws_neverCalled (tag : Nat) (hp : DataHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dataBaseHooks [] (fun _ _ => none) 25
        ComAlexvanyoComposelifeDataCellStateRepositoryImplBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDataJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem metroHint_patternCollectionRepoBindings_throws_neverCalled (tag : Nat) (hp : DataHeap) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers dataBaseHooks [] (fun _ _ => none) 25
        ComAlexvanyoComposelifeDataPatternCollectionRepositoryImplBindingsDev_zacsweers_metro_AppScopeKt_dev_zacsweers_metro_AppScope_prog
        (initDataJvmState [(0, .ext (.anyRef tag))] hp {}) =
        some (.thrown (.heapRef 0), endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 0) "message" = some (.str "Never called") := by
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-! ### Metro DI Factory Soundness (`CellStateRepositoryImpl$MetroFactory`, 11 methods) -/

def mkCellStateFactoryHeap : DataHeap :=
  { providerValues :=
      [(0, .ext (.flexibleSerializer 10)),
       (1, .ext (.cellStateQueriesWrapper 11)),
       (2, .ext (.dispatchers 12)),
       (3, .ext (.fileSystem 13)),
       (4, .ext (.okioPath "/data")),
       (5, .ext (.logger 15)),
       (6, .ext (.clock 16))] }

/-- Metro DI Factory Soundness for `CellStateRepositoryImpl$MetroFactory`:
`create` stores all 7 `Provider`s, and `invoke()` resolves them (wrapping `persistedDataPath`
via `DoubleCheck.lazy`) and calls `Companion.newInstance(...)` to construct a concrete
`CellStateRepositoryImpl` with every injected dependency preserved. -/
theorem cellStateRepositoryImpl_metroFactory_soundness :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepoFactoryComp [])).2
    let jh1 := jh0.setStatic clsCellStateRepoFactory "Companion" (.heapRef 0)
    ∃ stCreate stInvoke,
      Jvm.runJvmRes modelsDispatchHooks 60 CellStateRepositoryImpl_MetroFactory_create_prog
        (initDataJvmState
          [(0, .ext (.providerRef 0)), (1, .ext (.providerRef 1)), (2, .ext (.providerRef 2)),
           (3, .ext (.providerRef 3)), (4, .ext (.providerRef 4)), (5, .ext (.providerRef 5)),
           (6, .ext (.providerRef 6))] mkCellStateFactoryHeap jh1) =
        some (.heapRef 1, stCreate) ∧
      Jvm.runJvmRes modelsDispatchHooks 80 CellStateRepositoryImpl_MetroFactory_invoke_prog
        (initDataJvmState [(0, .heapRef 1)] stCreate.heap stCreate.jvmHeap) =
        some (.heapRef 2, stInvoke) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "flexibleCellStateSerializer" = some (.ext (.flexibleSerializer 10)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "cellStateQueriesWrapper" = some (.ext (.cellStateQueriesWrapper 11)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers 12)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext (.fileSystem 13)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "persistedDataPath$delegate" = some (.ext (.lazyRef 0)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "logger" = some (.ext (.logger 15)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "clock" = some (.ext (.clock 16)) := by
  dsimp only [mkCellStateFactoryHeap]
  obtain ⟨stC, stI, hC, hI, hProj⟩ := runJvmRes_chain_of_fast
    modelsDispatchHooks 60 CellStateRepositoryImpl_MetroFactory_create_prog
    (initDataJvmState
      [(0, .ext (.providerRef 0)), (1, .ext (.providerRef 1)), (2, .ext (.providerRef 2)),
       (3, .ext (.providerRef 3)), (4, .ext (.providerRef 4)), (5, .ext (.providerRef 5)),
       (6, .ext (.providerRef 6))]
      { providerValues :=
          [(0, .ext (.flexibleSerializer 10)),
           (1, .ext (.cellStateQueriesWrapper 11)),
           (2, .ext (.dispatchers 12)),
           (3, .ext (.fileSystem 13)),
           (4, .ext (.okioPath "/data")),
           (5, .ext (.logger 15)),
           (6, .ext (.clock 16))] }
      ((({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepoFactoryComp [])).2.setStatic
        clsCellStateRepoFactory "Companion" (.heapRef 0)))
    (.heapRef 1)
    modelsDispatchHooks 80 CellStateRepositoryImpl_MetroFactory_invoke_prog
    (fun sc => initDataJvmState [(0, .heapRef 1)] sc.heap sc.jvmHeap)
    (.heapRef 2)
    (fun si =>
      (si.jvmHeap.readField? (.heapRef 2) "flexibleCellStateSerializer",
       si.jvmHeap.readField? (.heapRef 2) "cellStateQueriesWrapper",
       si.jvmHeap.readField? (.heapRef 2) "dispatchers",
       si.jvmHeap.readField? (.heapRef 2) "fileSystem",
       si.jvmHeap.readField? (.heapRef 2) "persistedDataPath$delegate",
       si.jvmHeap.readField? (.heapRef 2) "logger",
       si.jvmHeap.readField? (.heapRef 2) "clock"))
    (some (.ext (.flexibleSerializer 10)),
     some (.ext (.cellStateQueriesWrapper 11)),
     some (.ext (.dispatchers 12)),
     some (.ext (.fileSystem 13)),
     some (.ext (.lazyRef 0)),
     some (.ext (.logger 15)),
     some (.ext (.clock 16)))
    rfl (fun _ => rfl) (by jvm_rfl)
  simp only [Prod.mk.injEq] at hProj
  rcases hProj with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
  exact ⟨stC, stI, hC, hI, hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩

theorem cellStateRepositoryImpl_metroFactory_remaining_equiv :
    let jhComp := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepoFactoryComp [])).2
    let jhSt := jhComp.setStatic clsCellStateRepoFactory "Companion" (.heapRef 0)
    let jhFact := (jhSt.allocFast (.instance clsCellStateRepoFactory
      [("flexibleCellStateSerializer", .ext (.providerRef 0)),
       ("cellStateQueriesWrapper", .ext (.providerRef 1)),
       ("dispatchers", .ext (.providerRef 2)),
       ("fileSystem", .ext (.providerRef 3)),
       ("persistedDataPath", .ext (.providerRef 4)),
       ("logger", .ext (.providerRef 5)),
       ("clock", .ext (.providerRef 6))])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_MetroFactory_Companion_init_prog
      (initDataJvmState [(0, .heapRef 0)] {} jhComp) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_MetroFactory_Companion_init_1_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext .defaultMarker)] {} jhComp) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 50 CellStateRepositoryImpl_MetroFactory_Companion_create_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6))] mkCellStateFactoryHeap jhComp) =
      some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 50 CellStateRepositoryImpl_MetroFactory_Companion_newInstance_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.flexibleSerializer 10)), (2, .ext (.cellStateQueriesWrapper 11)),
         (3, .ext (.dispatchers 12)), (4, .ext (.fileSystem 13)), (5, .ext (.lazyRef 0)),
         (6, .ext (.logger 15)), (7, .ext (.clock 16))] {} jhComp) =
      some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 35 CellStateRepositoryImpl_MetroFactory_init_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6))] {} jhFact) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 CellStateRepositoryImpl_MetroFactory_init_1_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6)), (8, .ext .defaultMarker)] {} jhFact) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 60 CellStateRepositoryImpl_MetroFactory_newInstance_prog
      (initDataJvmState
        [(0, .ext (.flexibleSerializer 10)), (1, .ext (.cellStateQueriesWrapper 11)),
         (2, .ext (.dispatchers 12)), (3, .ext (.fileSystem 13)), (4, .ext (.lazyRef 0)),
         (5, .ext (.logger 15)), (6, .ext (.clock 16))] {} jhSt) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 80 CellStateRepositoryImpl_MetroFactory_invoke_1_prog
      (initDataJvmState [(0, .heapRef 1)] mkCellStateFactoryHeap jhFact) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_MetroFactory_clinit_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) := by
  dsimp only [mkCellStateFactoryHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step)

/-! ### Metro DI Factory Soundness (`PatternCollectionRepositoryImpl$MetroFactory`, 11 methods) -/

def mkPcFactoryHeap : DataHeap :=
  { providerValues :=
      [(0, .ext (.dispatchers 20)),
       (1, .ext (.cellStateQueriesWrapper 21)),
       (2, .ext (.patternCollectionQueriesWrapper 22)),
       (3, .ext (.fileSystem 23)),
       (4, .ext (.httpClient 24)),
       (5, .ext (.logger 25)),
       (6, .ext (.clock 26)),
       (7, .ext (.okioPath "/data"))] }

/-- Metro DI Factory Soundness for `PatternCollectionRepositoryImpl$MetroFactory`:
`create` stores all 8 `Provider`s, and `invoke()` resolves them (wrapping `httpClient` and
`persistedDataPath` via `DoubleCheck.lazy`) and calls `Companion.newInstance(...)` to construct a
concrete `PatternCollectionRepositoryImpl` with every injected dependency preserved. -/
theorem patternCollectionRepositoryImpl_metroFactory_soundness :
    let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPcRepoFactoryComp [])).2
    let jh1 := jh0.setStatic clsPcRepoFactory "Companion" (.heapRef 0)
    ∃ stCreate stInvoke,
      Jvm.runJvmRes modelsDispatchHooks 60 PatternCollectionRepositoryImpl_MetroFactory_create_prog
        (initDataJvmState
          [(0, .ext (.providerRef 0)), (1, .ext (.providerRef 1)), (2, .ext (.providerRef 2)),
           (3, .ext (.providerRef 3)), (4, .ext (.providerRef 4)), (5, .ext (.providerRef 5)),
           (6, .ext (.providerRef 6)), (7, .ext (.providerRef 7))] mkPcFactoryHeap jh1) =
        some (.heapRef 1, stCreate) ∧
      Jvm.runJvmRes modelsDispatchHooks 90 PatternCollectionRepositoryImpl_MetroFactory_invoke_prog
        (initDataJvmState [(0, .heapRef 1)] stCreate.heap stCreate.jvmHeap) =
        some (.heapRef 2, stInvoke) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "dispatchers" = some (.ext (.dispatchers 20)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "cellStateQueriesWrapper" = some (.ext (.cellStateQueriesWrapper 21)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "patternCollectionQueriesWrapper" =
        some (.ext (.patternCollectionQueriesWrapper 22)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "fileSystem" = some (.ext (.fileSystem 23)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "httpClient$delegate" = some (.ext (.lazyRef 0)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "logger" = some (.ext (.logger 25)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "clock" = some (.ext (.clock 26)) ∧
      stInvoke.jvmHeap.readField? (.heapRef 2) "persistedDataPath$delegate" = some (.ext (.lazyRef 1)) := by
  dsimp only [mkPcFactoryHeap]
  obtain ⟨stC, stI, hC, hI, hProj⟩ := runJvmRes_chain_of_fast
    modelsDispatchHooks 60 PatternCollectionRepositoryImpl_MetroFactory_create_prog
    (initDataJvmState
      [(0, .ext (.providerRef 0)), (1, .ext (.providerRef 1)), (2, .ext (.providerRef 2)),
       (3, .ext (.providerRef 3)), (4, .ext (.providerRef 4)), (5, .ext (.providerRef 5)),
       (6, .ext (.providerRef 6)), (7, .ext (.providerRef 7))]
      { providerValues :=
          [(0, .ext (.dispatchers 20)),
           (1, .ext (.cellStateQueriesWrapper 21)),
           (2, .ext (.patternCollectionQueriesWrapper 22)),
           (3, .ext (.fileSystem 23)),
           (4, .ext (.httpClient 24)),
           (5, .ext (.logger 25)),
           (6, .ext (.clock 26)),
           (7, .ext (.okioPath "/data"))] }
      ((({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPcRepoFactoryComp [])).2.setStatic
        clsPcRepoFactory "Companion" (.heapRef 0)))
    (.heapRef 1)
    modelsDispatchHooks 90 PatternCollectionRepositoryImpl_MetroFactory_invoke_prog
    (fun sc => initDataJvmState [(0, .heapRef 1)] sc.heap sc.jvmHeap)
    (.heapRef 2)
    (fun si =>
      (si.jvmHeap.readField? (.heapRef 2) "dispatchers",
       si.jvmHeap.readField? (.heapRef 2) "cellStateQueriesWrapper",
       si.jvmHeap.readField? (.heapRef 2) "patternCollectionQueriesWrapper",
       si.jvmHeap.readField? (.heapRef 2) "fileSystem",
       si.jvmHeap.readField? (.heapRef 2) "httpClient$delegate",
       si.jvmHeap.readField? (.heapRef 2) "logger",
       si.jvmHeap.readField? (.heapRef 2) "clock",
       si.jvmHeap.readField? (.heapRef 2) "persistedDataPath$delegate"))
    (some (.ext (.dispatchers 20)),
     some (.ext (.cellStateQueriesWrapper 21)),
     some (.ext (.patternCollectionQueriesWrapper 22)),
     some (.ext (.fileSystem 23)),
     some (.ext (.lazyRef 0)),
     some (.ext (.logger 25)),
     some (.ext (.clock 26)),
     some (.ext (.lazyRef 1)))
    rfl (fun _ => rfl) (by jvm_rfl)
  simp only [Prod.mk.injEq] at hProj
  rcases hProj with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩
  exact ⟨stC, stI, hC, hI, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8⟩

theorem patternCollectionRepositoryImpl_metroFactory_remaining_equiv :
    let jhComp := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPcRepoFactoryComp [])).2
    let jhSt := jhComp.setStatic clsPcRepoFactory "Companion" (.heapRef 0)
    let jhFact := (jhSt.allocFast (.instance clsPcRepoFactory
      [("dispatchers", .ext (.providerRef 0)),
       ("cellStateQueriesWrapper", .ext (.providerRef 1)),
       ("patternCollectionQueriesWrapper", .ext (.providerRef 2)),
       ("fileSystem", .ext (.providerRef 3)),
       ("httpClient", .ext (.providerRef 4)),
       ("logger", .ext (.providerRef 5)),
       ("clock", .ext (.providerRef 6)),
       ("persistedDataPath", .ext (.providerRef 7))])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_MetroFactory_Companion_init_prog
      (initDataJvmState [(0, .heapRef 0)] {} jhComp) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_MetroFactory_Companion_init_1_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext .defaultMarker)] {} jhComp) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_MetroFactory_Companion_create_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6)), (8, .ext (.providerRef 7))]
        mkPcFactoryHeap jhComp) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_MetroFactory_Companion_newInstance_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.dispatchers 20)), (2, .ext (.cellStateQueriesWrapper 21)),
         (3, .ext (.patternCollectionQueriesWrapper 22)), (4, .ext (.fileSystem 23)),
         (5, .ext (.lazyRef 0)), (6, .ext (.logger 25)), (7, .ext (.clock 26)),
         (8, .ext (.lazyRef 1))] {} jhComp) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 40 PatternCollectionRepositoryImpl_MetroFactory_init_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6)), (8, .ext (.providerRef 7))]
        {} jhFact) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_MetroFactory_init_1_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .ext (.providerRef 0)), (2, .ext (.providerRef 1)),
         (3, .ext (.providerRef 2)), (4, .ext (.providerRef 3)), (5, .ext (.providerRef 4)),
         (6, .ext (.providerRef 5)), (7, .ext (.providerRef 6)), (8, .ext (.providerRef 7)),
         (9, .ext .defaultMarker)] {} jhFact) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 60 PatternCollectionRepositoryImpl_MetroFactory_newInstance_prog
      (initDataJvmState
        [(0, .ext (.dispatchers 20)), (1, .ext (.cellStateQueriesWrapper 21)),
         (2, .ext (.patternCollectionQueriesWrapper 22)), (3, .ext (.fileSystem 23)),
         (4, .ext (.lazyRef 0)), (5, .ext (.logger 25)), (6, .ext (.clock 26)),
         (7, .ext (.lazyRef 1))] {} jhSt) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes modelsDispatchHooks 90 PatternCollectionRepositoryImpl_MetroFactory_invoke_1_prog
      (initDataJvmState [(0, .heapRef 1)] mkPcFactoryHeap jhFact) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_MetroFactory_clinit_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) := by
  dsimp only [mkPcFactoryHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (jvm_to_fast; dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step)

end Data.KotlinJvmVerification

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
import ComposeLife.Data.Contract
import ComposeLife.Updatable.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ModelsAndBindings

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode

set_option maxRecDepth 8000

/-- Canonical `PatternCollectionRepositoryImpl` instance at `heapRef 1` with `PowerableUpdatable`
at `heapRef 0` (matching `<init>` field layout). -/
def mkPcRepoJvmHeap : Jvm.JvmHeap DataExt :=
  let jh0 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPowerableUpdatable [("block", .ext (.lambda0 0))])).2
  (jh0.allocFast (.instance clsPatternCollectionRepositoryImpl
    [("dispatchers", .ext (.dispatchers 0)),
     ("cellStateQueriesWrapper", .ext (.cellStateQueriesWrapper 0)),
     ("patternCollectionQueriesWrapper", .ext (.patternCollectionQueriesWrapper 0)),
     ("fileSystem", .ext (.fileSystem 0)),
     ("httpClient$delegate", .ext (.lazyRef 1)),
     ("logger", .ext (.logger 0)),
     ("clock", .ext (.clock 0)),
     ("persistedDataPath$delegate", .ext (.lazyRef 0)),
     ("databaseCollections$delegate", .ext (.mutableStateRef 0)),
     ("synchronizationInformation", .ext (.mapRef 0)),
     ("powerableUpdatable", .heapRef 0),
     ("synchronizeMutex", .ext (.mutex 0))])).2

/-- Canonical `DataHeap` for `PatternCollectionRepositoryImpl`:
- `lazyValues`: `0 ↦ okioPath "/data"`, `1 ↦ httpClient 0`
- `maps`: `0 ↦ []` (empty `synchronizationInformation`)
- `mutableStates`: `0 ↦ ResourceState$Loading` -/
def mkPcRepoDataHeap : DataHeap :=
  { lazyValues := [(0, .ext (.okioPath "/data")), (1, .ext (.httpClient 0))]
    nextLazyId := 2
    maps := [(0, [])]
    nextMapId := 1
    mutableStates := [(0, .ext .resourceLoading)]
    nextMutableStateId := 1
    nextMutexId := 1 }

/-- Repository-level hooks for `PatternCollectionRepositoryImpl` core & powerableUpdatable methods.
Dispatches `withContext` into `$deletePatternCollection$2`, `access$*` / `getDatabaseCollections` /
`setDatabaseCollections`, and inner coroutine `create`/`invoke`/`invokeSuspend` methods. -/
def pcCoreStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2" _) =>
        match Jvm.runJvmResFast dataBaseHooks 100
            PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog 0
            PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => dataBaseHooks.stepInvokeStatic st cls method desc
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "access$setDatabaseCollections",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V",
        rsVal :: self :: rest =>
      match st.jvmHeap.readField? self "databaseCollections$delegate" with
      | some (.ext (.mutableStateRef msid)) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMutableState msid rsVal })
      | _ => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | _ => dataBaseHooks.stepInvokeStatic st cls method desc

def pcCoreStepInvokeSpecial (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "getDatabaseCollections", "()Lcom/alexvanyo/composelife/resourcestate/ResourceState;",
        self :: rest =>
      match st.jvmHeap.readField? self "databaseCollections$delegate" with
      | some (.ext (.mutableStateRef msid)) =>
        .inl (some { st with pc := st.pc + 1, stack := st.heap.getMutableState msid :: rest })
      | _ => .inr none
    | "setDatabaseCollections", "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)V",
        rsVal :: self :: rest =>
      match st.jvmHeap.readField? self "databaseCollections$delegate" with
      | some (.ext (.mutableStateRef msid)) =>
        .inl (some { st with pc := st.pc + 1, stack := rest, heap := st.heap.setMutableState msid rsVal })
      | _ => .inr none
    | "getPersistedDataPath", "()Lokio/Path;", self :: rest =>
      match st.jvmHeap.readField? self "persistedDataPath$delegate" with
      | some (.ext (.lazyRef lid)) =>
        let v := (st.heap.lazyValues.find? (fun p => p.1 == lid)).map Prod.snd |>.getD (.ext (.okioPath "/data"))
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | "getHttpClient", "()Lio/ktor/client/HttpClient;", self :: rest =>
      match st.jvmHeap.readField? self "httpClient$delegate" with
      | some (.ext (.lazyRef lid)) =>
        let v := (st.heap.lazyValues.find? (fun p => p.1 == lid)).map Prod.snd |>.getD (.ext (.httpClient 0))
        .inl (some { st with pc := st.pc + 1, stack := v :: rest })
      | _ => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeSpecial st cls method desc
  | _ => dataBaseHooks.stepInvokeSpecial st cls method desc

def pcCoreStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  let hMid : Jvm.JvmHooks DataExt DataHeap :=
    { dataBaseHooks with
      stepInvokeStatic := pcCoreStepInvokeStatic
      stepInvokeSpecial := pcCoreStepInvokeSpecial }
  match cls with
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "update", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      match Jvm.runJvmResFast hMid 80 PatternCollectionRepositoryImpl_update_prog 0
          PatternCollectionRepositoryImpl_update_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "observePatternCollections", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      match Jvm.runJvmResFast hMid 80 PatternCollectionRepositoryImpl_observePatternCollections_prog 0
          PatternCollectionRepositoryImpl_observePatternCollections_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$deletePatternCollection$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_deletePatternCollection_2_create_prog 0
          PatternCollectionRepositoryImpl_deletePatternCollection_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast hMid 100 PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog 0
          PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_deletePatternCollection_2_create_prog 0
          PatternCollectionRepositoryImpl_deletePatternCollection_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast hMid 100 PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog 0
            PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1" =>
    match method, desc, st.stack with
    | "create", "(Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_create_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_create_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast hMid 80 PatternCollectionRepositoryImpl_powerableUpdatable_1_invokeSuspend_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;", cont :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_create_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_create_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast hMid 80 PatternCollectionRepositoryImpl_powerableUpdatable_1_invokeSuspend_prog 0
            PatternCollectionRepositoryImpl_powerableUpdatable_1_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_create_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_1_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast hMid 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Ljava/util/List;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: xs :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_create_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_1_create_prog
          (initDataJvmState [(0, self), (1, xs), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast hMid 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog 0
            PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$powerableUpdatable$1$2" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast hMid 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: err :: _collector :: self :: rest =>
      let (addr, jh1) := st.jvmHeap.allocFast (.instance clsPowerable12
        [("this$0", (st.jvmHeap.readField? self "this$0").getD .null),
         ("L$0", err), ("label", .i32 0)])
      match Jvm.runJvmResFast hMid 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog 0
          PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog
          (initDataJvmState [(0, .heapRef addr), (1, .ext .unit)] st.heap jh1) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | _ => dataBaseHooks.stepInvokeVirtual st cls method desc

def pcCoreHooks : Jvm.JvmHooks DataExt DataHeap :=
  { dataBaseHooks with
    stepInvokeStatic := pcCoreStepInvokeStatic
    stepInvokeSpecial := pcCoreStepInvokeSpecial
    stepInvokeVirtual := pcCoreStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pcCoreHooks := ⟨rfl⟩

/-! ### Strong Behavioral Theorem 2: Updatable Delegation (`ComposeLife.Updatable.Contract`) -/

/-- **Updatable Delegation Theorem** over the real lifted JVM bytecode of
`PatternCollectionRepositoryImpl.update` and `PatternCollectionRepositoryImpl.observePatternCollections`:
- Calling `PatternCollectionRepositoryImpl.update(cont)` allocates its `$update$1` continuation
  (`label = 1`), delegates directly to `powerableUpdatable.update()`, increments
  `powerableUpdateCalls` by 1, and suspends with `COROUTINE_SUSPENDED` (matching
  `ComposeLife.Updatable.Contract`).
- Calling `PatternCollectionRepositoryImpl.observePatternCollections(cont)` allocates its
  `$observePatternCollections$1` continuation (`label = 1`), delegates directly to
  `powerableUpdatable.press()`, increments `powerablePressCalls` by 1, and suspends with
  `COROUTINE_SUSPENDED`. -/
theorem patternCollectionRepositoryImpl_update_delegates_to_powerableUpdatable
    (contId : Nat) (updateCount pressCount : Nat) :
    let hp0 : DataHeap := {
      mkPcRepoDataHeap with
      powerableUpdateCalls := updateCount
      powerablePressCalls := pressCount
      powerableUpdateSuspends := true
      powerablePressSuspends := true
    }
    (∃ endSt,
      Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_update_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp0 mkPcRepoJvmHeap) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.powerableUpdateCalls = updateCount + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1)) ∧
    (∃ endSt,
      Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_observePatternCollections_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation contId))] hp0 mkPcRepoJvmHeap) =
        some (.ext .coroutineSuspended, endSt) ∧
      endSt.heap.powerablePressCalls = pressCount + 1 ∧
      endSt.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 1)) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_⟩
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩
  · jvm_to_fast
    · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
    · exact ⟨rfl, rfl⟩

/-! ### `PatternCollectionRepositoryImpl` Core, Accessors, Add/Delete, & `getCollections` -/

theorem patternCollectionRepositoryImpl_init_and_accessors_equiv :
    let jhEmpty := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsPatternCollectionRepositoryImpl [])).2
    let jhRepo := mkPcRepoJvmHeap
    let hp := mkPcRepoDataHeap
    let jhStatics : Jvm.JvmHeap DataExt :=
      ((jhRepo.setStatic clsPowerableUpdatable "$stable" (.i32 8)).setStatic
        "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper" "$stable" (.i32 8)).setStatic
        "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "$stable" (.i32 8)
    (∃ e, Jvm.runJvmRes dataBaseHooks 90 PatternCollectionRepositoryImpl_init_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.dispatchers 0)), (2, .ext (.cellStateQueriesWrapper 0)),
         (3, .ext (.patternCollectionQueriesWrapper 0)), (4, .ext (.fileSystem 0)),
         (5, .ext (.lazyRef 1)), (6, .ext (.logger 0)), (7, .ext (.clock 0)),
         (8, .ext (.lazyRef 0))] hp jhEmpty) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_getHttpClient_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.httpClient 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_getPersistedDataPath_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.okioPath "/data"), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_getDatabaseCollections_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext .resourceLoading, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_setDatabaseCollections_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .resourceLoading)] hp jhRepo) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getPatternCollectionQueriesWrapper_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.patternCollectionQueriesWrapper 0), e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 15 PatternCollectionRepositoryImpl_access_getPersistedDataPath_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.okioPath "/data"), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getFileSystem_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.fileSystem 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getSynchronizationInformation_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.mapRef 0), e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 15 PatternCollectionRepositoryImpl_access_getHttpClient_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.httpClient 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getLogger_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.logger 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getClock_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.clock 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_access_getCellStateQueriesWrapper_p_prog
      (initDataJvmState [(0, .heapRef 1)] hp jhRepo) = some (.ext (.cellStateQueriesWrapper 0), e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 15 PatternCollectionRepositoryImpl_access_setDatabaseCollections_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .resourceLoading)] hp jhRepo) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_clinit_prog
      (initDataJvmState [] hp jhStatics) = some (.unit, e)) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem patternCollectionRepositoryImpl_getCollections_and_crud_equiv :
    let jhRepo := mkPcRepoJvmHeap
    let jhSucc := (jhRepo.allocFast (.instance clsResourceSuccess [("value", .ext (.listRef 0))])).2
    let hpSucc : DataHeap := {
      mkPcRepoDataHeap with
      nextDbPcRef := 1
      dbPatternCollections := [(0, {
        id := 1
        sourceUrl := "https://conwaylife.com/patterns/all.zip"
        lastSuccessfulSync := some 1000
        lastUnsuccessfulSync := none
        syncFailureMessage := none
      })]
      nextListId := 1
      lists := [(0, [.ext (.dbPatternCollection 0)])]
      maps := [(0, [(1, true)])]
      mutableStates := [(0, .heapRef 2)]
    }
    -- getCollections maps ResourceState.Success with live synchronizationInformation flag
    (∃ e, Jvm.runJvmRes pcCoreHooks 200 PatternCollectionRepositoryImpl_getCollections_prog
      (initDataJvmState [(0, .heapRef 1)] hpSucc jhSucc) = some (.heapRef 6, e) ∧
      e.jvmHeap.readField? (.heapRef 5) "sourceUrl" = some (.str "https://conwaylife.com/patterns/all.zip") ∧
      e.jvmHeap.readField? (.heapRef 5) "isSynchronizing" = some (.i32 1)) ∧
    -- addPatternCollection inserts a new DB pattern collection row
    (∃ e, Jvm.runJvmRes dataBaseHooks 60 PatternCollectionRepositoryImpl_addPatternCollection_prog
      (initDataJvmState [(0, .heapRef 1), (1, .str "https://example.org/p.zip"), (2, .ext (.continuation 0))]
        mkPcRepoDataHeap jhRepo) = some (.heapRef 3, e) ∧
      e.jvmHeap.readField? (.heapRef 3) "value" = some (.i64 1)) ∧
    -- deletePatternCollection deletes DB row and recursively deletes persisted folder
    (∃ e, Jvm.runJvmRes pcCoreHooks 80 PatternCollectionRepositoryImpl_deletePatternCollection_prog
      (initDataJvmState [(0, .heapRef 1), (1, .i64 1), (3, .ext (.continuation 0))]
        hpSucc jhRepo) = some (.ext .unit, e) ∧
      e.heap.dbPatternCollections = [] ∧
      e.heap.deletedPaths = ["/data/PatternCollections/1"]) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### `PatternCollectionRepositoryImplKt` Annotations & Coroutine Wrappers -/

theorem patternCollectionRepositoryImplKt_annotations_equiv :
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollectionRepositoryImplKt_getCollectionsFolder_annotations_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollectionRepositoryImplKt_getArchiveFileName_annotations_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollectionRepositoryImplKt_getArchiveHashFileName_annotations_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 PatternCollectionRepositoryImplKt_getExtractedPatternsFolder_annotations_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem patternCollectionRepositoryImpl_continuations_and_delete2_equiv :
    let jhRepo := mkPcRepoJvmHeap
    let jhUpd1 := (jhRepo.allocFast (.instance clsUpdatePc1 [("this$0", .heapRef 1), ("label", .i32 0)])).2
    let jhObs1 := (jhRepo.allocFast (.instance clsObservePc1 [("this$0", .heapRef 1), ("label", .i32 0)])).2
    let jhDel2 := (jhRepo.allocFast (.instance clsDeletePc2
      [("this$0", .heapRef 1), ("$patternCollectionId", .i64 1), ("label", .i32 0)])).2
    let hp := mkPcRepoDataHeap
    -- $update$1 (2 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_update_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jhUpd1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_update_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhUpd1) =
      some (.ext .coroutineSuspended, e)) ∧
    -- $observePatternCollections$1 (2 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_observePatternCollections_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jhObs1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_observePatternCollections_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhObs1) =
      some (.ext .coroutineSuspended, e)) ∧
    -- $deletePatternCollection$2 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_deletePatternCollection_2_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .i64 1), (4, .ext (.continuation 0))]
        hp jhDel2) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_deletePatternCollection_2_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hp jhDel2) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 100 PatternCollectionRepositoryImpl_deletePatternCollection_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhDel2) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_deletePatternCollection_2_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hp jhDel2) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_deletePatternCollection_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hp jhDel2) = some (.ext .unit, e)) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem patternCollectionRepositoryImpl_powerableUpdatable_lambdas_equiv :
    let jhRepo := mkPcRepoJvmHeap
    let jhPow1 := (jhRepo.allocFast (.instance clsPowerable1 [("this$0", .heapRef 1), ("label", .i32 0)])).2
    let jhPow11 := (jhRepo.allocFast (.instance clsPowerable11
      [("this$0", .heapRef 1), ("L$0", .ext (.listRef 0)), ("label", .i32 0)])).2
    let jhPow12 := (jhRepo.allocFast (.instance clsPowerable12
      [("this$0", .heapRef 1), ("L$0", .ext (.exception "db error")), ("label", .i32 0)])).2
    let hp := mkPcRepoDataHeap
    -- $powerableUpdatable$1 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_powerableUpdatable_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jhPow1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.continuation 0))] hp jhPow1) =
      some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_powerableUpdatable_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhPow1) =
      some (.ext .coroutineSuspended, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.continuation 0))] hp jhPow1) =
      some (.ext .coroutineSuspended, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.continuation 0))] hp jhPow1) =
      some (.ext .coroutineSuspended, e)) ∧
    -- $powerableUpdatable$1$1 (5 methods: snapshot-safe Success update)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jhPow11) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.listRef 0)), (2, .ext (.continuation 0))] hp jhPow11) =
      some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhPow11) =
      some (.ext .unit, e) ∧
      e.heap.getMutableState 0 = .heapRef 3) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.listRef 0)), (2, .ext (.continuation 0))] hp jhPow11) =
      some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_1_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.listRef 0)), (2, .ext (.continuation 0))] hp jhPow11) =
      some (.ext .unit, e)) ∧
    -- $powerableUpdatable$1$2 (4 methods: snapshot-safe Failure update)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))] hp jhPow12) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 120 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jhPow12) =
      some (.ext .unit, e) ∧
      e.heap.getMutableState 0 = .heapRef 3) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invoke_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .ext (.flowCollector 0)), (2, .ext (.exception "db error")),
         (3, .ext (.continuation 0))] hp jhPow12) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 30 PatternCollectionRepositoryImpl_powerableUpdatable_1_2_invoke_1_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .ext (.flowCollector 0)), (2, .ext (.exception "db error")),
         (3, .ext (.continuation 0))] hp jhPow12) = some (.ext .unit, e)) := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

end Data.KotlinJvmVerification

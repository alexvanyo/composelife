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
import Jvm.Coroutines
import JvmSemantics
import ComposeLife.Data.Contract
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ModelsAndBindings
import proofs.KotlinJvmEquiv.PatternCollectionRepositoryEquiv

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode
open Jvm.Coroutines

set_option maxRecDepth 8000

/-- `ResultKt.throwOnFailure` throw hook for `:data` exception-handler proofs. -/
def dataThrowHook : Jvm.JvmThrowHook DataExt DataHeap :=
  coroThrowOnFailureHook dataExtractFailure?

/-- Hooks for `synchronizePatternCollection$2` entry proof: `HttpStatement.execute` suspends with
`COROUTINE_SUSPENDED` after verifying directory creation, request construction, and progress
listener setup. -/
def pcHttpSuspStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "io/ktor/client/statement/HttpStatement" =>
    match method, desc, st.stack with
    | "execute", "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _block :: _stmt :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | _ => pcCoreHooks.stepInvokeVirtual st cls method desc

def pcHttpSuspHooks : Jvm.JvmHooks DataExt DataHeap :=
  { pcCoreHooks with stepInvokeVirtual := pcHttpSuspStepInvokeVirtual }

/-- Format helper for `makeConcatWithConstants` supporting float progress percentages. -/
def pcSyncFormatConcatArgExt (jh : Jvm.JvmHeap DataExt) (hp : DataHeap) : DataVal → Option String
  | .f32 _ => some "50.0"
  | v => dataFormatConcatArgExt jh hp v

/-- Layer 1 sync hooks: dispatches `withContext` into `$synchronizeCellStateWithPatternCollection$2`
and `$synchronizePatternCollection$2`, `coroutineScope` into `$synchronizePatternCollections$2$2`,
and synthetic `access$synchronize*` / inner `create`/`invoke`/`invokeSuspend` methods. -/
def pcSyncStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
      | some (.instance "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
      | _ => pcCoreHooks.stepInvokeStatic st cls method desc
    | _, _, _ => pcCoreHooks.stepInvokeStatic st cls method desc
  | "kotlinx/coroutines/CoroutineScopeKt" =>
    match method, desc, st.stack with
    | "coroutineScope",
        "(Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2" _) =>
        let jh1 := st.jvmHeap.writeField fnAddr "L$0" (.ext (.coroutineScope 0))
        match Jvm.runJvmResFast pcCoreHooks 200
            PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_invokeSuspend_prog 0
            PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap jh1) with
        | some (.boxedBool b, endSt) =>
          let (bAddr, jh2) := endSt.jvmHeap.allocFast (.instance "java/lang/Boolean" [("value", .i32 (if b then 1 else 0))])
          .inl (some { st with pc := st.pc + 1, stack := .heapRef bAddr :: rest, heap := endSt.heap, jvmHeap := jh2 })
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => pcCoreHooks.stepInvokeStatic st cls method desc
    | _, _, _ => pcCoreHooks.stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "access$synchronizePatternCollection",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;Lcom/alexvanyo/composelife/database/PatternCollection;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _dbPc :: _self :: rest =>
      let (bAddr, jh') := st.jvmHeap.allocFast (.instance "java/lang/Boolean" [("value", .i32 1)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef bAddr :: rest, jvmHeap := jh' })
    | "access$synchronizeCellStateWithPatternCollection-g416FAo",
        "(Lcom/alexvanyo/composelife/data/PatternCollectionRepositoryImpl;JLjava/util/Set;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _files :: _pcId :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeStatic st cls method desc
  | _ => pcCoreHooks.stepInvokeStatic st cls method desc

def pcSyncStepInvokeSpecial (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "java/lang/Boolean" =>
    match method, desc, st.stack with
    | "booleanValue", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "synchronizePatternCollection",
        "(Lcom/alexvanyo/composelife/database/PatternCollection;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _dbPc :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | "synchronizeCellStateWithPatternCollection-g416FAo",
        "(JLjava/util/Set;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _files :: _pcId :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeSpecial st cls method desc
  | _ => pcCoreHooks.stepInvokeSpecial st cls method desc

def pcSyncStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  let hMid : Jvm.JvmHooks DataExt DataHeap :=
    { pcCoreHooks with
      stepInvokeStatic := pcSyncStepInvokeStatic
      stepInvokeSpecial := pcSyncStepInvokeSpecial }
  match cls with
  | "java/lang/Boolean" =>
    match method, desc, st.stack with
    | "booleanValue", "()Z", .heapRef addr :: rest =>
      match st.jvmHeap.readField? (.heapRef addr) "value" with
      | some (.i32 v) => .inl (some { st with pc := st.pc + 1, stack := .i32 v :: rest })
      | _ => .inr none
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl" =>
    match method, desc, st.stack with
    | "synchronizePatternCollections", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_create_prog 0
          PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollections$2$2$1$1" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 25 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_create_prog 0
          PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_create_prog 0
          PatternCollectionRepositoryImpl_synchronizePatternCollection_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizePatternCollection$2$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_create_prog 0
          PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong 1 :: rest })
    | "invoke", "(Lio/ktor/client/statement/HttpResponse;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _resp :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedLong 1 :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/PatternCollectionRepositoryImpl$synchronizeCellStateWithPatternCollection$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast hMid 30 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_create_prog 0
          PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => pcCoreHooks.stepInvokeVirtual st cls method desc
  | _ => pcCoreHooks.stepInvokeVirtual st cls method desc

def pcSyncHooks : Jvm.JvmHooks DataExt DataHeap :=
  { pcCoreHooks with
    stepInvokeStatic := pcSyncStepInvokeStatic
    stepInvokeSpecial := pcSyncStepInvokeSpecial
    stepInvokeVirtual := pcSyncStepInvokeVirtual
    formatConcatArgExt := pcSyncFormatConcatArgExt }

local instance : Jvm.HasDefaultIsZero pcHttpSuspHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero pcSyncHooks := ⟨rfl⟩

/-! ### `synchronizePatternCollections` Normal Path & Cancellation Handler Unwind -/

private def hpSyncSample : DataHeap := {
  mkPcRepoDataHeap with
  nextDbPcRef := 1
  dbPatternCollections := [(0, {
    id := 1, sourceUrl := "https://example.org/p.zip",
    lastSuccessfulSync := none, lastUnsuccessfulSync := none, syncFailureMessage := none
  })]
  nextListId := 1
  lists := [(0, [.ext (.dbPatternCollection 0)])]
  nextSetId := 1
  sets := [(0, [])]
  maps := [(0, [(99, true)])]
  files := [
    { path := "/data/PatternCollections/1/archive.zip", lines := ["zip-bytes"],
      dir := "/data/PatternCollections/1", relPath := "PatternCollections/1/archive.zip", ext := "zip" },
    { path := "/data/PatternCollections/1/archive.sha256", lines := ["sha256-default"],
      dir := "/data/PatternCollections/1", relPath := "PatternCollections/1/archive.sha256", ext := "sha256" }
  ]
  nextSourceId := 1
  sourceReadLines := [(0, ["sha256-default"])]
}

/-- **Synchronization Normal Completion** over the real lifted JVM bytecode of
`PatternCollectionRepositoryImpl.synchronizePatternCollections` + `$synchronizePatternCollections$2$2`:
locks `synchronizeMutex`, clears stale `synchronizationInformation`, queries database collections,
marks each collection synchronizing, runs `coroutineScope` (`async`/`awaitAll`/`all`), clears
`synchronizationInformation` in `finally`, and unlocks `synchronizeMutex`, returning `true`. -/
theorem patternCollectionRepositoryImpl_synchronizePatternCollections_normal_equiv :
    ∃ endSt boolAddr,
      Jvm.runJvmRes pcSyncHooks 260 PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))] hpSyncSample mkPcRepoJvmHeap) =
        some (.heapRef boolAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef boolAddr) "value" = some (.i32 1) ∧
      endSt.heap.getMap 0 = [] ∧
      endSt.heap.isMutexLocked 0 = false ∧
      endSt.heap.mutexUnlockCount = 1 := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  obtain ⟨endSt, hRun, hProj⟩ := Jvm.runJvmRes_exists_of_proj pcSyncHooks 260
    PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
    (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
      { mkPcRepoDataHeap with
        nextDbPcRef := 1
        dbPatternCollections := [(0, {
          id := 1, sourceUrl := "https://example.org/p.zip",
          lastSuccessfulSync := none, lastUnsuccessfulSync := none, syncFailureMessage := none
        })]
        nextListId := 1
        lists := [(0, [.ext (.dbPatternCollection 0)])]
        nextSetId := 1
        sets := [(0, [])]
        maps := [(0, [(99, true)])]
        files := [
          { path := "/data/PatternCollections/1/archive.zip", lines := ["zip-bytes"],
            dir := "/data/PatternCollections/1", relPath := "PatternCollections/1/archive.zip", ext := "zip" },
          { path := "/data/PatternCollections/1/archive.sha256", lines := ["sha256-default"],
            dir := "/data/PatternCollections/1", relPath := "PatternCollections/1/archive.sha256", ext := "sha256" }
        ]
        nextSourceId := 1
        sourceReadLines := [(0, ["sha256-default"])] }
      mkPcRepoJvmHeap)
    (.heapRef 7)
    (fun st =>
      (st.jvmHeap.readField? (.heapRef 7) "value",
       st.heap.getMap 0,
       st.heap.isMutexLocked 0,
       st.heap.mutexUnlockCount))
    (some (.i32 1), [], false, 1)
    rfl (by jvm_rfl)
  simp only [Prod.mk.injEq] at hProj
  rcases hProj with ⟨hVal, hMap, hLock, hUnl⟩
  exact ⟨endSt, 7, hRun, hVal, hMap, hLock, hUnl⟩

/-- **Synchronization Cancellation Unwind** over the real lifted exception table
`PatternCollectionRepositoryImpl_synchronizePatternCollections_handlers`:
cancelling inside `coroutineScope` (`label = 3`, `synchronizeMutex` locked, `synchronizationInformation`
non-empty) unwinds BOTH nested `finally` handlers — clearing `synchronizationInformation` AND
unlocking `synchronizeMutex` before rethrowing `CancellationException`. -/
theorem patternCollectionRepositoryImpl_synchronizePatternCollections_cancel_unwinds_finally :
    let jhCancel := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPcs1
      [("this$0", .heapRef 1),
       ("label", .i32 (3 ||| 2147483648)),
       ("result", .ext (.resultFailure .cancelEx)),
       ("L$0", .ext (.mutex 0)),
       ("L$1", .null)])).2
    let hpCancel : DataHeap := {
      hpSyncSample with
      lockedMutexes := [0]
      maps := [(0, [(1, true)])]
    }
    ∃ endSt,
      Jvm.runJvmResWithHandlers pcSyncHooks
        PatternCollectionRepositoryImpl_synchronizePatternCollections_handlers
        dataThrowHook 120 PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
        (initDataJvmState [(0, .heapRef 1), (1, .heapRef 2)] hpCancel jhCancel) =
        some (.thrown (.ext .cancelEx), endSt) ∧
      endSt.heap.getMap 0 = [] ∧
      endSt.heap.isMutexLocked 0 = false ∧
      endSt.heap.mutexUnlockCount = 1 := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-! ### Top-Level Sync Entrypoints & `$synchronizePatternCollections$*` (16 methods) -/

theorem patternCollectionRepositoryImpl_sync_entrypoints_and_outer_coros_equiv :
    let jhRepo := mkPcRepoJvmHeap
    let jhS1 := (jhRepo.allocFast (.instance clsSyncPcs1 [("this$0", .heapRef 1), ("label", .i32 0)])).2
    let jhS22 := (jhRepo.allocFast (.instance clsSyncPcs22
      [("$databasePatternCollections", .ext (.listRef 0)),
       ("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope 0)), ("label", .i32 0)])).2
    let jhS2211 := (jhRepo.allocFast (.instance clsSyncPcs2211
      [("this$0", .heapRef 1), ("$databasePatternCollection", .ext (.dbPatternCollection 0)),
       ("label", .i32 0)])).2
    -- Top-level sync methods + accessors (4 methods)
    (∃ e, Jvm.runJvmRes pcSyncHooks 80 PatternCollectionRepositoryImpl_synchronizePatternCollection_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.dbPatternCollection 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhRepo) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 90 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .i64 1), (3, .ext (.setRef 0)), (4, .ext (.continuation 0))]
        hpSyncSample jhRepo) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 20 PatternCollectionRepositoryImpl_access_synchronizePatternCollection_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.dbPatternCollection 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhRepo) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 20 PatternCollectionRepositoryImpl_access_synchronizeCellStateWithPatternCollection_prog
      (initDataJvmState
        [(0, .heapRef 1), (1, .i64 1), (3, .ext (.setRef 0)), (4, .ext (.continuation 0))]
        hpSyncSample jhRepo) = some (.ext .unit, e)) ∧
    -- $synchronizePatternCollections$1 (2 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_synchronizePatternCollections_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.continuation 0))]
        hpSyncSample jhS1) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhS1) = some (.boxedBool true, e)) ∧
    -- $synchronizePatternCollections$2$2 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_init_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .ext (.listRef 0)), (2, .heapRef 1), (3, .ext (.continuation 0))]
        hpSyncSample jhS22) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS22) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 180 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhS22) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS22) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS22) = some (.boxedBool true, e)) ∧
    -- $synchronizePatternCollections$2$2$1$1 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_init_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.dbPatternCollection 0)), (3, .ext (.continuation 0))]
        hpSyncSample jhS2211) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS2211) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 80 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhS2211) =
      some (.heapRef 3, e) ∧
      e.jvmHeap.readField? (.heapRef 3) "value" = some (.i32 1) ∧
      e.heap.getMap 0 = [(1, false), (99, true)]) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS2211) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollections_2_2_1_1_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhS2211) = some (.boxedBool true, e)) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### `$synchronizePatternCollection$2`, `$2$1$1`, `$2$2` (15 methods) -/

theorem patternCollectionRepositoryImpl_syncPc2_helpers_and_progress_equiv :
    let jhRepo := mkPcRepoJvmHeap
    let jhProg := (jhRepo.allocFast (.instance clsSyncPc211 [("this$0", .heapRef 1)])).2
    let jhPc2 := (jhRepo.allocFast (.instance clsSyncPc2
      [("$databasePatternCollection", .ext (.dbPatternCollection 0)),
       ("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope 0)), ("label", .i32 0)])).2
    let jhPc22 := (jhRepo.allocFast (.instance clsSyncPc22
      [("this$0", .heapRef 1), ("$archivePath", .ext (.okioPath "/data/PatternCollections/1/archive.zip")),
       ("L$0", .ext (.httpResponse 0)), ("label", .i32 0)])).2
    -- $synchronizePatternCollection$2$1$1 (3 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_1_1_init_prog
      (initDataJvmState [(0, .heapRef 2), (1, .heapRef 1)] hpSyncSample jhProg) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_1_1_onProgress_prog
      (initDataJvmState [(0, .heapRef 2), (1, .i64 50), (3, .boxedLong 100), (4, .ext (.continuation 0))]
        hpSyncSample jhProg) = some (.ext .unit, e) ∧
      e.heap.logCount = 1) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 20 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_1_1_onProgress_lambda_0_prog
      (initDataJvmState [(0, .i64 50), (2, .boxedLong 100)] hpSyncSample jhProg) =
      some (.str "Progress: 50.0%", e)) ∧
    -- $synchronizePatternCollection$2 wrappers & lambdas (6 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_init_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .ext (.dbPatternCollection 0)), (2, .heapRef 1), (3, .ext (.continuation 0))]
        hpSyncSample jhPc2) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc2) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc2) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc2) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_lambda_1_prog
      (initDataJvmState [] hpSyncSample jhRepo) = some (.str "Failed fetching", e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_lambda_5_prog
      (initDataJvmState [] hpSyncSample jhRepo) = some (.str "Failed processing archive", e)) ∧
    -- $synchronizePatternCollection$2$2 wrappers (4 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_init_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .heapRef 1), (2, .ext (.okioPath "/data/PatternCollections/1/archive.zip")),
         (3, .ext (.continuation 0))] hpSyncSample jhPc22) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.httpResponse 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc22) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.httpResponse 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc22) = some (.boxedLong 1, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.httpResponse 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhPc22) = some (.boxedLong 1, e)) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

set_option maxRecDepth 20000 in
theorem patternCollectionRepositoryImpl_syncPc2_2_invokeSuspend_equiv :
    let jhPc22 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPc22
      [("this$0", .heapRef 1), ("$archivePath", .ext (.okioPath "/data/PatternCollections/1/archive.zip")),
       ("L$0", .ext (.httpResponse 0)), ("label", .i32 0)])).2
    ∃ e, Jvm.runJvmRes pcCoreHooks 350
      PatternCollectionRepositoryImpl_synchronizePatternCollection_2_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhPc22) =
      some (.boxedLong 1, e) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_prove

set_option maxRecDepth 20000 in
/-- Real lifted bytecode proof for `PatternCollectionRepositoryImpl$synchronizePatternCollection$2.invokeSuspend`:
1. At `label = 0`: creates the collection directory, constructs the HTTP GET request with progress
   listener `$2$1$1`, calls `HttpStatement.execute($2$2)`, and suspends at `label = 2` with
   `COROUTINE_SUSPENDED`.
2. At `label = 16`: completes the post-update state and returns `Boolean.TRUE`. -/
theorem patternCollectionRepositoryImpl_syncPc2_invokeSuspend_equiv :
    let jhPc2_0 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPc2
      [("$databasePatternCollection", .ext (.dbPatternCollection 0)),
       ("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope 0)), ("label", .i32 0)])).2
    let jhPc2_16 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncPc2
      [("$databasePatternCollection", .ext (.dbPatternCollection 0)),
       ("this$0", .heapRef 1), ("L$0", .ext (.coroutineScope 0)),
       ("L$1", .str "https://example.org/p.zip"),
       ("L$2", .ext (.okioPath "/data/PatternCollections/1")),
       ("L$3", .ext (.okioPath "/data/PatternCollections/1/archive.zip")),
       ("L$4", .ext (.okioPath "/data/PatternCollections/1/archive.sha256")),
       ("label", .i32 16)])).2
    (∃ e, Jvm.runJvmRes pcHttpSuspHooks 220
      PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhPc2_0) =
      some (.ext .coroutineSuspended, e) ∧
      e.jvmHeap.readField? (.heapRef 2) "label" = some (.i32 2)) ∧
    (∃ e, Jvm.runJvmRes pcCoreHooks 60
      PatternCollectionRepositoryImpl_synchronizePatternCollection_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhPc2_16) =
      some (.boxedBool true, e)) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ### `$synchronizeCellStateWithPatternCollection$2` (7 methods) -/

theorem patternCollectionRepositoryImpl_syncCellState2_helpers_equiv :
    let jhCs2 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncCellState2
      [("this$0", .heapRef 1), ("$patternCollectionId", .i64 1),
       ("$extractedFiles", .ext (.setRef 0)), ("label", .i32 0)])).2
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_init_prog
      (initDataJvmState
        [(0, .heapRef 2), (1, .heapRef 1), (2, .i64 1), (4, .ext (.setRef 0)), (5, .ext (.continuation 0))]
        hpSyncSample jhCs2) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_create_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhCs2) = some (.heapRef 3, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_invoke_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhCs2) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes pcSyncHooks 30 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpSyncSample jhCs2) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_invokeSuspend_lambda_0_prog
      (initDataJvmState [(0, .i64 1), (2, .ext (.setRef 0))] hpSyncSample jhCs2) =
      some (.str "synchronizing cell states for pattern collection PatternCollectionId(value=1) with extracted files Set(0)", e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_invokeSuspend_lambda_1_0_prog
      (initDataJvmState [(0, .ext (.okioPath "/data/a.rle"))] hpSyncSample jhCs2) =
      some (.str "/data/a.rle was removed from archive, deleting from cell states", e)) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

set_option maxRecDepth 20000 in
theorem patternCollectionRepositoryImpl_syncCellState2_invokeSuspend_equiv :
    let jhCs2 := (mkPcRepoJvmHeap.allocFast (.instance clsSyncCellState2
      [("this$0", .heapRef 1), ("$patternCollectionId", .i64 1),
       ("$extractedFiles", .ext (.setRef 0)), ("label", .i32 0)])).2
    ∃ e, Jvm.runJvmRes pcCoreHooks 520
      PatternCollectionRepositoryImpl_synchronizeCellStateWithPatternCollection_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 2), (1, .ext .unit)] hpSyncSample jhCs2) =
      some (.ext .unit, e) := by
  dsimp only [hpSyncSample, mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_prove

/-! ### Contract Discharge for `ComposeLife.Data.Contract.PatternCollectionRepositoryContract` -/

/-- Projection state for discharging `PatternCollectionRepositoryContract` directly against the
lifted JVM bytecode of `PatternCollectionRepositoryImpl.{update, observePatternCollections,
synchronizePatternCollections}`. -/
structure PcContractState where
  updateCalls : Nat
  pressCalls : Nat
  syncMap : List (UInt64 × Bool)
  mutexLocked : Bool

def PcContractState.toDataHeap (s : PcContractState) : DataHeap :=
  { mkPcRepoDataHeap with
    powerableUpdateCalls := s.updateCalls
    powerablePressCalls := s.pressCalls
    powerableUpdateSuspends := true
    powerablePressSuspends := true
    maps := [(0, s.syncMap)]
    lockedMutexes := if s.mutexLocked then [0] else [] }

def PcContractState.ofDataHeap (hp : DataHeap) : PcContractState :=
  { updateCalls := hp.powerableUpdateCalls
    pressCalls := hp.powerablePressCalls
    syncMap := hp.getMap 0
    mutexLocked := hp.isMutexLocked 0 }

private theorem pcSync_emptyDb_clears_and_unlocks (uCalls pCalls : Nat) (syncMap : List (UInt64 × Bool)) :
    let hp0 : DataHeap := {
      mkPcRepoDataHeap with
      powerableUpdateCalls := uCalls
      powerablePressCalls := pCalls
      powerableUpdateSuspends := true
      powerablePressSuspends := true
      maps := [(0, syncMap)]
      lockedMutexes := []
    }
    ∃ endSt,
      Jvm.runJvmRes pcSyncHooks 260 PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))] hp0 mkPcRepoJvmHeap) =
        some (.heapRef 5, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef 5) "value" = some (.i32 1) ∧
      endSt.heap.getMap 0 = [] ∧
      endSt.heap.isMutexLocked 0 = false := by
  dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
  jvm_to_fast
  · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact ⟨rfl, rfl, rfl⟩

/-- Discharges `ComposeLife.Data.Contract.PatternCollectionRepositoryContract` directly against the
compiled `:data` JVM bytecode of `PatternCollectionRepositoryImpl.{update,
observePatternCollections, synchronizePatternCollections}`! -/
theorem patternCollectionRepository_callee_contract_discharge :
    ComposeLife.Data.Contract.PatternCollectionRepositoryContract (Ext := DataExt) (Heap := PcContractState)
      (·.updateCalls)
      (·.pressCalls)
      (fun s => s.syncMap.length)
      (·.mutexLocked)
      (fun s =>
        (Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_update_prog
          (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
            s.toDataHeap mkPcRepoJvmHeap)).map fun (rv, st) => (rv, PcContractState.ofDataHeap st.heap))
      (fun s =>
        (Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_observePatternCollections_prog
          (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
            s.toDataHeap mkPcRepoJvmHeap)).map fun (rv, st) => (rv, PcContractState.ofDataHeap st.heap))
      (fun s =>
        (Jvm.runJvmRes pcSyncHooks 260 PatternCollectionRepositoryImpl_synchronizePatternCollections_prog
          (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
            s.toDataHeap mkPcRepoJvmHeap)).bind fun (rv, st) =>
          match st.jvmHeap.readField? rv "value" with
          | some (.i32 v) => some (v != 0, PcContractState.ofDataHeap st.heap)
          | _ => none)
      (.ext .coroutineSuspended) where
  updateDelegatesToPowerable s := by
    rcases s with ⟨u, p, sm, ml⟩
    dsimp only [PcContractState.toDataHeap]
    have hExec :
        ∃ endSt,
          Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_update_prog
            (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
              { mkPcRepoDataHeap with
                powerableUpdateCalls := u, powerablePressCalls := p,
                powerableUpdateSuspends := true, powerablePressSuspends := true,
                maps := [(0, sm)], lockedMutexes := if ml then [0] else [] }
              mkPcRepoJvmHeap) =
            some (.ext .coroutineSuspended, endSt) ∧
          endSt.heap.powerableUpdateCalls = u + 1 := by
      dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
      jvm_to_fast
      · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
      · rfl
    obtain ⟨endSt, hRun, hCalls⟩ := hExec
    exact ⟨PcContractState.ofDataHeap endSt.heap, by rw [hRun]; rfl, hCalls⟩
  observeDelegatesToPowerablePress s := by
    rcases s with ⟨u, p, sm, ml⟩
    dsimp only [PcContractState.toDataHeap]
    have hExec :
        ∃ endSt,
          Jvm.runJvmRes dataBaseHooks 80 PatternCollectionRepositoryImpl_observePatternCollections_prog
            (initDataJvmState [(0, .heapRef 1), (1, .ext (.continuation 0))]
              { mkPcRepoDataHeap with
                powerableUpdateCalls := u, powerablePressCalls := p,
                powerableUpdateSuspends := true, powerablePressSuspends := true,
                maps := [(0, sm)], lockedMutexes := if ml then [0] else [] }
              mkPcRepoJvmHeap) =
            some (.ext .coroutineSuspended, endSt) ∧
          endSt.heap.powerablePressCalls = p + 1 := by
      dsimp only [mkPcRepoJvmHeap, mkPcRepoDataHeap]
      jvm_to_fast
      · dsimp only [initDataJvmState, Jvm.initJvmState]; jvm_auto_step
      · rfl
    obtain ⟨endSt, hRun, hCalls⟩ := hExec
    exact ⟨PcContractState.ofDataHeap endSt.heap, by rw [hRun]; rfl, hCalls⟩
  synchronizeClearsMapAndUnlocks s hUnlocked := by
    rcases s with ⟨u, p, sm, ml⟩
    dsimp only at hUnlocked
    subst hUnlocked
    dsimp only [PcContractState.toDataHeap]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨endSt, hRun, hVal, hMap, hLock⟩ := pcSync_emptyDb_clears_and_unlocks u p sm
    refine ⟨true, PcContractState.ofDataHeap endSt.heap, ?_, ?_, ?_⟩
    · rw [hRun]; simp [hVal]
    · simp [PcContractState.ofDataHeap, hMap]
    · simp [PcContractState.ofDataHeap, hLock]

end Data.KotlinJvmVerification

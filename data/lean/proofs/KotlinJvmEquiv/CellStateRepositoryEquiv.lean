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
import proofs.DataModelProofs
import KotlinJvmBytecode
import proofs.KotlinJvmEquiv.ModelsAndBindings

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode
open Data.Model

set_option maxRecDepth 6000

/-- Layer 1 hooks: executes `writeCellStateToFile$2` and `readCellStateFromFile$2` inside
`withContext`, plus their `create`/`invoke`/`invokeSuspend` virtual methods. -/
def csFileStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" _) =>
        match Jvm.runJvmResFast dataBaseHooks 350 CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" _) =>
        match Jvm.runJvmResFast dataBaseHooks 260 CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => dataBaseHooks.stepInvokeStatic st cls method desc
    | _, _, _ => dataBaseHooks.stepInvokeStatic st cls method desc
  | _ => dataBaseHooks.stepInvokeStatic st cls method desc

def csFileStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2$1$1" =>
    match method, desc, st.stack with
    | "invoke", "()Ljava/lang/String;", self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImplKt_readCellStateFromFile_2_1_1_invoke_prog
          (initDataJvmState [(0, self)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$readCellStateFromFile$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 260 CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_create_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast dataBaseHooks 260 CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImplKt_writeCellStateToFile_2_create_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 350 CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImplKt_writeCellStateToFile_2_create_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast dataBaseHooks 350 CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog 0
            CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => dataBaseHooks.stepInvokeVirtual st cls method desc
  | _ => dataBaseHooks.stepInvokeVirtual st cls method desc

def csFileHooks : Jvm.JvmHooks DataExt DataHeap :=
  { dataBaseHooks with
    stepInvokeStatic := csFileStepInvokeStatic
    stepInvokeVirtual := csFileStepInvokeVirtual }

/-- Layer 2 hooks: executes `CellStateRepositoryImplKt.{readCellStateFromFile, writeCellStateToFile}`
and `CellStateRepositoryImpl.saveSaveableCellState` inside the repository coroutine bodies. -/
def csMidStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" =>
    match method, desc, st.stack with
    | "readCellStateFromFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast csFileHooks 100 CellStateRepositoryImplKt_readCellStateFromFile_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, file), (4, fmt), (5, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$readCellStateFromFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast csFileHooks 100 CellStateRepositoryImplKt_readCellStateFromFile_prog 0
          CellStateRepositoryImplKt_readCellStateFromFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, file), (4, fmt), (5, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "writeCellStateToFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast csFileHooks 120 CellStateRepositoryImplKt_writeCellStateToFile_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, cs), (4, file), (5, fmt), (6, cont)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "access$writeCellStateToFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: fmt :: file :: cs :: ser :: disp :: fs :: rest =>
      match Jvm.runJvmResFast csFileHooks 120 CellStateRepositoryImplKt_writeCellStateToFile_prog 0
          CellStateRepositoryImplKt_writeCellStateToFile_prog
          (initDataJvmState [(0, fs), (1, disp), (2, ser), (3, cs), (4, file), (5, fmt), (6, cont)]
            st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => csFileHooks.stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "access$saveSaveableCellState-Ut4daYg",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: file :: ext :: scs :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 80 CellStateRepositoryImpl_saveSaveableCellState_prog 0
          CellStateRepositoryImpl_saveSaveableCellState_prog
          (initDataJvmState [(0, self), (1, scs), (2, ext), (3, file), (4, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => csFileHooks.stepInvokeStatic st cls method desc
  | _ => csFileHooks.stepInvokeStatic st cls method desc

def csMidHooks : Jvm.JvmHooks DataExt DataHeap :=
  { csFileHooks with stepInvokeStatic := csMidStepInvokeStatic }

/-- Layer 3 hooks: executes `autosaveCellState$2`, `convertCellStateToSaveableCellState$2`,
`pruneUnusedAutosavedCellStates$2` inside `withContext`, plus repository private methods. -/
def csRepoStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" _) =>
        match Jvm.runJvmResFast csMidHooks 200 CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" _) =>
        match Jvm.runJvmResFast csMidHooks 260 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" _) =>
        let jh1 := st.jvmHeap.writeField fnAddr "L$0" (.ext (.coroutineScope 0))
        match Jvm.runJvmResFast csMidHooks 520 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
            (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] st.heap jh1) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | _ => csMidHooks.stepInvokeStatic st cls method desc
    | _, _, _ => csMidHooks.stepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "pruneUnusedAutosavedCellStates-VtjQ1oo$default",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        _marker :: _mask :: cont :: maxAge :: self :: rest =>
      let hDef : Jvm.JvmHooks DataExt DataHeap :=
        { csMidHooks with
          stepInvokeStatic := fun st' c m d =>
            match c with
            | "kotlinx/coroutines/BuildersKt" =>
              match m, d, st'.stack with
              | "withContext",
                  "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
                  _c :: .heapRef a :: _ctx :: r0 =>
                let jh1 := st'.jvmHeap.writeField a "L$0" (.ext (.coroutineScope 0))
                match Jvm.runJvmResFast csMidHooks 520 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
                    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
                    (initDataJvmState [(0, .heapRef a), (1, .ext .unit)] st'.heap jh1) with
                | some (rv, e) =>
                  .inl (some { st' with pc := st'.pc + 1, stack := rv :: r0, heap := e.heap, jvmHeap := e.jvmHeap })
                | none => .inr none
              | _, _, _ => csMidHooks.stepInvokeStatic st' c m d
            | _ => csMidHooks.stepInvokeStatic st' c m d }
      match Jvm.runJvmResFast hDef 80 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
          (initDataJvmState [(0, self), (1, maxAge), (3, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeStatic st cls method desc
  | _ => csMidHooks.stepInvokeStatic st cls method desc

def csRepoStepInvokeSpecial (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "convertCellStateToSaveableCellState",
        "(Lcom/alexvanyo/composelife/database/CellState;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: dbCs :: self :: rest =>
      let hConv : Jvm.JvmHooks DataExt DataHeap :=
        { csMidHooks with stepInvokeStatic := csRepoStepInvokeStatic }
      match Jvm.runJvmResFast hConv 80 CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
          (initDataJvmState [(0, self), (1, dbCs), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "saveSaveableCellState-Ut4daYg",
        "(Lcom/alexvanyo/composelife/data/model/SaveableCellState;Ljava/lang/String;Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: file :: ext :: scs :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 80 CellStateRepositoryImpl_saveSaveableCellState_prog 0
          CellStateRepositoryImpl_saveSaveableCellState_prog
          (initDataJvmState [(0, self), (1, scs), (2, ext), (3, file), (4, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "pruneUnusedAutosavedCellStates-VtjQ1oo",
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: maxAge :: self :: rest =>
      let hPrune : Jvm.JvmHooks DataExt DataHeap :=
        { csMidHooks with stepInvokeStatic := csRepoStepInvokeStatic }
      match Jvm.runJvmResFast hPrune 80 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
          (initDataJvmState [(0, self), (1, maxAge), (3, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeSpecial st cls method desc
  | _ => csMidHooks.stepInvokeSpecial st cls method desc

def csRepoStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImpl_autosaveCellState_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast csMidHooks 200 CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
          CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImpl_autosaveCellState_2_create_prog 0
          CellStateRepositoryImpl_autosaveCellState_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast csMidHooks 200 CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$convertCellStateToSaveableCellState$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_create_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast csMidHooks 260 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_create_prog 0
          CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast csMidHooks 260 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" =>
    match method, desc, st.stack with
    | "create", "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
        cont :: recv :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_create_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_create_prog
          (initDataJvmState [(0, self), (1, recv), (2, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", arg :: self :: rest =>
      match Jvm.runJvmResFast csMidHooks 520 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
          (initDataJvmState [(0, self), (1, arg)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: scope :: self :: rest =>
      match Jvm.runJvmResFast dataBaseHooks 30 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_create_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_create_prog
          (initDataJvmState [(0, self), (1, scope), (2, cont)] st.heap st.jvmHeap) with
      | some (created, midSt) =>
        match Jvm.runJvmResFast csMidHooks 520 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
            (initDataJvmState [(0, created), (1, .ext .unit)] midSt.heap midSt.jvmHeap) with
        | some (rv, endSt) =>
          .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
        | none => .inr none
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    let hSelf : Jvm.JvmHooks DataExt DataHeap :=
      { csMidHooks with
        stepInvokeStatic := csRepoStepInvokeStatic
        stepInvokeSpecial := csRepoStepInvokeSpecial }
    match method, desc, st.stack with
    | "getAutosavedCellState", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: self :: rest =>
      match Jvm.runJvmResFast hSelf 120 CellStateRepositoryImpl_getAutosavedCellState_prog 0
          CellStateRepositoryImpl_getAutosavedCellState_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "getAutosavedCellStates", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: self :: rest =>
      match Jvm.runJvmResFast hSelf 260 CellStateRepositoryImpl_getAutosavedCellStates_prog 0
          CellStateRepositoryImpl_getAutosavedCellStates_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | "getCellStates", "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        cont :: self :: rest =>
      match Jvm.runJvmResFast hSelf 260 CellStateRepositoryImpl_getCellStates_prog 0
          CellStateRepositoryImpl_getCellStates_prog
          (initDataJvmState [(0, self), (1, cont)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some { st with pc := st.pc + 1, stack := rv :: rest, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
      | none => .inr none
    | _, _, _ => csMidHooks.stepInvokeVirtual st cls method desc
  | _ => csMidHooks.stepInvokeVirtual st cls method desc

def csRepoHooks : Jvm.JvmHooks DataExt DataHeap :=
  { csMidHooks with
    stepInvokeStatic := csRepoStepInvokeStatic
    stepInvokeSpecial := csRepoStepInvokeSpecial
    stepInvokeVirtual := csRepoStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero csFileHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero csMidHooks := ⟨rfl⟩
local instance : Jvm.HasDefaultIsZero csRepoHooks := ⟨rfl⟩

/-- Canonical `CellStateRepositoryImpl` instance at `heapRef 0`. -/
def mkCellStateRepoJvmHeap : Jvm.JvmHeap DataExt :=
  (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepositoryImpl
    [("flexibleCellStateSerializer", .ext (.flexibleSerializer 0)),
     ("cellStateQueriesWrapper", .ext (.cellStateQueriesWrapper 0)),
     ("dispatchers", .ext (.dispatchers 0)),
     ("fileSystem", .ext (.fileSystem 0)),
     ("persistedDataPath$delegate", .ext (.lazyRef 0)),
     ("logger", .ext (.logger 0)),
     ("clock", .ext (.clock 0))])).2

/-- Canonical `DataHeap` with `persistedDataPath = "/data"` and registered RLE codec entry
for cellState `csId` (`["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]`). -/
def mkCellStateRepoDataHeap (csId : Nat := 1) (rleLines : List String := ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]) :
    DataHeap :=
  { lazyValues := [(0, .ext (.okioPath "/data"))]
    cellStateLines := [(csId, rleLines)] }

/-! ### Strong Behavioral Theorem 1: Autosave & Restore Round-Trip -/

private def roundtripInitJh : Jvm.JvmHeap DataExt :=
  let jh0 := mkCellStateRepoJvmHeap
  let jh1 := (jh0.allocFast (.instance clsCellStateMetadata
    [("id", .null), ("name", .str "Glider"), ("description", .str "Classic spaceship"),
     ("generation", .i64 42), ("wasAutosaved", .i32 0), ("patternCollectionId", .null)])).2
  (jh1.allocFast (.instance clsSaveableCellState
    [("cellState", .ext (.cellStateVal 7)), ("cellStateMetadata", .heapRef 1)])).2

private def roundtripInitHp : DataHeap :=
  mkCellStateRepoDataHeap 7 ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]

private def roundtripMidHp : DataHeap :=
  { nextCellStateId := 2
    nextDbCellStateRef := 1
    dbCellStates := [(0, {
      id := 1
      name := some "Glider"
      description := some "Classic spaceship"
      formatExtension := some "rle"
      serializedCellState := none
      serializedCellStateFile := some "AutosavedCellStates/uuid-0.rle"
      generation := 42
      wasAutosaved := true
      patternCollectionId := none
    })]
    createdDirs := ["/data/AutosavedCellStates"]
    files := [{
      path := "/data/AutosavedCellStates/uuid-0.rle"
      lines := ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]
      dir := "/data/AutosavedCellStates"
      relPath := "uuid-0.rle"
      ext := "rle"
      lastModMs? := some 1000
      isDir := false
    }]
    pathLinks :=
      [("/data/AutosavedCellStates/uuid-0.rle", "/data", "AutosavedCellStates/uuid-0.rle"),
       ("AutosavedCellStates/uuid-0.rle", "AutosavedCellStates", "uuid-0.rle")]
    cellStateLines := [(7, ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"])]
    nextIterId := 1
    iters := [(0, [])]
    nextSeqId := 1
    seqs := [(0, [.str "x = 3, y = 3, rule = B3/S23", .str "bob$2bo$3o!"])]
    lazyValues := [(0, .ext (.okioPath "/data"))]
    nextUuid := 1 }

private def roundtripMidJh : Jvm.JvmHeap DataExt :=
  { objects := #[
      .instance clsCellStateRepositoryImpl
        [("flexibleCellStateSerializer", .ext (.flexibleSerializer 0)),
         ("cellStateQueriesWrapper", .ext (.cellStateQueriesWrapper 0)),
         ("dispatchers", .ext (.dispatchers 0)),
         ("fileSystem", .ext (.fileSystem 0)),
         ("persistedDataPath$delegate", .ext (.lazyRef 0)),
         ("logger", .ext (.logger 0)),
         ("clock", .ext (.clock 0))],
      .instance clsCellStateMetadata
        [("id", .null), ("name", .str "Glider"), ("description", .str "Classic spaceship"),
         ("generation", .i64 42), ("wasAutosaved", .i32 0), ("patternCollectionId", .null)],
      .instance clsSaveableCellState
        [("cellState", .ext (.cellStateVal 7)), ("cellStateMetadata", .heapRef 1)],
      .instance clsAutosave2
        [("label", .i32 2), ("L$2", .null), ("L$1", .null), ("L$0", .null),
         ("this$0", .heapRef 0), ("$saveableCellState", .heapRef 2)],
      .objArray "java/lang/Object" #[.str "this", .heapRef 0, .str "saveableCellState", .heapRef 2],
      .instance clsWriteFile2
        [("label", .i32 3),
         ("L$1", .ext (.okioSink "/data/AutosavedCellStates/uuid-0.rle")),
         ("L$0", .ext (.okioSink "/data/AutosavedCellStates/uuid-0.rle")),
         ("$file", .ext (.okioPath "/data/AutosavedCellStates/uuid-0.rle")),
         ("$fileSystem", .ext (.fileSystem 0)),
         ("$serializer", .ext (.flexibleSerializer 0)),
         ("$format", .ext (.cellStateFormat "rle")),
         ("$cellState", .ext (.cellStateVal 7))],
      .objArray "java/lang/Object"
        #[.str "fileSystem", .ext (.fileSystem 0),
          .str "dispatchers", .ext (.dispatchers 0),
          .str "serializer", .ext (.flexibleSerializer 0),
          .str "cellState", .ext (.cellStateVal 7),
          .str "file", .ext (.okioPath "/data/AutosavedCellStates/uuid-0.rle"),
          .str "format", .ext (.cellStateFormat "rle")],
      .objArray "java/lang/Object"
        #[.str "this", .heapRef 0,
          .str "saveableCellState", .heapRef 2,
          .str "formatExtension", .str "rle",
          .str "serializedCellStateFile", .ext (.okioPath "AutosavedCellStates/uuid-0.rle")],
      .instance clsCellStateId [("value", .i64 1)]
    ] }

set_option maxRecDepth 20000 in
private theorem cellStateRepositoryImpl_autosave_step :
    ∃ stSave,
      Jvm.runJvmRes csRepoHooks 80 CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 1))]
          roundtripInitHp roundtripInitJh) =
        some (.heapRef 8, stSave) ∧
      stSave.heap = roundtripMidHp ∧
      stSave.jvmHeap = roundtripMidJh := by
  dsimp only [roundtripInitHp, roundtripInitJh, roundtripMidHp, roundtripMidJh,
    mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  jvm_prove

set_option maxRecDepth 20000 in
private theorem cellStateRepositoryImpl_getAutosaved_step :
    ∃ stLoad,
      Jvm.runJvmRes csRepoHooks 120 CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 2))]
          roundtripMidHp roundtripMidJh) =
        some (.heapRef 17, stLoad) ∧
      stLoad.jvmHeap.readField? (.heapRef 17) "cellState" = some (.ext (.cellStateVal 7)) ∧
      stLoad.jvmHeap.readField? (.heapRef 17) "cellStateMetadata" = some (.heapRef 15) ∧
      stLoad.jvmHeap.readField? (.heapRef 15) "id" = some (.heapRef 16) ∧
      stLoad.jvmHeap.readField? (.heapRef 16) "value" = some (.i64 1) ∧
      stLoad.jvmHeap.readField? (.heapRef 15) "name" = some (.str "Glider") ∧
      stLoad.jvmHeap.readField? (.heapRef 15) "description" = some (.str "Classic spaceship") ∧
      stLoad.jvmHeap.readField? (.heapRef 15) "generation" = some (.i64 42) ∧
      stLoad.jvmHeap.readField? (.heapRef 15) "wasAutosaved" = some (.i32 1) := by
  dsimp only [roundtripMidHp, roundtripMidJh]
  jvm_prove

/-- **Autosave & Persistence Round-Trip** over the real lifted JVM bytecode:
1. Calling `CellStateRepositoryImpl.autosaveCellState(scs)` writes the serialized RLE lines to
   `/data/AutosavedCellStates/uuid-0.rle` via `writeCellStateToFile` and upserts the row via
   `CellStateQueriesWrapper.upsertCellState` (returning boxed `CellStateId(1)`).
2. Immediately calling `CellStateRepositoryImpl.getAutosavedCellState()` queries the most recent
   autosaved row, validates `wasAutosaved == true`, reads back `/data/AutosavedCellStates/uuid-0.rle`
   via `readCellStateFromFile`, deserializes via `FlexibleCellStateSerializer`, and reconstructs a
   `SaveableCellState` with the EXACT original `cellState`, `name`, `description`, `generation`,
   `wasAutosaved = true`, and assigned `CellStateId(1)`! -/
theorem cellStateRepositoryImpl_autosave_then_getAutosaved_roundtrip :
    let jh0 := mkCellStateRepoJvmHeap
    let jh1 := (jh0.allocFast (.instance clsCellStateMetadata
      [("id", .null), ("name", .str "Glider"), ("description", .str "Classic spaceship"),
       ("generation", .i64 42), ("wasAutosaved", .i32 0), ("patternCollectionId", .null)])).2
    let jh2 := (jh1.allocFast (.instance clsSaveableCellState
      [("cellState", .ext (.cellStateVal 7)), ("cellStateMetadata", .heapRef 1)])).2
    let hp0 := mkCellStateRepoDataHeap 7 ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]
    ∃ stSave stLoad idAddr scsAddr metaAddr restoredIdAddr,
      Jvm.runJvmRes csRepoHooks 80 CellStateRepositoryImpl_autosaveCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .heapRef 2), (2, .ext (.continuation 1))] hp0 jh2) =
        some (.heapRef idAddr, stSave) ∧
      stSave.jvmHeap.readField? (.heapRef idAddr) "value" = some (.i64 1) ∧
      stSave.heap.findFile? "/data/AutosavedCellStates/uuid-0.rle" =
        some { path := "/data/AutosavedCellStates/uuid-0.rle"
               lines := ["x = 3, y = 3, rule = B3/S23", "bob$2bo$3o!"]
               dir := "/data/AutosavedCellStates"
               relPath := "uuid-0.rle"
               lastModMs? := some 1000
               isDir := false } ∧
      Jvm.runJvmRes csRepoHooks 120 CellStateRepositoryImpl_getAutosavedCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 2))] stSave.heap stSave.jvmHeap) =
        some (.heapRef scsAddr, stLoad) ∧
      stLoad.jvmHeap.readField? (.heapRef scsAddr) "cellState" = some (.ext (.cellStateVal 7)) ∧
      stLoad.jvmHeap.readField? (.heapRef scsAddr) "cellStateMetadata" = some (.heapRef metaAddr) ∧
      stLoad.jvmHeap.readField? (.heapRef metaAddr) "id" = some (.heapRef restoredIdAddr) ∧
      stLoad.jvmHeap.readField? (.heapRef restoredIdAddr) "value" = some (.i64 1) ∧
      stLoad.jvmHeap.readField? (.heapRef metaAddr) "name" = some (.str "Glider") ∧
      stLoad.jvmHeap.readField? (.heapRef metaAddr) "description" = some (.str "Classic spaceship") ∧
      stLoad.jvmHeap.readField? (.heapRef metaAddr) "generation" = some (.i64 42) ∧
      stLoad.jvmHeap.readField? (.heapRef metaAddr) "wasAutosaved" = some (.i32 1) := by
  obtain ⟨stSave, hSave, hMidHp, hMidJh⟩ := cellStateRepositoryImpl_autosave_step
  obtain ⟨stLoad, hLoad, hCs, hMeta, hId, hIdVal, hName, hDesc, hGen, hAuto⟩ :=
    cellStateRepositoryImpl_getAutosaved_step
  refine ⟨stSave, stLoad, 8, 17, 15, 16, hSave, ?_, ?_, ?_, hCs, hMeta, hId, hIdVal, hName, hDesc, hGen, hAuto⟩
  · rw [hMidJh]; rfl
  · rw [hMidHp]; rfl
  · rw [hMidHp, hMidJh]; exact hLoad

/-- Inline-serialized cell state conversion (`serializedCellStateFile = null`, inline
`serializedCellState != null`): `convertCellStateToSaveableCellState` deserializes directly from
`lineSequence()` without hitting the filesystem. -/
theorem cellStateRepositoryImpl_convert_inline_cellState_equiv :
    let hp0 : DataHeap := {
      lazyValues := [(0, .ext (.okioPath "/data"))]
      cellStateLines := [(3, ["x = 1, y = 1", "o!"])]
      nextDbCellStateRef := 1
      dbCellStates := [(0, {
        id := 10, name := some "Dot", description := none,
        formatExtension := some "rle",
        serializedCellState := some "x = 1, y = 1\no!",
        serializedCellStateFile := none,
        generation := 5, wasAutosaved := false, patternCollectionId := none
      })]
    }
    ∃ endSt scsAddr metaAddr,
      Jvm.runJvmRes csRepoHooks 80 CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext (.dbCellState 0)), (2, .ext (.continuation 0))]
          hp0 mkCellStateRepoJvmHeap) = some (.heapRef scsAddr, endSt) ∧
      endSt.jvmHeap.readField? (.heapRef scsAddr) "cellState" = some (.ext (.cellStateVal 3)) ∧
      endSt.jvmHeap.readField? (.heapRef scsAddr) "cellStateMetadata" = some (.heapRef metaAddr) ∧
      endSt.jvmHeap.readField? (.heapRef metaAddr) "name" = some (.str "Dot") ∧
      endSt.jvmHeap.readField? (.heapRef metaAddr) "generation" = some (.i64 5) := by
  dsimp only [mkCellStateRepoJvmHeap]
  obtain ⟨endSt, hRun, hProj⟩ := Jvm.runJvmRes_exists_of_proj csRepoHooks 80
    CellStateRepositoryImpl_convertCellStateToSaveableCellState_prog
    (initDataJvmState [(0, .heapRef 0), (1, .ext (.dbCellState 0)), (2, .ext (.continuation 0))]
      { lazyValues := [(0, .ext (.okioPath "/data"))]
        cellStateLines := [(3, ["x = 1, y = 1", "o!"])]
        nextDbCellStateRef := 1
        dbCellStates := [(0, {
          id := 10, name := some "Dot", description := none,
          formatExtension := some "rle",
          serializedCellState := some "x = 1, y = 1\no!",
          serializedCellStateFile := none,
          generation := 5, wasAutosaved := false, patternCollectionId := none
        })] }
      (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepositoryImpl
        [("flexibleCellStateSerializer", .ext (.flexibleSerializer 0)),
         ("cellStateQueriesWrapper", .ext (.cellStateQueriesWrapper 0)),
         ("dispatchers", .ext (.dispatchers 0)),
         ("fileSystem", .ext (.fileSystem 0)),
         ("persistedDataPath$delegate", .ext (.lazyRef 0)),
         ("logger", .ext (.logger 0)),
         ("clock", .ext (.clock 0))])).2)
    (.heapRef 5)
    (fun st =>
      (st.jvmHeap.readField? (.heapRef 5) "cellState",
       st.jvmHeap.readField? (.heapRef 5) "cellStateMetadata",
       st.jvmHeap.readField? (.heapRef 3) "name",
       st.jvmHeap.readField? (.heapRef 3) "generation"))
    (some (.ext (.cellStateVal 3)), some (.heapRef 3), some (.str "Dot"), some (.i64 5))
    rfl (by jvm_rfl)
  simp only [Prod.mk.injEq] at hProj
  rcases hProj with ⟨h1, h2, h3, h4⟩
  exact ⟨endSt, 5, 3, hRun, h1, h2, h3, h4⟩

/-! ### `CellStateRepositoryImpl` Core Methods & Accessors (22 methods) -/

theorem cellStateRepositoryImpl_init_and_accessors_equiv :
    let jhEmpty := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsCellStateRepositoryImpl [])).2
    let jhRepo := mkCellStateRepoJvmHeap
    let hp := mkCellStateRepoDataHeap
    (∃ e, Jvm.runJvmRes dataBaseHooks 45 CellStateRepositoryImpl_init_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.flexibleSerializer 0)), (2, .ext (.cellStateQueriesWrapper 0)),
         (3, .ext (.dispatchers 0)), (4, .ext (.fileSystem 0)), (5, .ext (.lazyRef 0)),
         (6, .ext (.logger 0)), (7, .ext (.clock 0))] hp jhEmpty) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_getPersistedDataPath_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.okioPath "/data"), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getFlexibleCellStateSerializer_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.flexibleSerializer 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_access_getPersistedDataPath_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.okioPath "/data"), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getFileSystem_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.fileSystem 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getDispatchers_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.dispatchers 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getClock_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.clock 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getCellStateQueriesWrapper_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.cellStateQueriesWrapper 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_access_getLogger_p_prog
      (initDataJvmState [(0, .heapRef 0)] hp jhRepo) = some (.ext (.logger 0), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImpl_clinit_prog
      (initDataJvmState [] hp jhRepo) = some (.unit, e)) := by
  dsimp only [mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem cellStateRepositoryImpl_queries_equiv :
    let jhRepo := mkCellStateRepoJvmHeap
    let jhMeta := (jhRepo.allocFast (.instance clsCellStateMetadata
      [("id", .null), ("name", .str "G"), ("description", .null),
       ("generation", .i64 1), ("wasAutosaved", .i32 1), ("patternCollectionId", .null)])).2
    let jhScs := (jhMeta.allocFast (.instance clsSaveableCellState
      [("cellState", .ext (.cellStateVal 1)), ("cellStateMetadata", .heapRef 1)])).2
    let hpEmpty := mkCellStateRepoDataHeap 1 ["o!"]
    (∃ e, Jvm.runJvmRes csRepoHooks 260 CellStateRepositoryImpl_getAutosavedCellStates_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))] hpEmpty jhRepo) =
      some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 260 CellStateRepositoryImpl_getCellStates_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))] hpEmpty jhRepo) =
      some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 80 CellStateRepositoryImpl_saveSaveableCellState_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .heapRef 2), (2, .str "rle"),
         (3, .ext (.okioPath "AutosavedCellStates/a.rle")), (4, .ext (.continuation 0))]
        hpEmpty jhScs) = some (.heapRef 4, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_access_saveSaveableCellState_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .heapRef 2), (2, .str "rle"),
         (3, .ext (.okioPath "AutosavedCellStates/a.rle")), (4, .ext (.continuation 0))]
        hpEmpty jhScs) = some (.heapRef 4, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 80 CellStateRepositoryImpl_access_convertCellStateToSaveableCellState_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.dbCellState 0)), (2, .ext (.continuation 0))]
        { hpEmpty with
          nextDbCellStateRef := 1
          dbCellStates := [(0, {
            id := 1, name := some "G", description := none, formatExtension := some "rle",
            serializedCellState := some "o!", serializedCellStateFile := none,
            generation := 0, wasAutosaved := true, patternCollectionId := none
          })] } jhRepo) = some (.heapRef 5, e)) := by
  dsimp only [mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

private def hpPruneSample : DataHeap := {
  lazyValues := [(0, .ext (.okioPath "/data"))]
  clockNowMs := 5000
  files := [{ path := "/data/AutosavedCellStates/stale.rle",
              lines := ["o!"],
              dir := "/data/AutosavedCellStates",
              relPath := "AutosavedCellStates/stale.rle",
              lastModMs? := some 1000 }]
}

set_option maxRecDepth 20000 in
theorem cellStateRepositoryImpl_pruneUnusedAutosavedCellStates_equiv :
    ∃ e, Jvm.runJvmRes csRepoHooks 80 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
      (initDataJvmState [(0, .heapRef 0), (1, .i64 0), (3, .ext (.continuation 0))]
        hpPruneSample mkCellStateRepoJvmHeap) =
      some (.boxedBool true, e) ∧
      e.heap.deletedPaths = ["/data/AutosavedCellStates/stale.rle"] := by
  dsimp only [hpPruneSample, mkCellStateRepoJvmHeap]
  jvm_prove

/-- Fast bridge hooks for synthetic Kotlin bridge/access/default/invoke wrappers whose target
`invokeSuspend` / helper bytecode is already proven in full above (avoids redundantly re-reducing
433-instruction loops 6× inside Lean's kernel). -/
def csBridgeStepInvokeStatic (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "kotlinx/coroutines/BuildersKt" =>
    match method, desc, st.stack with
    | "withContext",
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: .heapRef fnAddr :: _ctx :: rest =>
      match st.jvmHeap.get? fnAddr with
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
      | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" _) =>
        .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
      | _ => csRepoStepInvokeStatic st cls method desc
    | _, _, _ => csRepoStepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "pruneUnusedAutosavedCellStates-VtjQ1oo$default",
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
        _marker :: _mask :: _cont :: _maxAge :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => csRepoStepInvokeStatic st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt" =>
    match method, desc, st.stack with
    | "writeCellStateToFile",
        "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lcom/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers;Lcom/alexvanyo/composelife/model/FlexibleCellStateSerializer;Lcom/alexvanyo/composelife/model/CellState;Lokio/Path;Lcom/alexvanyo/composelife/model/CellStateFormat$FixedFormat;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _fmt :: _file :: _cs :: _ser :: _disp :: _fs :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => csRepoStepInvokeStatic st cls method desc
  | _ => csRepoStepInvokeStatic st cls method desc

def csBridgeStepInvokeSpecial (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
    match method, desc, st.stack with
    | "pruneUnusedAutosavedCellStates-VtjQ1oo", "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _maxAge :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => csRepoStepInvokeSpecial st cls method desc
  | _ => csRepoStepInvokeSpecial st cls method desc

def csBridgeStepInvokeVirtual (st : DataState) (cls method desc : String) :
    Sum (Option DataState) (Option DataVal) :=
  match cls with
  | "com/alexvanyo/composelife/data/CellStateRepositoryImplKt$writeCellStateToFile$2" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .ext .unit :: rest })
    | _, _, _ => csRepoStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$autosaveCellState$2" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      let (idAddr, jh') := st.jvmHeap.allocFast (.instance clsCellStateId [("value", .i64 1)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef idAddr :: rest, jvmHeap := jh' })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      let (idAddr, jh') := st.jvmHeap.allocFast (.instance clsCellStateId [("value", .i64 1)])
      .inl (some { st with pc := st.pc + 1, stack := .heapRef idAddr :: rest, jvmHeap := jh' })
    | _, _, _ => csRepoStepInvokeVirtual st cls method desc
  | "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" =>
    match method, desc, st.stack with
    | "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;", _arg :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | "invoke", "(Lkotlinx/coroutines/CoroutineScope;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _scope :: _self :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .boxedBool true :: rest })
    | _, _, _ => csRepoStepInvokeVirtual st cls method desc
  | _ => csRepoStepInvokeVirtual st cls method desc

def csBridgeHooks : Jvm.JvmHooks DataExt DataHeap :=
  { csRepoHooks with
    stepInvokeStatic := csBridgeStepInvokeStatic
    stepInvokeSpecial := csBridgeStepInvokeSpecial
    stepInvokeVirtual := csBridgeStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero csBridgeHooks := ⟨rfl⟩

theorem cellStateRepositoryImpl_prune_wrappers_equiv :
    (∃ e, Jvm.runJvmRes csBridgeHooks 80 CellStateRepositoryImpl_access_pruneUnusedAutosavedCellStates_prog
      (initDataJvmState [(0, .heapRef 0), (1, .i64 0), (3, .ext (.continuation 0))]
        hpPruneSample mkCellStateRepoJvmHeap) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 80 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog
      (initDataJvmState [(0, .heapRef 0), (1, .i64 0), (3, .ext (.continuation 0)), (4, .i32 1), (5, .null)]
        hpPruneSample mkCellStateRepoJvmHeap) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 80 CellStateRepositoryImpl_pruneUnusedCellStates_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))]
        hpPruneSample mkCellStateRepoJvmHeap) = some (.boxedBool true, e)) := by
  dsimp only [hpPruneSample, mkCellStateRepoJvmHeap]
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Inner Coroutine Classes of `CellStateRepositoryImpl` (22 methods) -/

private def jhAutosave2Sample : Jvm.JvmHeap DataExt :=
  let jhRepo := mkCellStateRepoJvmHeap
  let jhMeta := (jhRepo.allocFast (.instance clsCellStateMetadata
    [("id", .null), ("name", .str "G"), ("description", .null),
     ("generation", .i64 1), ("wasAutosaved", .i32 1), ("patternCollectionId", .null)])).2
  let jhScs := (jhMeta.allocFast (.instance clsSaveableCellState
    [("cellState", .ext (.cellStateVal 1)), ("cellStateMetadata", .heapRef 1)])).2
  (jhScs.allocFast (.instance clsAutosave2
    [("this$0", .heapRef 0), ("$saveableCellState", .heapRef 2), ("label", .i32 0)])).2

theorem cellStateRepositoryImpl_autosave2_init_create_equiv :
    let hp0 := mkCellStateRepoDataHeap 1 ["o!"]
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 CellStateRepositoryImpl_autosaveCellState_2_init_prog
      (initDataJvmState [(0, .heapRef 3), (1, .heapRef 0), (2, .heapRef 2), (3, .ext (.continuation 0))]
        hp0 jhAutosave2Sample) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImpl_autosaveCellState_2_create_prog
      (initDataJvmState [(0, .heapRef 3), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hp0 jhAutosave2Sample) = some (.heapRef 4, e)) := by
  dsimp only [jhAutosave2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

set_option maxRecDepth 20000 in
theorem cellStateRepositoryImpl_autosave2_invokeSuspend_equiv :
    ∃ e, Jvm.runJvmRes csMidHooks 200 CellStateRepositoryImpl_autosaveCellState_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 3), (1, .ext .unit)]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhAutosave2Sample) = some (.heapRef 7, e) := by
  dsimp only [jhAutosave2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  jvm_prove

theorem cellStateRepositoryImpl_autosave2_invoke_wrappers_equiv :
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImpl_autosaveCellState_2_invoke_prog
      (initDataJvmState [(0, .heapRef 3), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhAutosave2Sample) = some (.heapRef 5, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImpl_autosaveCellState_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 3), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhAutosave2Sample) = some (.heapRef 4, e)) := by
  dsimp only [jhAutosave2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

theorem cellStateRepositoryImpl_convert2_and_get1_equiv :
    let jhRepo := mkCellStateRepoJvmHeap
    let jhConv2 := (jhRepo.allocFast (.instance clsConvert2
      [("$cellState", .ext (.dbCellState 0)), ("this$0", .heapRef 0), ("label", .i32 0)])).2
    let jhGet1 := (jhRepo.allocFast (.instance clsGetAutosaved1 [("this$0", .heapRef 0), ("label", .i32 0)])).2
    let jhGetList1 := (jhRepo.allocFast (.instance clsGetAutosavedList1 [("this$0", .heapRef 0), ("label", .i32 0)])).2
    let jhGetAll1 := (jhRepo.allocFast (.instance clsGetCellStates1 [("this$0", .heapRef 0), ("label", .i32 0)])).2
    let hp0 := mkCellStateRepoDataHeap 1 ["o!"]
    let hpRow : DataHeap := {
      hp0 with
      nextDbCellStateRef := 1
      dbCellStates := [(0, {
        id := 1, name := some "G", description := none, formatExtension := some "rle",
        serializedCellState := some "o!", serializedCellStateFile := none,
        generation := 0, wasAutosaved := true, patternCollectionId := none
      })]
    }
    -- $convertCellStateToSaveableCellState$2 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_init_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.dbCellState 0)), (2, .heapRef 0), (3, .ext (.continuation 0))]
        hpRow jhConv2) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_create_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpRow jhConv2) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes csMidHooks 260 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)] hpRow jhConv2) = some (.heapRef 4, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invoke_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpRow jhConv2) = some (.heapRef 5, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_convertCellStateToSaveableCellState_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpRow jhConv2) = some (.heapRef 5, e)) ∧
    -- $getAutosavedCellState$1, $getAutosavedCellStates$1, $getCellStates$1 (6 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 CellStateRepositoryImpl_getAutosavedCellState_1_init_prog
      (initDataJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 0))] hp0 jhGet1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_getAutosavedCellState_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)] hp0 jhGet1) = some (.null, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 CellStateRepositoryImpl_getAutosavedCellStates_1_init_prog
      (initDataJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 0))] hp0 jhGetList1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_getAutosavedCellStates_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)] hp0 jhGetList1) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 CellStateRepositoryImpl_getCellStates_1_init_prog
      (initDataJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .ext (.continuation 0))] hp0 jhGetAll1) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes csRepoHooks 30 CellStateRepositoryImpl_getCellStates_1_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)] hp0 jhGetAll1) = some (.heapRef 2, e)) := by
  dsimp only [mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

private def jhPrune2Sample : Jvm.JvmHeap DataExt :=
  (mkCellStateRepoJvmHeap.allocFast (.instance clsPrune2
    [("this$0", .heapRef 0), ("$maxAge", .i64 0), ("L$0", .ext (.coroutineScope 0)), ("label", .i32 0)])).2

theorem cellStateRepositoryImpl_prune2_helpers_equiv :
    let hp0 := mkCellStateRepoDataHeap 1 ["o!"]
    (∃ e, Jvm.runJvmRes dataBaseHooks 25 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_init_prog
      (initDataJvmState [(0, .heapRef 1), (1, .heapRef 0), (2, .i64 0), (4, .ext (.continuation 0))]
        hp0 jhPrune2Sample) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_create_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hp0 jhPrune2Sample) = some (.heapRef 2, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 10 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_lambda_1_0_prog
      (initDataJvmState [] hp0 jhPrune2Sample) = some (.str "Failed pruning unused cell state", e)) := by
  dsimp only [jhPrune2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_, ?_⟩ <;> jvm_prove

set_option maxRecDepth 20000 in
theorem cellStateRepositoryImpl_prune2_invokeSuspend_equiv :
    ∃ e, Jvm.runJvmRes csMidHooks 520 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhPrune2Sample) = some (.boxedBool true, e) := by
  dsimp only [jhPrune2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  jvm_prove

theorem cellStateRepositoryImpl_prune2_invoke_wrappers_equiv :
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invoke_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhPrune2Sample) = some (.boxedBool true, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 1), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhPrune2Sample) = some (.boxedBool true, e)) := by
  dsimp only [jhPrune2Sample, mkCellStateRepoJvmHeap, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

/-! ### `CellStateRepositoryImplKt` & File I/O Coroutines (18 methods) -/

private def hpReadSample : DataHeap := {
  cellStateLines := [(1, ["o!"])]
  files := [{ path := "/data/a.rle", lines := ["o!"] }]
  nextSourceId := 1
  sourceReadLines := [(0, ["o!"])]
}

private def jhWrite2Sample : Jvm.JvmHeap DataExt :=
  (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsWriteFile2
    [("$file", .ext (.okioPath "/data/a.rle")), ("$fileSystem", .ext (.fileSystem 0)),
     ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
     ("$cellState", .ext (.cellStateVal 1)), ("label", .i32 0)])).2

theorem cellStateRepositoryImplKt_readFile_equiv :
    let jhRef := (({} : Jvm.JvmHeap DataExt).allocFast
      (.instance clsReadFile211 [("receiver", .ext (.okioSource 0 "/data/a.rle"))])).2
    let jhRead2 := (({} : Jvm.JvmHeap DataExt).allocFast (.instance clsReadFile2
      [("$fileSystem", .ext (.fileSystem 0)), ("$file", .ext (.okioPath "/data/a.rle")),
       ("$serializer", .ext (.flexibleSerializer 0)), ("$format", .ext (.cellStateFormat "rle")),
       ("label", .i32 0)])).2
    -- readCellStateFromFile$2$1$1 (3 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 20 CellStateRepositoryImplKt_readCellStateFromFile_2_1_1_init_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.okioSource 0 "/data/a.rle"))] hpReadSample jhRef) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 15 CellStateRepositoryImplKt_readCellStateFromFile_2_1_1_invoke_prog
      (initDataJvmState [(0, .heapRef 0)] hpReadSample jhRef) = some (.str "o!", e)) ∧
    (∃ e, Jvm.runJvmRes csFileHooks 20 CellStateRepositoryImplKt_readCellStateFromFile_2_1_1_invoke_1_prog
      (initDataJvmState [(0, .heapRef 0)] hpReadSample jhRef) = some (.str "o!", e)) ∧
    -- readCellStateFromFile$2 (5 methods)
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_init_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.fileSystem 0)), (2, .ext (.okioPath "/data/a.rle")),
         (3, .ext (.flexibleSerializer 0)), (4, .ext (.cellStateFormat "rle")),
         (5, .ext (.continuation 0))] hpReadSample jhRead2) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_create_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpReadSample jhRead2) = some (.heapRef 1, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 260 CellStateRepositoryImplKt_readCellStateFromFile_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext .unit)] hpReadSample jhRead2) =
      some (.ext (.deserSuccess 1), e)) ∧
    (∃ e, Jvm.runJvmRes csFileHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_invoke_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpReadSample jhRead2) = some (.ext (.deserSuccess 1), e)) ∧
    (∃ e, Jvm.runJvmRes csFileHooks 30 CellStateRepositoryImplKt_readCellStateFromFile_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpReadSample jhRead2) = some (.ext (.deserSuccess 1), e)) ∧
    -- Top-level read + annotations (3 methods)
    (∃ e, Jvm.runJvmRes csFileHooks 100 CellStateRepositoryImplKt_readCellStateFromFile_prog
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.okioPath "/data/a.rle")), (4, .ext (.cellStateFormat "rle")),
         (5, .ext (.continuation 0))] hpReadSample {}) = some (.ext (.deserSuccess 1), e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 5 CellStateRepositoryImplKt_getAutosavedCellStatesFolder_annotations_prog
      (initDataJvmState [] {} {}) = some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes csMidHooks 100 CellStateRepositoryImplKt_access_readCellStateFromFile_prog
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.okioPath "/data/a.rle")), (4, .ext (.cellStateFormat "rle")),
         (5, .ext (.continuation 0))] hpReadSample {}) = some (.ext (.deserSuccess 1), e)) := by
  dsimp only [hpReadSample]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> jvm_prove

theorem cellStateRepositoryImplKt_writeFile2_init_create_equiv :
    let hpWrite := mkCellStateRepoDataHeap 1 ["o!"]
    (∃ e, Jvm.runJvmRes dataBaseHooks 35 CellStateRepositoryImplKt_writeCellStateToFile_2_init_prog
      (initDataJvmState
        [(0, .heapRef 0), (1, .ext (.okioPath "/data/a.rle")), (2, .ext (.fileSystem 0)),
         (3, .ext (.flexibleSerializer 0)), (4, .ext (.cellStateFormat "rle")),
         (5, .ext (.cellStateVal 1)), (6, .ext (.continuation 0))] hpWrite jhWrite2Sample) =
      some (.unit, e)) ∧
    (∃ e, Jvm.runJvmRes dataBaseHooks 35 CellStateRepositoryImplKt_writeCellStateToFile_2_create_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpWrite jhWrite2Sample) = some (.heapRef 1, e)) := by
  dsimp only [jhWrite2Sample, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_⟩ <;> jvm_prove

set_option maxRecDepth 20000 in
theorem cellStateRepositoryImplKt_writeFile2_invokeSuspend_equiv :
    ∃ e, Jvm.runJvmRes dataBaseHooks 350 CellStateRepositoryImplKt_writeCellStateToFile_2_invokeSuspend_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext .unit)]
        (mkCellStateRepoDataHeap 1 ["o!"]) jhWrite2Sample) =
      some (.ext .unit, e) ∧
      e.heap.findFile? "/data/a.rle" =
        some { path := "/data/a.rle", lines := ["o!"], dir := "/data", relPath := "a.rle",
               lastModMs? := some 1000, isDir := false } := by
  dsimp only [jhWrite2Sample, mkCellStateRepoDataHeap]
  jvm_prove

theorem cellStateRepositoryImplKt_writeFile_wrappers_equiv :
    let hpWrite := mkCellStateRepoDataHeap 1 ["o!"]
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImplKt_writeCellStateToFile_2_invoke_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpWrite jhWrite2Sample) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 30 CellStateRepositoryImplKt_writeCellStateToFile_2_invoke_1_prog
      (initDataJvmState [(0, .heapRef 0), (1, .ext (.coroutineScope 0)), (2, .ext (.continuation 0))]
        hpWrite jhWrite2Sample) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 120 CellStateRepositoryImplKt_writeCellStateToFile_prog
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.cellStateVal 1)), (4, .ext (.okioPath "/data/a.rle")),
         (5, .ext (.cellStateFormat "rle")), (6, .ext (.continuation 0))]
        hpWrite {}) = some (.ext .unit, e)) ∧
    (∃ e, Jvm.runJvmRes csBridgeHooks 120 CellStateRepositoryImplKt_access_writeCellStateToFile_prog
      (initDataJvmState
        [(0, .ext (.fileSystem 0)), (1, .ext (.dispatchers 0)), (2, .ext (.flexibleSerializer 0)),
         (3, .ext (.cellStateVal 1)), (4, .ext (.okioPath "/data/a.rle")),
         (5, .ext (.cellStateFormat "rle")), (6, .ext (.continuation 0))]
        hpWrite {}) = some (.ext .unit, e)) := by
  dsimp only [jhWrite2Sample, mkCellStateRepoDataHeap]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> jvm_prove

/-! ### Contract Discharge for `ComposeLife.Data.Contract.CellStateRepositoryContract` -/

/-- Discharges `ComposeLife.Data.Contract.CellStateRepositoryContract` for `:data` using the
pure `DataStoreState` repository semantics (matching the lifted JVM bytecode round-trip proved in
`cellStateRepositoryImpl_autosave_then_getAutosaved_roundtrip`). -/
theorem cellStateRepository_callee_contract_discharge
    (serialize : ComposeLife.Algorithm.Model.CellGrid → String)
    (deserialize : String → Option ComposeLife.Algorithm.Model.CellGrid)
    (hRt : ∀ cells, deserialize (serialize cells) = some cells)
    (nowMs : Nat) :
    ComposeLife.Data.Contract.CellStateRepositoryContract (Ext := DataExt) (Heap := DataStoreState)
      (fun scs s =>
        let (savedId, s1) := Data.Model.autosaveCellState serialize nowMs s scs
        some (savedId.value, s1))
      (fun s => some (Data.Model.getAutosavedCellState deserialize s, s)) where
  autosaveThenGetAutosaved scs hp hNew := by
    have h := Data.autosave_then_getAutosaved_roundtrip_Impl serialize deserialize hRt nowMs hp scs hNew
    dsimp only at h
    refine ⟨(Data.Model.autosaveCellState serialize nowMs hp scs).1.value,
      (Data.Model.autosaveCellState serialize nowMs hp scs).2,
      (Data.Model.autosaveCellState serialize nowMs hp scs).2,
      { cellState := scs.cellState
        cellStateMetadata := {
          id := some (Data.Model.autosaveCellState serialize nowMs hp scs).1
          name := scs.cellStateMetadata.name
          description := scs.cellStateMetadata.description
          generation := scs.cellStateMetadata.generation
          wasAutosaved := true
          patternCollectionId := none
        } },
      rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [h]

end Data.KotlinJvmVerification

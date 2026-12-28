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

namespace Database.KotlinJvmVerification
open Database.JvmVerification
open Database.KotlinJvmBytecode
open Database.Model

set_option maxRecDepth 2000

private def dbQueryStepInvokeSpecial (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2", "<init>",
      "(Lcom/alexvanyo/composelife/database/CellStateId;Lcom/alexvanyo/composelife/database/CellStateQueriesWrapper;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;JZLcom/alexvanyo/composelife/database/PatternCollectionId;Lkotlin/coroutines/Continuation;)V",
      cont :: pcId :: auto :: gen :: serFile :: ser :: ext :: descStr :: name :: this0 :: idVal ::
        .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2" _) =>
      let flds : List (String × DbVal) :=
        [("label", .i32 0), ("$patternCollectionId", pcId), ("$wasAutosaved", auto),
         ("$generation", gen), ("$serializedCellStateFile", serFile),
         ("$serializedCellState", ser), ("$formatExtension", ext),
         ("$description", descStr), ("$name", name), ("this$0", this0), ("$id", idVal),
         ("completion", cont)]
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance clsUpsertLambda flds)
      })
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2", "<init>",
      "(Lcom/alexvanyo/composelife/database/PatternCollectionQueriesWrapper;Ljava/lang/String;Lkotlin/time/Instant;Lkotlin/time/Instant;Ljava/lang/String;Lkotlin/coroutines/Continuation;)V",
      cont :: msg :: errTs :: okTs :: url :: this0 :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2" _) =>
      let flds : List (String × DbVal) :=
        [("label", .i32 0), ("$synchronizationFailureMessage", msg),
         ("$lastUnsuccessfulSynchronizationTimestamp", errTs),
         ("$lastSuccessfulSynchronizationTimestamp", okTs),
         ("$sourceUrl", url), ("this$0", this0), ("completion", cont)]
      .inl (some {
        st with
        pc := st.pc + 1
        stack := rest
        jvmHeap := st.jvmHeap.set addr (.instance clsInsertPcLambda flds)
      })
    | _ => .inr none
  | _, _, _, _ => dbBaseHooks.stepInvokeSpecial st cls method desc

private def dbQueryStepInvokeStatic (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt", "awaitLastInsertedId",
      "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      cont :: q :: rest =>
    match Jvm.runJvmRes dbBaseHooks 60 CellStateQueriesExtensionsKt_awaitLastInsertedId_prog
        (initDbJvmState [(0, q), (1, cont)] st.heap st.jvmHeap) with
    | some (retVal, endSt) =>
      .inl (some {
        st with
        pc := st.pc + 1
        stack := retVal :: rest
        heap := endSt.heap
        jvmHeap := endSt.jvmHeap
      })
    | none => .inr none
  | "app/cash/sqldelight/SuspendingTransacter$DefaultImpls", "transactionWithResult$default",
      "(Lapp/cash/sqldelight/SuspendingTransacter;ZLkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;",
      _obj :: _mask :: _cont :: .heapRef lamAddr :: _noEncl :: _tx :: rest =>
    match st.jvmHeap.get? lamAddr with
    | some (.instance objCls _) =>
      let subProg? :=
        if objCls == clsUpsertLambda then some CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
        else if objCls == clsInsertPcLambda then some PatternCollectionQueriesWrapper_insertPatternCollection_2_invokeSuspend_prog
        else none
      match subProg? with
      | some prog =>
        match st.heap.txResult with
        | some rv => .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
        | none =>
          match Jvm.runJvmRes dbBaseHooks 120 prog
              (initDbJvmState [(0, .heapRef lamAddr), (1, .ext .unit)] st.heap st.jvmHeap) with
          | some (retVal, endSt) =>
            .inl (some {
              st with
              pc := st.pc + 1
              stack := retVal :: rest
              heap := endSt.heap
              jvmHeap := endSt.jvmHeap
            })
          | none => .inr none
      | none => .inr none
    | _ => .inr none
  | _, _, _, _ => dbBaseHooks.stepInvokeStatic st cls method desc

private def dbQueryStepInvokeVirtual (st : DbState) (cls method desc : String) :
    Sum (Option DbState) (Option DbVal) :=
  match cls, method, desc, st.stack with
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper", "getQueries",
      "()Lcom/alexvanyo/composelife/database/CellStateQueries;", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/CellStateQueriesWrapper" fields) =>
      match (fields.find? (fun p : String × DbVal => p.1 == "queries")).map Prod.snd with
      | some q => .inl (some { st with pc := st.pc + 1, stack := q :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper", "getQueries",
      "()Lcom/alexvanyo/composelife/database/PatternCollectionQueries;", .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper" fields) =>
      match (fields.find? (fun p : String × DbVal => p.1 == "queries")).map Prod.snd with
      | some q => .inl (some { st with pc := st.pc + 1, stack := q :: rest })
      | none => .inr none
    | _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2", "create",
      "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
      _cont :: _recv :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2" flds) =>
      let (newAddr, jh') := st.jvmHeap.alloc (.instance clsUpsertLambda flds)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2", "invokeSuspend",
      "(Ljava/lang/Object;)Ljava/lang/Object;",
      resVal :: .heapRef addr :: rest =>
    match st.heap.txResult with
    | some rv => .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | none =>
      match Jvm.runJvmRes dbBaseHooks 120 CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
          (initDbJvmState [(0, .heapRef addr), (1, resVal)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rv :: rest
          heap := endSt.heap
          jvmHeap := endSt.jvmHeap
        })
      | none => .inr none
  | "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2", "invoke",
      "(Lapp/cash/sqldelight/SuspendingTransactionWithReturn;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      _cont :: _tx :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr, st.heap.txResult with
    | some (.instance "com/alexvanyo/composelife/database/CellStateQueriesWrapper$upsertCellState$2" _), some rv =>
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2", "create",
      "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;",
      _cont :: _recv :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr with
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2" flds) =>
      let (newAddr, jh') := st.jvmHeap.alloc (.instance clsInsertPcLambda flds)
      .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | _ => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2", "invokeSuspend",
      "(Ljava/lang/Object;)Ljava/lang/Object;",
      resVal :: .heapRef addr :: rest =>
    match st.heap.txResult with
    | some rv => .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | none =>
      match Jvm.runJvmRes dbBaseHooks 100 PatternCollectionQueriesWrapper_insertPatternCollection_2_invokeSuspend_prog
          (initDbJvmState [(0, .heapRef addr), (1, resVal)] st.heap st.jvmHeap) with
      | some (rv, endSt) =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rv :: rest
          heap := endSt.heap
          jvmHeap := endSt.jvmHeap
        })
      | none => .inr none
  | "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2", "invoke",
      "(Lapp/cash/sqldelight/SuspendingTransactionWithReturn;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
      _cont :: _tx :: .heapRef addr :: rest =>
    match st.jvmHeap.get? addr, st.heap.txResult with
    | some (.instance "com/alexvanyo/composelife/database/PatternCollectionQueriesWrapper$insertPatternCollection$2" _), some rv =>
      .inl (some { st with pc := st.pc + 1, stack := rv :: rest })
    | _, _ => .inr none
  | _, _, _, _ => dbBaseHooks.stepInvokeVirtual st cls method desc

/-- Hooks extending `dbBaseHooks` with intra-module coroutine and SQLDelight transaction dispatch. -/
def dbQueryHooks : Jvm.JvmHooks DbExt DbHeap :=
  { dbBaseHooks with
    stepInvokeSpecial := dbQueryStepInvokeSpecial
    stepInvokeStatic := dbQueryStepInvokeStatic
    stepInvokeVirtual := dbQueryStepInvokeVirtual }

local instance : Jvm.HasDefaultIsZero dbQueryHooks := ⟨rfl⟩

private theorem isArrayElemCompat_obj_of_nonHeapRef
    (hooks : Jvm.JvmHooks DbExt DbHeap) (jh : Jvm.JvmHeap DbExt) (v : DbVal)
    (hv : (match v with | .heapRef _ => false | _ => v.isRef) = true) :
    Jvm.isArrayElemCompat hooks jh "java/lang/Object" v = true := by
  cases v <;> simp [Jvm.isArrayElemCompat, Jvm.JvmVal.isRef] at hv ⊢

private theorem runJvmResFast_aastore_slot2
    {f pc : Nat} {prog : List JvmInstr}
    {v : DbVal} {idx : UInt32} {stkRest : List DbVal}
    {locs : Nat → DbVal} {o0 o1 : Jvm.HeapObj DbExt} {elems : Array DbVal} {hp : DbHeap}
    (hdrop : prog.drop pc = .aastore :: prog.drop (pc + 1))
    (hv : (match v with | .heapRef _ => false | _ => v.isRef) = true)
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    Jvm.runJvmResFast dbQueryHooks (f + 1) prog pc (prog.drop pc)
        ⟨pc, v :: .i32 idx :: .heapRef 2 :: stkRest, locs,
          { objects := #[o0, o1, .objArray "java/lang/Object" elems] }, hp⟩ =
      Jvm.runJvmResFast dbQueryHooks f prog (pc + 1) (prog.drop (pc + 1))
        ⟨pc + 1, stkRest, locs,
          { objects := #[o0, o1, .objArray "java/lang/Object" (elems.set idx.toNat v hlt)] }, hp⟩ := by
  rw [hdrop]
  refine Jvm.runJvmResFast_step_of_stepInstr dbQueryHooks rfl (by simp) ?_ rfl
  exact Jvm.stepInstr_aastore dbQueryHooks
    (isArrayElemCompat_obj_of_nonHeapRef dbQueryHooks _ v hv)
    (by simp [Jvm.JvmHeap.get?]) hslt hlt

private theorem runJvmRes_aastore_slot2
    {f pc : Nat} {prog : List JvmInstr}
    {v : DbVal} {idx : UInt32} {stkRest : List DbVal}
    {locs : Nat → DbVal} {o0 o1 : Jvm.HeapObj DbExt} {elems : Array DbVal} {hp : DbHeap}
    (hprog : prog[pc]? = some .aastore)
    (hv : (match v with | .heapRef _ => false | _ => v.isRef) = true)
    (hslt : idx.toBitVec.slt 0#32 = false)
    (hlt : idx.toNat < elems.size) :
    Jvm.runJvmRes dbQueryHooks (f + 1) prog
        ⟨pc, v :: .i32 idx :: .heapRef 2 :: stkRest, locs,
          { objects := #[o0, o1, .objArray "java/lang/Object" elems] }, hp⟩ =
      Jvm.runJvmRes dbQueryHooks f prog
        ⟨pc + 1, stkRest, locs,
          { objects := #[o0, o1, .objArray "java/lang/Object" (elems.set idx.toNat v hlt)] }, hp⟩ := by
  rw [Jvm.runJvmRes]
  simp only [hprog]
  rw [Jvm.stepInstr_aastore dbQueryHooks
    (isArrayElemCompat_obj_of_nonHeapRef dbQueryHooks _ v hv)
    (by simp [Jvm.JvmHeap.get?]) hslt hlt]
  rfl

/-! ### `CellStateQueriesExtensionsKt` & `$awaitLastInsertedId$1` (3 methods) -/

theorem awaitLastInsertedId_equiv
    (qId contId : Nat) (rowId : UInt64) (hp : DbHeap)
    (hnoSusp : hp.awaitAsOneReturnsSuspended = false)
    (hrow : hp.lastInsertedRowId = rowId) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 70 CellStateQueriesExtensionsKt_awaitLastInsertedId_prog
        (initDbJvmState [(0, .ext (.cellStateQueries qId)), (1, .ext (.continuation contId))] hp {}) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellStateId [("value", .i64 rowId)]) := by
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 30; dsimp only
    simp only [hnoSusp, hrow]
    jvm_auto_step
  · rfl

theorem awaitLastInsertedId_1_init_equiv (contVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateQueriesExtensionsKt_awaitLastInsertedId_1_init_prog
        (initDbJvmState [(0, .heapRef 0), (1, contVal)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem awaitLastInsertedId_1_invokeSuspend_equiv
    (rowId : UInt64) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsAwaitLastCont [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 80 CellStateQueriesExtensionsKt_awaitLastInsertedId_1_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.longBox rowId))] hp jh0) =
        some (.heapRef 1, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsCellStateId [("value", .i64 rowId)]) := by
  dsimp only
  have hsubEx :
      ∃ subSt,
        Jvm.runJvmRes dbBaseHooks 60 CellStateQueriesExtensionsKt_awaitLastInsertedId_prog
          (initDbJvmState [(0, .null), (1, .heapRef 0)] hp
            ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
              [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2.set 0
              (.instance clsAwaitLastCont
                [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rowId)), ("L$0", .null)]))) =
          some (.heapRef 1, subSt) ∧
        subSt.jvmHeap.get? 1 = some (.instance clsCellStateId [("value", .i64 rowId)]) := by
    jvm_to_fast
    · dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step
    · rfl
  obtain ⟨subSt, hsub, hsubGet⟩ := hsubEx
  have hstep :
      Jvm.stepInstr dbQueryHooks
        (.invokestatic "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt" "awaitLastInsertedId"
          "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨12, [.heapRef 0, .null],
          (initDbJvmState [(0, .heapRef 0), (1, .ext (.longBox rowId))] hp
            ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
              [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2)).locals,
          ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
            [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2.set 0
            (.instance clsAwaitLastCont
              [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rowId)), ("L$0", .null)])), hp⟩ =
        .inl (some ⟨13, [.heapRef 1],
          (initDbJvmState [(0, .heapRef 0), (1, .ext (.longBox rowId))] hp
            ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
              [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2)).locals,
          subSt.jvmHeap, subSt.heap⟩) := by
    have hstep' :
        Jvm.stepInstr dbQueryHooks
          (.invokestatic "com/alexvanyo/composelife/database/CellStateQueriesExtensionsKt" "awaitLastInsertedId"
            "(Lcom/alexvanyo/composelife/database/CellStateQueries;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
          ⟨12, [.heapRef 0, .null],
            (initDbJvmState [(0, .heapRef 0), (1, .ext (.longBox rowId))] hp
              ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
                [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2)).locals,
            ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
              [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2.set 0
              (.instance clsAwaitLastCont
                [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rowId)), ("L$0", .null)])), hp⟩ =
        (match Jvm.runJvmRes dbBaseHooks 60 CellStateQueriesExtensionsKt_awaitLastInsertedId_prog
            (initDbJvmState [(0, .null), (1, .heapRef 0)] hp
              ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
                [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2.set 0
                (.instance clsAwaitLastCont
                  [("label", .i32 (1 ||| 2147483648)), ("result", .ext (.longBox rowId)), ("L$0", .null)]))) with
        | some (retVal, endSt) =>
          Sum.inl (some (⟨13, [retVal],
            (initDbJvmState [(0, .heapRef 0), (1, .ext (.longBox rowId))] hp
              ((({} : Jvm.JvmHeap DbExt).alloc (.instance clsAwaitLastCont
                [("label", .i32 1), ("result", .ext .unit), ("L$0", .null)])).2)).locals,
            endSt.jvmHeap, endSt.heap⟩ : DbState))
        | none => Sum.inr none) := rfl
    rw [hstep', hsub]
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 12; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr dbQueryHooks rfl (by simp) hstep rfl]
    jvm_auto_step
  · exact hsubGet

/-! ### `CellStateQueriesWrapper` (9 methods) & `$upsertCellState$2` (5 methods) -/

theorem cellStateQueriesWrapper_init_equiv (qId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsCellStateQueriesWrapper [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 CellStateQueriesWrapper_init_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.cellStateQueries qId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 = some (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 5; dsimp only
    jvm_auto_step
  · rfl

theorem cellStateQueriesWrapper_getQueries_equiv (qId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateQueriesWrapper_getQueries_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) = some (.ext (.cellStateQueries qId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateQueriesWrapper_getCellStates_equiv (qId contId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 CellStateQueriesWrapper_getCellStates_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext (.resultList "cellStates"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateQueriesWrapper_getAutosavedCellStates_equiv (qId contId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 CellStateQueriesWrapper_getAutosavedCellStates_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext (.resultList "autosavedCellStates"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateQueriesWrapper_getMostRecentAutosavedCellState_equiv (qId contId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 CellStateQueriesWrapper_getMostRecentAutosavedCellState_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext (.resultOpt "mostRecentAutosaved"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateQueriesWrapper_getCellStatesByPatternCollectionId_equiv
    (qId contId : Nat) (pcId : UInt64) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 40 CellStateQueriesWrapper_getCellStatesByPatternCollectionId_prog
        (initDbJvmState [(0, .heapRef 0), (1, .i64 pcId), (3, .ext (.continuation contId))] hp jh0) =
        some (.ext (.resultList ("byPc:" ++ toString pcId)), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem cellStateQueriesWrapper_deleteCellState_equiv
    (qId contId : Nat) (id : UInt64) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 40 CellStateQueriesWrapper_deleteCellState_prog
        (initDbJvmState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.deleteCellState id] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem cellStateQueriesWrapper_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hclean : jh.getStatic? clsCellStateQueries "$stable" = none) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 CellStateQueriesWrapper_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsCellStateQueriesWrapper "$stable" = some (.i32 8) := by
  have hstat :
      Jvm.stepInstr dbBaseHooks (.getstatic clsCellStateQueries "$stable" "I")
        ⟨0, [], (initDbJvmState [] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨1, [.i32 8], (initDbJvmState [] hp jh).locals, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hclean]; rfl
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, CellStateQueriesWrapper_clinit_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hstat rfl]
    jvm_auto_step
  · simp [Jvm.JvmHeap.getStatic?, Jvm.JvmHeap.setStatic, clsCellStateQueriesWrapper]

theorem upsertCellState_2_init_equiv
    (idVal this0 nameVal descVal extVal serVal serFileVal pcVal contVal : DbVal)
    (gen : UInt64) (auto : UInt32) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsUpsertLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 45 CellStateQueriesWrapper_upsertCellState_2_init_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, idVal), (2, this0), (3, nameVal), (4, descVal),
           (5, extVal), (6, serVal), (7, serFileVal), (8, .i64 gen), (10, .i32 auto),
           (11, pcVal), (12, contVal)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

/-- `upsertCellState$2.invokeSuspend` when `$id = null`: executes `insertCellState` followed by
`lastInsertedRowId().awaitAsOne()` and returns the newly inserted `CellStateId`. -/
theorem upsertCellState_2_invokeSuspend_insert_equiv
    (qId : Nat) (name desc ext ser serFile : String) (gen rowId : UInt64)
    (hp : DbHeap) (hins : hp.insertReturnsSuspended = false)
    (haw : hp.awaitAsOneReturnsSuspended = false) (hrow : hp.lastInsertedRowId = rowId) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    let jh1 := (jh0.alloc (.instance clsUpsertLambda
      [("label", .i32 0), ("$id", .null), ("this$0", .heapRef 0),
       ("$name", .str name), ("$description", .str desc), ("$formatExtension", .str ext),
       ("$serializedCellState", .str ser), ("$serializedCellStateFile", .str serFile),
       ("$generation", .i64 gen), ("$wasAutosaved", .i32 1), ("$patternCollectionId", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 120 CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsCellStateId [("value", .i64 rowId)]) ∧
      endSt.heap.ops = hp.ops ++
        [.insertCellState (some name) (some desc) (some ext) (some ser) (some serFile) gen true none] := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hins haw hrow
  subst hins haw hrow
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

/-- `upsertCellState$2.invokeSuspend` when `$id = some existingId`: executes `updateCellState`
with `existingId` and returns `existingId` without inserting. -/
theorem upsertCellState_2_invokeSuspend_update_equiv
    (qId : Nat) (existingId : UInt64) (name desc ext ser serFile : String) (gen : UInt64)
    (hp : DbHeap) (hupd : hp.updateReturnsSuspended = false) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    let jh1 := (jh0.alloc (.instance clsCellStateId [("value", .i64 existingId)])).2
    let jh2 := (jh1.alloc (.instance clsUpsertLambda
      [("label", .i32 0), ("$id", .heapRef 1), ("this$0", .heapRef 0),
       ("$name", .str name), ("$description", .str desc), ("$formatExtension", .str ext),
       ("$serializedCellState", .str ser), ("$serializedCellStateFile", .str serFile),
       ("$generation", .i64 gen), ("$wasAutosaved", .i32 0), ("$patternCollectionId", .null)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 120 CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jh2) =
        some (.heapRef 3, endSt) ∧
      endSt.jvmHeap.get? 3 = some (.instance clsCellStateId [("value", .i64 existingId)]) ∧
      endSt.heap.ops = hp.ops ++
        [.updateCellState existingId (some name) (some desc) (some ext) (some ser) (some serFile) gen false none] := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hupd
  subst hupd
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem upsertCellState_2_create_equiv
    (idVal this0 nameVal descVal extVal serVal serFileVal pcVal recvVal contVal : DbVal)
    (gen : UInt64) (auto : UInt32) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsUpsertLambda
      [("$id", idVal), ("this$0", this0), ("$name", nameVal), ("$description", descVal),
       ("$formatExtension", extVal), ("$serializedCellState", serVal),
       ("$serializedCellStateFile", serFileVal), ("$generation", .i64 gen),
       ("$wasAutosaved", .i32 auto), ("$patternCollectionId", pcVal)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 40 CellStateQueriesWrapper_upsertCellState_2_create_prog
        (initDbJvmState [(0, .heapRef 0), (1, recvVal), (2, contVal)] hp jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem upsertCellState_2_invoke_equiv
    (txId contId : Nat) (rv : DbVal) (hp : DbHeap) (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsUpsertLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 20 CellStateQueriesWrapper_upsertCellState_2_invoke_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.txWithReturn txId)), (2, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hrv; subst hrv
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem upsertCellState_2_invoke_1_equiv
    (txId contId : Nat) (rv : DbVal) (hp : DbHeap) (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsUpsertLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 20 CellStateQueriesWrapper_upsertCellState_2_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.txWithReturn txId)), (2, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hrv; subst hrv
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem cellStateQueriesWrapper_upsertCellState_equiv
    (qId contId : Nat) (idVal nameVal descVal extVal serVal serFileVal pcVal rv : DbVal)
    (gen : UInt64) (auto : UInt32) (hp : DbHeap)
    (hrefs : [idVal, nameVal, descVal, extVal, serVal, serFileVal, pcVal].all
      (fun v => match v with | .heapRef _ => false | _ => v.isRef) = true)
    (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 125 CellStateQueriesWrapper_upsertCellState_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, idVal), (2, nameVal), (3, descVal), (4, extVal),
           (5, serVal), (6, serFileVal), (7, .i64 gen), (9, .i32 auto),
           (10, pcVal), (11, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hrefs
  rcases hrefs with ⟨hId, hName, hDesc, hExt, hSer, hSerFile, hPc⟩
  rcases hp with ⟨ops, rowId', pI, fI, hI, awS, insS, updS, txRes, clD, lgC, fkE, fkS, pVals⟩
  dsimp only at hrv; subst hrv
  dsimp only
  let hp' : DbHeap := ⟨ops, rowId', pI, fI, hI, awS, insS, updS, some rv, clD, lgC, fkE, fkS, pVals⟩
  let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
    (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
  let st0 := initDbJvmState
    [(0, .heapRef 0), (1, idVal), (2, nameVal), (3, descVal), (4, extVal),
     (5, serVal), (6, serFileVal), (7, .i64 gen), (9, .i32 auto),
     (10, pcVal), (11, .ext (.continuation contId))] hp' jh0
  let o0 : Jvm.HeapObj DbExt := .instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))]
  let o1 : Jvm.HeapObj DbExt := .instance clsUpsertLambda
    [("label", .i32 0), ("$patternCollectionId", pcVal), ("$wasAutosaved", .i32 auto),
     ("$generation", .i64 gen), ("$serializedCellStateFile", serFileVal),
     ("$serializedCellState", serVal), ("$formatExtension", extVal),
     ("$description", descVal), ("$name", nameVal), ("this$0", .heapRef 0),
     ("$id", idVal), ("completion", .null)]
  let stkRest : List DbVal :=
    [.heapRef 2, .i32 46, .str "CellStateQueriesWrapper.kt", .str "upsertCellState-gIV4j7Q",
     .str "com.alexvanyo.composelife.database.CellStateQueriesWrapper",
     .heapRef 1, .i32 0, .ext (.cellStateQueries qId)]
  let arr0 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", .null, .null, .null, .null, .null, .null, .null,
      .null, .null, .null, .null, .null, .null, .null, .null, .null, .null]
  let arr1 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", .null, .null, .null, .null, .null,
      .null, .null, .null, .null, .null, .null, .null, .null, .null, .null]
  let arr2 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", .null, .null, .null,
      .null, .null, .null, .null, .null, .null, .null, .null, .null, .null]
  let arr3 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", .null, .null, .null, .null, .null, .null, .null, .null, .null, .null, .null]
  let arr4 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", extVal, .str "serializedCellState", .null, .null, .null,
      .null, .null, .null, .null, .null, .null]
  let arr5 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", extVal, .str "serializedCellState", serVal, .str "serializedCellStateFile", .null,
      .null, .null, .null, .null, .null, .null]
  let arr5b : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", extVal, .str "serializedCellState", serVal, .str "serializedCellStateFile", serFileVal,
      .str "generation", .boxedLong gen, .null, .null, .null, .null]
  let arr5c : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", extVal, .str "serializedCellState", serVal, .str "serializedCellStateFile", serFileVal,
      .str "generation", .boxedLong gen, .str "wasAutosaved", .boxedBool (auto != 0), .null, .null]
  let arr6 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", idVal, .str "name", nameVal, .str "description", descVal,
      .str "formatExtension", extVal, .str "serializedCellState", serVal, .str "serializedCellStateFile", serFileVal,
      .str "generation", .boxedLong gen, .str "wasAutosaved", .boxedBool (auto != 0),
      .str "patternCollectionId", .null]
  have h1 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 40) CellStateQueriesWrapper_upsertCellState_prog
        0 CellStateQueriesWrapper_upsertCellState_prog st0 =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        40 (CellStateQueriesWrapper_upsertCellState_prog.drop 40)
        ⟨40, idVal :: .i32 3 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr0] }, hp'⟩ := fun _ => rfl
  have h2 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        41 (CellStateQueriesWrapper_upsertCellState_prog.drop 41)
        ⟨41, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr0.set 3 idVal (by show 3 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        48 (CellStateQueriesWrapper_upsertCellState_prog.drop 48)
        ⟨48, nameVal :: .i32 5 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr1] }, hp'⟩ := fun _ => rfl
  have h3 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        49 (CellStateQueriesWrapper_upsertCellState_prog.drop 49)
        ⟨49, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr1.set 5 nameVal (by show 5 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        56 (CellStateQueriesWrapper_upsertCellState_prog.drop 56)
        ⟨56, descVal :: .i32 7 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr2] }, hp'⟩ := fun _ => rfl
  have h4 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        57 (CellStateQueriesWrapper_upsertCellState_prog.drop 57)
        ⟨57, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr2.set 7 descVal (by show 7 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        64 (CellStateQueriesWrapper_upsertCellState_prog.drop 64)
        ⟨64, extVal :: .i32 9 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr3] }, hp'⟩ := fun _ => rfl
  have h5 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        65 (CellStateQueriesWrapper_upsertCellState_prog.drop 65)
        ⟨65, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr3.set 9 extVal (by show 9 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        72 (CellStateQueriesWrapper_upsertCellState_prog.drop 72)
        ⟨72, serVal :: .i32 11 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr4] }, hp'⟩ := fun _ => rfl
  have h6 : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        73 (CellStateQueriesWrapper_upsertCellState_prog.drop 73)
        ⟨73, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr4.set 11 serVal (by show 11 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        80 (CellStateQueriesWrapper_upsertCellState_prog.drop 80)
        ⟨80, serFileVal :: .i32 13 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr5] }, hp'⟩ := fun _ => rfl
  have h7a : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 9) CellStateQueriesWrapper_upsertCellState_prog
        81 (CellStateQueriesWrapper_upsertCellState_prog.drop 81)
        ⟨81, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr5.set 13 serFileVal (by show 13 < 20; decide))] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        90 (CellStateQueriesWrapper_upsertCellState_prog.drop 90)
        ⟨90, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr5b] }, hp'⟩ := fun _ => rfl
  have h7b : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 9) CellStateQueriesWrapper_upsertCellState_prog
        90 (CellStateQueriesWrapper_upsertCellState_prog.drop 90)
        ⟨90, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr5b] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        99 (CellStateQueriesWrapper_upsertCellState_prog.drop 99)
        ⟨99, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr5c] }, hp'⟩ := fun _ => rfl
  have h7c : ∀ f, Jvm.runJvmResFast dbQueryHooks (f + 7) CellStateQueriesWrapper_upsertCellState_prog
        99 (CellStateQueriesWrapper_upsertCellState_prog.drop 99)
        ⟨99, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr5c] }, hp'⟩ =
      Jvm.runJvmResFast dbQueryHooks f CellStateQueriesWrapper_upsertCellState_prog
        106 (CellStateQueriesWrapper_upsertCellState_prog.drop 106)
        ⟨106, pcVal :: .i32 19 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr6] }, hp'⟩ := fun _ => rfl
  have hFinal : Jvm.runJvmResFast dbQueryHooks 18 CellStateQueriesWrapper_upsertCellState_prog
        107 (CellStateQueriesWrapper_upsertCellState_prog.drop 107)
        ⟨107, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr6.set 19 pcVal (by show 19 < 20; decide))] }, hp'⟩ =
      some (rv, ⟨112, [rv], st0.locals,
        { objects := #[o0, o1, .objArray "java/lang/Object" (arr6.set 19 pcVal (by show 19 < 20; decide))] }, hp'⟩) := rfl
  refine ⟨⟨112, [rv], st0.locals,
    { objects := #[o0, o1, .objArray "java/lang/Object" (arr6.set 19 pcVal (by show 19 < 20; decide))] }, hp'⟩, ?_⟩
  apply Jvm.runJvmRes_of_runJvmResFast0 dbQueryHooks 125 CellStateQueriesWrapper_upsertCellState_prog st0 _ rfl
  exact (h1 85).trans
    ((runJvmResFast_aastore_slot2 rfl hId rfl (by show 3 < 20; decide)).trans
    ((h2 77).trans
    ((runJvmResFast_aastore_slot2 rfl hName rfl (by show 5 < 20; decide)).trans
    ((h3 69).trans
    ((runJvmResFast_aastore_slot2 rfl hDesc rfl (by show 7 < 20; decide)).trans
    ((h4 61).trans
    ((runJvmResFast_aastore_slot2 rfl hExt rfl (by show 9 < 20; decide)).trans
    ((h5 53).trans
    ((runJvmResFast_aastore_slot2 rfl hSer rfl (by show 11 < 20; decide)).trans
    ((h6 45).trans
    ((runJvmResFast_aastore_slot2 rfl hSerFile rfl (by show 13 < 20; decide)).trans
    ((h7a 35).trans
    ((h7b 26).trans
    ((h7c 19).trans
    ((runJvmResFast_aastore_slot2 rfl hPc rfl (by show 19 < 20; decide)).trans
      hFinal)))))))))))))))

/-! ### `PatternCollectionQueriesWrapper` (8 methods) & `$insertPatternCollection$2` (5 methods) -/

theorem patternCollectionQueriesWrapper_init_equiv (qId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsPatternCollectionQueriesWrapper [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionQueriesWrapper_init_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.patternCollectionQueries qId))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? 0 =
        some (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState]
    jvm_auto_step 5; dsimp only
    jvm_auto_step
  · rfl

theorem patternCollectionQueriesWrapper_getQueries_equiv (qId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionQueriesWrapper_getQueries_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.patternCollectionQueries qId), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollectionQueriesWrapper_observePatternCollections_equiv (qId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 15 PatternCollectionQueriesWrapper_observePatternCollections_prog
        (initDbJvmState [(0, .heapRef 0)] hp jh0) =
        some (.ext (.queryFlow .getPatternCollections true), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollectionQueriesWrapper_getPatternCollections_equiv (qId contId : Nat) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 PatternCollectionQueriesWrapper_getPatternCollections_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.continuation contId))] hp jh0) =
        some (.ext (.resultList "patternCollections"), endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem patternCollectionQueriesWrapper_updatePatternCollection_equiv
    (qId contId : Nat) (id : UInt64) (url okTs errTs msg : String) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 75 PatternCollectionQueriesWrapper_updatePatternCollection_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, .i64 id), (3, .str url),
           (4, .ext (.instant okTs)), (5, .ext (.instant errTs)),
           (6, .str msg), (7, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++
        [.updatePatternCollection id url (some okTs) (some errTs) (some msg)] := by
  dsimp only
  let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
    (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
  let st0 := initDbJvmState
    [(0, .heapRef 0), (1, .i64 id), (3, .str url),
     (4, .ext (.instant okTs)), (5, .ext (.instant errTs)),
     (6, .str msg), (7, .ext (.continuation contId))] hp jh0
  let o0 : Jvm.HeapObj DbExt := .instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))]
  let stk : List DbVal :=
    [.heapRef 1, .i32 56, .str "PatternCollectionQueriesWrapper.kt", .str "updatePatternCollection-rEf0a3g",
     .str "com.alexvanyo.composelife.database.PatternCollectionQueriesWrapper",
     .i64 id, .str msg, .ext (.instant errTs), .ext (.instant okTs), .str url,
     .ext (.patternCollectionQueries qId)]
  let arr1 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", .boxedLong id,
      .null, .null, .null, .null, .null, .null, .null, .null]
  let arr2 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", .boxedLong id,
      .str "sourceUrl", .str url, .str "lastSuccessfulSynchronizationTimestamp", .ext (.instant okTs),
      .null, .null, .null, .null]
  let arr3 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "id", .boxedLong id,
      .str "sourceUrl", .str url, .str "lastSuccessfulSynchronizationTimestamp", .ext (.instant okTs),
      .str "lastUnsuccessfulSynchronizationTimestamp", .ext (.instant errTs),
      .str "synchronizationFailureMessage", .str msg]
  have h1 : ∀ f, Jvm.runJvmRes dbBaseHooks (f + 30) PatternCollectionQueriesWrapper_updatePatternCollection_prog st0 =
      Jvm.runJvmRes dbBaseHooks f PatternCollectionQueriesWrapper_updatePatternCollection_prog
        ⟨30, stk, st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr1] }, hp⟩ := fun _ => rfl
  have h2 : ∀ f, Jvm.runJvmRes dbBaseHooks (f + 16) PatternCollectionQueriesWrapper_updatePatternCollection_prog
        ⟨30, stk, st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr1] }, hp⟩ =
      Jvm.runJvmRes dbBaseHooks f PatternCollectionQueriesWrapper_updatePatternCollection_prog
        ⟨46, stk, st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr2] }, hp⟩ := fun _ => rfl
  have h3 : Jvm.runJvmRes dbBaseHooks 29 PatternCollectionQueriesWrapper_updatePatternCollection_prog
        ⟨46, stk, st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr2] }, hp⟩ =
      some (.ext .unit, ⟨65, [.ext .unit], st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr3] },
        { hp with ops := hp.ops ++ [.updatePatternCollection id url (some okTs) (some errTs) (some msg)] }⟩) := rfl
  refine ⟨⟨65, [.ext .unit], st0.locals, { objects := #[o0, .objArray "java/lang/Object" arr3] },
    { hp with ops := hp.ops ++ [.updatePatternCollection id url (some okTs) (some errTs) (some msg)] }⟩, ?_, rfl⟩
  change Jvm.runJvmRes dbBaseHooks 75 PatternCollectionQueriesWrapper_updatePatternCollection_prog st0 = _
  rw [h1 45, h2 29, h3]

theorem patternCollectionQueriesWrapper_deletePatternCollection_equiv
    (qId contId : Nat) (id : UInt64) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 40 PatternCollectionQueriesWrapper_deletePatternCollection_prog
        (initDbJvmState [(0, .heapRef 0), (1, .i64 id), (3, .ext (.continuation contId))] hp jh0) =
        some (.ext .unit, endSt) ∧
      endSt.heap.ops = hp.ops ++ [.deletePatternCollection id] := by
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step
  · rfl

theorem patternCollectionQueriesWrapper_clinit_equiv (hp : DbHeap) (jh : Jvm.JvmHeap DbExt)
    (hclean : jh.getStatic? clsPatternCollectionQueries "$stable" = none) :
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 10 PatternCollectionQueriesWrapper_clinit_prog
        (initDbJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsPatternCollectionQueriesWrapper "$stable" = some (.i32 8) := by
  have hstat :
      Jvm.stepInstr dbBaseHooks (.getstatic clsPatternCollectionQueries "$stable" "I")
        ⟨0, [], (initDbJvmState [] hp jh).locals, jh, hp⟩ =
        .inl (some ⟨1, [.i32 8], (initDbJvmState [] hp jh).locals, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hclean]; rfl
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, PatternCollectionQueriesWrapper_clinit_prog]
    rw [Jvm.runJvmResFast_step_of_stepInstr dbBaseHooks rfl (by simp) hstat rfl]
    jvm_auto_step
  · simp [Jvm.JvmHeap.getStatic?, Jvm.JvmHeap.setStatic, clsPatternCollectionQueriesWrapper]

theorem insertPatternCollection_2_init_equiv
    (this0 urlVal okVal errVal msgVal contVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInsertPcLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbBaseHooks 30 PatternCollectionQueriesWrapper_insertPatternCollection_2_init_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, this0), (2, urlVal), (3, okVal),
           (4, errVal), (5, msgVal), (6, contVal)] hp jh0) = some (.unit, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState]; jvm_auto_step

theorem insertPatternCollection_2_invokeSuspend_equiv
    (qId : Nat) (url okTs errTs msg : String) (rowId : UInt64) (hp : DbHeap)
    (hins : hp.insertReturnsSuspended = false)
    (haw : hp.awaitAsOneReturnsSuspended = false)
    (hrow : hp.lastInsertedRowId = rowId) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    let jh1 := (jh0.alloc (.instance clsInsertPcLambda
      [("label", .i32 0), ("this$0", .heapRef 0), ("$sourceUrl", .str url),
       ("$lastSuccessfulSynchronizationTimestamp", .ext (.instant okTs)),
       ("$lastUnsuccessfulSynchronizationTimestamp", .ext (.instant errTs)),
       ("$synchronizationFailureMessage", .str msg)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 100 PatternCollectionQueriesWrapper_insertPatternCollection_2_invokeSuspend_prog
        (initDbJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1) =
        some (.heapRef 2, endSt) ∧
      endSt.jvmHeap.get? 2 = some (.instance clsPatternCollectionId [("value", .i64 rowId)]) ∧
      endSt.heap.ops = hp.ops ++
        [.insertPatternCollection url (some okTs) (some errTs) (some msg)] := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hins haw hrow
  subst hins haw hrow
  dsimp only
  jvm_to_fast
  · dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]
    jvm_auto_step
  · exact ⟨rfl, rfl⟩

theorem insertPatternCollection_2_create_equiv
    (this0 urlVal okVal errVal msgVal recvVal contVal : DbVal) (hp : DbHeap) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInsertPcLambda
      [("this$0", this0), ("$sourceUrl", urlVal),
       ("$lastSuccessfulSynchronizationTimestamp", okVal),
       ("$lastUnsuccessfulSynchronizationTimestamp", errVal),
       ("$synchronizationFailureMessage", msgVal)])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 30 PatternCollectionQueriesWrapper_insertPatternCollection_2_create_prog
        (initDbJvmState [(0, .heapRef 0), (1, recvVal), (2, contVal)] hp jh0) =
        some (.heapRef 1, endSt) := by
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem insertPatternCollection_2_invoke_equiv
    (txId contId : Nat) (rv : DbVal) (hp : DbHeap) (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInsertPcLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 20 PatternCollectionQueriesWrapper_insertPatternCollection_2_invoke_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.txWithReturn txId)), (2, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hrv; subst hrv
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem insertPatternCollection_2_invoke_1_equiv
    (txId contId : Nat) (rv : DbVal) (hp : DbHeap) (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc (.instance clsInsertPcLambda [])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 20 PatternCollectionQueriesWrapper_insertPatternCollection_2_invoke_1_prog
        (initDbJvmState [(0, .heapRef 0), (1, .ext (.txWithReturn txId)), (2, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  rcases hp with ⟨ops, rowId', pI, fI, awS, insS, updS, txRes⟩
  dsimp only at hrv; subst hrv
  dsimp only
  jvm_to_fast
  dsimp only [initDbJvmState, Jvm.initJvmState, List.foldl]; jvm_auto_step

theorem patternCollectionQueriesWrapper_insertPatternCollection_equiv
    (qId contId : Nat) (urlVal okVal errVal msgVal rv : DbVal) (hp : DbHeap)
    (hrefs : [urlVal, okVal, errVal, msgVal].all
      (fun v => match v with | .heapRef _ => false | _ => v.isRef) = true)
    (hrv : hp.txResult = some rv) :
    let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
      (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
    ∃ endSt,
      Jvm.runJvmRes dbQueryHooks 75 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        (initDbJvmState
          [(0, .heapRef 0), (1, urlVal), (2, okVal), (3, errVal),
           (4, msgVal), (5, .ext (.continuation contId))] hp jh0) =
        some (rv, endSt) := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hrefs
  rcases hrefs with ⟨hUrl, hOk, hErr, hMsg⟩
  rcases hp with ⟨ops, rowId', pI, fI, hI, awS, insS, updS, txRes, clD, lgC, fkE, fkS, pVals⟩
  dsimp only at hrv; subst hrv
  dsimp only
  let hp' : DbHeap := ⟨ops, rowId', pI, fI, hI, awS, insS, updS, some rv, clD, lgC, fkE, fkS, pVals⟩
  let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
    (.instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))])).2
  let st0 := initDbJvmState
    [(0, .heapRef 0), (1, urlVal), (2, okVal), (3, errVal),
     (4, msgVal), (5, .ext (.continuation contId))] hp' jh0
  let o0 : Jvm.HeapObj DbExt := .instance clsPatternCollectionQueriesWrapper [("queries", .ext (.patternCollectionQueries qId))]
  let o1 : Jvm.HeapObj DbExt := .instance clsInsertPcLambda
    [("label", .i32 0), ("$synchronizationFailureMessage", msgVal),
     ("$lastUnsuccessfulSynchronizationTimestamp", errVal),
     ("$lastSuccessfulSynchronizationTimestamp", okVal),
     ("$sourceUrl", urlVal), ("this$0", .heapRef 0), ("completion", .null)]
  let stkRest : List DbVal :=
    [.heapRef 2, .i32 40, .str "PatternCollectionQueriesWrapper.kt", .str "insertPatternCollection-OL0RR4s",
     .str "com.alexvanyo.composelife.database.PatternCollectionQueriesWrapper",
     .heapRef 1, .i32 0, .ext (.patternCollectionQueries qId)]
  let arr0 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "sourceUrl", .null, .null, .null, .null, .null, .null, .null]
  let arr1 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "sourceUrl", urlVal,
      .str "lastSuccessfulSynchronizationTimestamp", .null, .null, .null, .null, .null]
  let arr2 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "sourceUrl", urlVal,
      .str "lastSuccessfulSynchronizationTimestamp", okVal,
      .str "lastUnsuccessfulSynchronizationTimestamp", .null, .null, .null]
  let arr3 : Array DbVal :=
    #[.str "this", .heapRef 0, .str "sourceUrl", urlVal,
      .str "lastSuccessfulSynchronizationTimestamp", okVal,
      .str "lastUnsuccessfulSynchronizationTimestamp", errVal,
      .str "synchronizationFailureMessage", .null]
  have h1 : Jvm.runJvmRes dbQueryHooks 75 PatternCollectionQueriesWrapper_insertPatternCollection_prog st0 =
      Jvm.runJvmRes dbQueryHooks 40 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨35, urlVal :: .i32 3 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr0] }, hp'⟩ := rfl
  have h2 : Jvm.runJvmRes dbQueryHooks 39 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨36, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr0.set 3 urlVal (by show 3 < 10; decide))] }, hp'⟩ =
      Jvm.runJvmRes dbQueryHooks 32 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨43, okVal :: .i32 5 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr1] }, hp'⟩ := rfl
  have h3 : Jvm.runJvmRes dbQueryHooks 31 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨44, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr1.set 5 okVal (by show 5 < 10; decide))] }, hp'⟩ =
      Jvm.runJvmRes dbQueryHooks 24 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨51, errVal :: .i32 7 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr2] }, hp'⟩ := rfl
  have h4 : Jvm.runJvmRes dbQueryHooks 23 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨52, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr2.set 7 errVal (by show 7 < 10; decide))] }, hp'⟩ =
      Jvm.runJvmRes dbQueryHooks 16 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨59, msgVal :: .i32 9 :: .heapRef 2 :: stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" arr3] }, hp'⟩ := rfl
  have hFinal : Jvm.runJvmRes dbQueryHooks 15 PatternCollectionQueriesWrapper_insertPatternCollection_prog
        ⟨60, stkRest, st0.locals,
          { objects := #[o0, o1, .objArray "java/lang/Object" (arr3.set 9 msgVal (by show 9 < 10; decide))] }, hp'⟩ =
      some (rv, ⟨65, [rv], st0.locals,
        { objects := #[o0, o1, .objArray "java/lang/Object" (arr3.set 9 msgVal (by show 9 < 10; decide))] }, hp'⟩) := rfl
  refine ⟨⟨65, [rv], st0.locals,
    { objects := #[o0, o1, .objArray "java/lang/Object" (arr3.set 9 msgVal (by show 9 < 10; decide))] }, hp'⟩, ?_⟩
  exact h1.trans
    ((runJvmRes_aastore_slot2 rfl hUrl rfl (by show 3 < 10; decide)).trans
    (h2.trans
    ((runJvmRes_aastore_slot2 rfl hOk rfl (by show 5 < 10; decide)).trans
    (h3.trans
    ((runJvmRes_aastore_slot2 rfl hErr rfl (by show 7 < 10; decide)).trans
    (h4.trans
    ((runJvmRes_aastore_slot2 rfl hMsg rfl (by show 9 < 10; decide)).trans
      hFinal)))))))

/-- Cross-module contract discharge for `CellStateIdAdapter` and
    `CellStateQueriesWrapper.upsertCellState`. -/
theorem database_satisfies_contract :
    ComposeLife.Database.Contract.DatabaseCalleeContract
      (fun (hp : DbHeap) (rowId : UInt64) =>
        hp.insertReturnsSuspended = false ∧
        hp.awaitAsOneReturnsSuspended = false ∧
        hp.lastInsertedRowId = rowId)
      (fun (hp : DbHeap) => hp.updateReturnsSuspended = false)
      (fun (hp : DbHeap) (rv : DbVal) => hp.txResult = some rv)
      (fun selfVal raw jh hp =>
        (Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_decode_prog
          (initDbJvmState [(0, selfVal), (1, .i64 raw)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfVal id jh hp =>
        (Jvm.runJvmRes dbBaseHooks 15 CellStateIdAdapter_encode_prog
          (initDbJvmState [(0, selfVal), (1, .i64 id.value)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun qId name desc ext ser serFile gen hp =>
        let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
          (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
        let jh1 := (jh0.alloc (.instance clsUpsertLambda
          [("label", .i32 0), ("$id", .null), ("this$0", .heapRef 0),
           ("$name", .str name), ("$description", .str desc), ("$formatExtension", .str ext),
           ("$serializedCellState", .str ser), ("$serializedCellStateFile", .str serFile),
           ("$generation", .i64 gen), ("$wasAutosaved", .i32 1), ("$patternCollectionId", .null)])).2
        (Jvm.runJvmRes dbQueryHooks 120 CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
          (initDbJvmState [(0, .heapRef 1), (1, .ext .unit)] hp jh1)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun qId existingId name desc ext ser serFile gen hp =>
        let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
          (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
        let jh1 := (jh0.alloc (.instance clsCellStateId [("value", .i64 existingId)])).2
        let jh2 := (jh1.alloc (.instance clsUpsertLambda
          [("label", .i32 0), ("$id", .heapRef 1), ("this$0", .heapRef 0),
           ("$name", .str name), ("$description", .str desc), ("$formatExtension", .str ext),
           ("$serializedCellState", .str ser), ("$serializedCellStateFile", .str serFile),
           ("$generation", .i64 gen), ("$wasAutosaved", .i32 0), ("$patternCollectionId", .null)])).2
        (Jvm.runJvmRes dbQueryHooks 120 CellStateQueriesWrapper_upsertCellState_2_invokeSuspend_prog
          (initDbJvmState [(0, .heapRef 2), (1, .ext .unit)] hp jh2)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun qId contId idVal nameVal descVal extVal serVal serFileVal pcVal gen auto hp =>
        let jh0 := (({} : Jvm.JvmHeap DbExt).alloc
          (.instance clsCellStateQueriesWrapper [("queries", .ext (.cellStateQueries qId))])).2
        (Jvm.runJvmRes dbQueryHooks 125 CellStateQueriesWrapper_upsertCellState_prog
          (initDbJvmState
            [(0, .heapRef 0), (1, idVal), (2, nameVal), (3, descVal), (4, extVal),
             (5, serVal), (6, serFileVal), (7, .i64 gen), (9, .i32 auto),
             (10, pcVal), (11, .ext (.continuation contId))] hp jh0)).map fun (v, st') => (v, st'.jvmHeap, st'.heap)) where
  adapterDecode := by
    intro selfVal raw jh hp
    rcases cellStateIdAdapter_decode_equiv selfVal raw hp jh with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩
  adapterEncode := by
    intro selfVal id jh hp
    rcases cellStateIdAdapter_encode_equiv selfVal id hp jh with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩
  upsertInsert := by
    intro qId name desc ext ser serFile gen rowId hp ⟨hins, haw, hrow⟩
    rcases upsertCellState_2_invokeSuspend_insert_equiv qId name desc ext ser serFile gen rowId hp hins haw hrow with
      ⟨endSt, hrun, hget, _⟩
    exact ⟨2, endSt.jvmHeap, endSt.heap, by simp [hrun], hget⟩
  upsertUpdate := by
    intro qId existingId name desc ext ser serFile gen hp hupd
    rcases upsertCellState_2_invokeSuspend_update_equiv qId existingId name desc ext ser serFile gen hp hupd with
      ⟨endSt, hrun, hget, _⟩
    exact ⟨3, endSt.jvmHeap, endSt.heap, by simp [hrun], hget⟩
  upsertDispatch := by
    intro qId contId idVal nameVal descVal extVal serVal serFileVal pcVal rv gen auto hp hrefs hrv
    have hrefs' : [idVal, nameVal, descVal, extVal, serVal, serFileVal, pcVal].all
        (fun v => match v with | .heapRef _ => false | _ => v.isRef) = true := by
      rw [← hrefs]; congr 1; funext v; cases v <;> rfl
    rcases cellStateQueriesWrapper_upsertCellState_equiv qId contId idVal nameVal descVal extVal serVal serFileVal pcVal
      rv gen auto hp hrefs' hrv with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩

end Database.KotlinJvmVerification

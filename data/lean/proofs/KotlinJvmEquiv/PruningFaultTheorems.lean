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
import proofs.KotlinJvmEquiv.PruningSafetyTheorems

namespace Data.KotlinJvmVerification
open Data.JvmVerification
open Data.KotlinJvmBytecode

set_option maxRecDepth 20000

local instance : Jvm.HasDefaultIsZero dataBaseHooks := ⟨rfl⟩
local instance (wf rf : Nat) : Jvm.HasDefaultIsZero (psFileHooks wf rf) := ⟨rfl⟩
local instance (wf rf : Nat) : Jvm.HasDefaultIsZero (psMidHooks wf rf) := ⟨rfl⟩
local instance (wf rf af cf pf : Nat) : Jvm.HasDefaultIsZero (psRepoHooks wf rf af cf pf) := ⟨rfl⟩

/-! ### Section E: Public `CellStateRepositoryImpl.pruneUnusedCellStates` Verification -/

private theorem pf_prunePublic_prog_def :
    CellStateRepositoryImpl_pruneUnusedCellStates_prog =
    .aload 0 :: .lconst 0 ::
    .ldcStr "com.alexvanyo.composelife.data.CellStateRepositoryImpl" ::
    .ldcStr "pruneUnusedCellStates" :: .ldcStr "CellStateRepositoryImpl.kt" ::
    .iconst 162 :: .iconst 2 :: .anewarray "java/lang/Object" ::
    .dup :: .iconst 0 :: .ldcStr "this" :: .aastore ::
    .dup :: .iconst 1 :: .aload 0 :: .aastore ::
    .aload 1 ::
    .invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation" "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" ::
    .iconst 1 :: .aconstNull ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo$default" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem pf_pruneDefault_prog_def :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog =
    .iload 4 :: .iconst 1 :: .iand :: .ifeq 7 ::
    .getstatic "kotlin/time/Duration" "Companion" "Lkotlin/time/Duration$Companion;" ::
    .invokevirtual "kotlin/time/Duration$Companion" "getZERO-UwyO8pc" "()J" ::
    .lstore 1 :: .aload 0 :: .lload 1 :: .aload 3 ::
    .invokespecial "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo" "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;" ::
    .areturn :: [] := by
  jvm_rfl

private theorem pf_step_lconst {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat} {n : UInt64}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.lconst n :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .i64 n :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

private theorem pf_step_iand {h : Jvm.JvmHooks DataExt DataHeap} {f pc pc0 : Nat} {a b : UInt32}
    {prog rest : List JvmInstr} {stk : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResFast h (f + 1) prog pc (.iand :: rest) ⟨pc0, .i32 b :: .i32 a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast h f prog (pc + 1) rest ⟨pc + 1, .i32 (a &&& b) :: stk, locs, jh, hp⟩ :=
  Jvm.runJvmResFast_step_of_stepInstr h rfl (by simp) rfl rfl

private def pfPruneHooks (wf rf pf : Nat) : Jvm.JvmHooks DataExt DataHeap :=
  { psMidHooks wf rf with
    stepInvokeStatic := fun st2 c2 m2 d2 =>
      match c2 with
      | "kotlinx/coroutines/BuildersKt" =>
        match m2, d2, st2.stack with
        | "withContext",
            "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            _c2 :: .heapRef fnA :: _ctx2 :: r2 =>
          match st2.jvmHeap.get? fnA with
          | some (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" _) =>
            let jh1 := st2.jvmHeap.writeField fnA "L$0" (.ext (.coroutineScope 0))
            match Jvm.runJvmResFast (psMidHooks wf rf) pf
                CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
                CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
                (initDataJvmState [(0, .heapRef fnA), (1, .ext .unit)] st2.heap jh1) with
            | some (rv, endSt) =>
              .inl (some { st2 with pc := st2.pc + 1, stack := rv :: r2, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
            | none => .inr none
          | _ => (psMidHooks wf rf).stepInvokeStatic st2 c2 m2 d2
        | _, _, _ => (psMidHooks wf rf).stepInvokeStatic st2 c2 m2 d2
      | _ => (psMidHooks wf rf).stepInvokeStatic st2 c2 m2 d2 }

private def pfDefHooks (wf rf pf : Nat) : Jvm.JvmHooks DataExt DataHeap :=
  { psMidHooks wf rf with
    stepInvokeSpecial := fun st' c m d =>
      match c with
      | "com/alexvanyo/composelife/data/CellStateRepositoryImpl" =>
        match m, d, st'.stack with
        | "pruneUnusedAutosavedCellStates-VtjQ1oo",
            "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;",
            c0 :: ma0 :: s0 :: r0 =>
          match Jvm.runJvmResFast (pfPruneHooks wf rf pf) 40
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
              (initDataJvmState [(0, s0), (1, ma0), (3, c0)] st'.heap st'.jvmHeap) with
          | some (rv, endSt) =>
            .inl (some { st' with pc := st'.pc + 1, stack := rv :: r0, heap := endSt.heap, jvmHeap := endSt.jvmHeap })
          | none => .inr none
        | _, _, _ => (psMidHooks wf rf).stepInvokeSpecial st' c m d
      | _ => (psMidHooks wf rf).stepInvokeSpecial st' c m d }

private theorem pf_hPrune_wc {wf rf pf pc fnAddr : Nat}
    {ctx cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {fields : List (String × DataVal)}
    {rv : DataVal} {endSt : DataState}
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fields))
    (hRun : Jvm.runJvmResFast (psMidHooks wf rf) pf
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp
          (jh.writeField fnAddr "L$0" (.ext (.coroutineScope 0)))) = some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (pfPruneHooks wf rf pf)
      ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
      "kotlinx/coroutines/BuildersKt" "withContext"
      "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  rw [show Jvm.stepInvokeStaticGeneric (pfPruneHooks wf rf pf)
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      (pfPruneHooks wf rf pf).stepInvokeStatic
        ⟨pc, cont :: .heapRef fnAddr :: ctx :: rest, locs, jh, hp⟩
        "kotlinx/coroutines/BuildersKt" "withContext"
        "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;"
      from rfl]
  unfold pfPruneHooks
  simp only [hFn, clsPrune2, hRun]

private theorem pf_hDef_prune {wf rf pf pc : Nat}
    {self maxAge cont : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {rv : DataVal} {endSt : DataState}
    (hRun : Jvm.runJvmResFast (pfPruneHooks wf rf pf) 40
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, self), (1, maxAge), (3, cont)] hp jh) =
        some (rv, endSt)) :
    Jvm.stepInvokeSpecialGeneric (pfDefHooks wf rf pf)
      ⟨pc, cont :: maxAge :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo"
      "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have hEq :
      Jvm.stepInvokeSpecialGeneric (pfDefHooks wf rf pf)
        ⟨pc, cont :: maxAge :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo"
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      (match Jvm.runJvmResFast (pfPruneHooks wf rf pf) 40
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
          (initDataJvmState [(0, self), (1, maxAge), (3, cont)] hp jh) with
        | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
        | none => .inr none) := rfl
  rw [hEq, hRun]

private theorem pf_repo_pruneDefault {wf rf af cf pf pc : Nat}
    {self maxAge cont mask marker : DataVal} {rest : List DataVal} {locs : Nat → DataVal}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} {rv : DataVal} {endSt : DataState}
    (hRunDef : Jvm.runJvmResFast (pfDefHooks wf rf pf) 20
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog
        (initDataJvmState [(0, self), (1, maxAge), (3, cont), (4, mask), (5, marker)] hp jh) =
        some (rv, endSt)) :
    Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
      ⟨pc, marker :: mask :: cont :: maxAge :: self :: rest, locs, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo$default"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
      .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩) := by
  have hEq :
      Jvm.stepInvokeStaticGeneric (psRepoHooks wf rf af cf pf)
        ⟨pc, marker :: mask :: cont :: maxAge :: self :: rest, locs, jh, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo$default"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
      (match Jvm.runJvmResFast (pfDefHooks wf rf pf) 20
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog
          (initDataJvmState [(0, self), (1, maxAge), (3, cont), (4, mask), (5, marker)] hp jh) with
        | some (rv, endSt) => .inl (some ⟨pc + 1, rv :: rest, locs, endSt.jvmHeap, endSt.heap⟩)
        | none => .inr none) := rfl
  rw [hEq, hRunDef]

/-- Universal execution of the **public** entrypoint `CellStateRepositoryImpl.pruneUnusedCellStates`
(which delegates via `pruneUnusedAutosavedCellStates-VtjQ1oo$default` with `Duration.ZERO`),
proving `NoDanglingFilePaths`, `NoOrphanAutosaveFiles 0`, `MostRecentAutosaveRetained`,
`PatternCollectionEntriesRetained`, and future-dated file retention! -/
theorem pruneUnusedCellStates_preserves_invariants
    {wf rf af cf pf repoAddr : Nat}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hWf : PsHeapWellFormed hp)
    (hNoDang : NoDanglingFilePaths hp)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hInnerFuel : psPruneInnerFuel hp ≤ pf) :
    ∃ endSt,
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 30
        CellStateRepositoryImpl_pruneUnusedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh) =
        some (.boxedBool true, endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      PsHeapWellFormed endSt.heap ∧
      NoDanglingFilePaths endSt.heap ∧
      NoOrphanAutosaveFiles 0 endSt.heap ∧
      MostRecentAutosaveRetained hp endSt.heap ∧
      PatternCollectionEntriesRetained hp endSt.heap ∧
      (hp.clockNowMs.toNat < 2 ^ 63 →
        ∀ f ∈ hp.files, ∀ m : UInt64,
          f.lastModMs? = some m → m.toNat < 2 ^ 63 → hp.clockNowMs < m →
          f ∈ endSt.heap.files ∧ endSt.heap.findFile? f.path = some f) := by
  -- Step 1: Allocate the 2-element trace array for `pruneUnusedCellStates`
  let arrAddr := jh.objects.size
  have hRepoLt := Jvm.jvmHeap_get?_some_lt hRepo.1
  have hRepoNeArr : repoAddr ≠ arrAddr := by omega
  let jh1 := (jh.alloc (.objArray "java/lang/Object" (Array.replicate 2 (Jvm.JvmVal.null : DataVal)))).2
  have hArr1 : jh1.get? arrAddr = some (.objArray "java/lang/Object" (Array.replicate 2 (Jvm.JvmVal.null : DataVal))) :=
    Jvm.jvmHeap_get?_alloc_self jh _
  let e1 : Array DataVal := (Array.replicate 2 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide)
  let e2 : Array DataVal := e1.set (UInt32.toNat 1) (.heapRef repoAddr) (by simp [e1])
  let jh2 := jh1.set arrAddr (.objArray "java/lang/Object" e1)
  let jh3 := jh2.set arrAddr (.objArray "java/lang/Object" e2)
  have hArr2 : jh2.get? arrAddr = some (.objArray "java/lang/Object" e1) := Jvm.jvmHeap_get?_set_self hArr1
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr :=
    ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_alloc hRepo _) _ hRepoNeArr
  have hRepo3 : PsRepoOnJvmHeap jh3 repoAddr := ps_repoOnJvmHeap_set_ne hRepo2 _ hRepoNeArr
  -- Step 2: Execute inner `pruneUnusedAutosavedCellStates` at `maxAge = 0` under `pfPruneHooks wf rf pf`
  let hPrune : Jvm.JvmHooks DataExt DataHeap := pfPruneHooks wf rf pf
  -- Note: `hPrune` behaves identically to `psRepoHooks wf rf af cf pf` on `pruneUnusedAutosavedCellStates_prog`!
  -- Let's run `pruneUnusedAutosavedCellStates_prog` at `maxAge = 0` on `(hp, jh3)` directly via `ps_prune2_exec`:
  let fnAddr := jh3.objects.size
  have hNeAddr3 : repoAddr ≠ fnAddr := by have := Jvm.jvmHeap_get?_some_lt hRepo3.1; omega
  let jhA1 := (jh3.allocFast (.instance clsPrune2 [])).2
  have hFnA1 : jhA1.get? fnAddr = some (.instance clsPrune2 []) := ps_allocFast_get?_self jh3 _
  have hRepoA1 : PsRepoOnJvmHeap jhA1 repoAddr := by
    rw [show jhA1 = (jh3.alloc (.instance clsPrune2 [])).2 from ps_allocFast_snd_eq_alloc _ _]
    exact ps_repoOnJvmHeap_alloc hRepo3 _
  let jhA2 := jhA1.setFast fnAddr (.instance clsPrune2
    [("this$0", .heapRef repoAddr), ("$maxAge", .i64 0), ("label", .i32 0)])
  have hJhA2Eq : jhA2 = jhA1.set fnAddr (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 0), ("label", .i32 0)]) := ps_setFast_eq_set _ _ _
  have hFnA2 : jhA2.get? fnAddr = some (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 0), ("label", .i32 0)]) := by
    rw [hJhA2Eq]; exact Jvm.jvmHeap_get?_set_self hFnA1
  have hRepoA2 : PsRepoOnJvmHeap jhA2 repoAddr := by
    rw [hJhA2Eq]; exact ps_repoOnJvmHeap_set_ne hRepoA1 _ hNeAddr3
  let arrA := jhA2.objects.size
  let jhA3 := (jhA2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2
  have hFnNeArrA : fnAddr ≠ arrA := by have := Jvm.jvmHeap_get?_some_lt hFnA2; omega
  have hRepoNeArrA : repoAddr ≠ arrA := by have := Jvm.jvmHeap_get?_some_lt hRepoA2.1; omega
  let ea1 : Array DataVal := (Array.replicate 4 (Jvm.JvmVal.null : DataVal)).set (UInt32.toNat 0) (.str "this") (by decide)
  let ea2 : Array DataVal := ea1.set (UInt32.toNat 1) (.heapRef repoAddr) (by simp [ea1])
  let ea3 : Array DataVal := ea2.set (UInt32.toNat 2) (.str "maxAge") (by simp [ea2, ea1])
  let ea4 : Array DataVal := ea3.set (UInt32.toNat 3) (.boxedLong 0) (by simp [ea3, ea2, ea1])
  let jhA7 := (((jhA3.set arrA (.objArray "java/lang/Object" ea1)).set arrA
    (.objArray "java/lang/Object" ea2)).set arrA (.objArray "java/lang/Object" ea3)).set arrA
    (.objArray "java/lang/Object" ea4)
  have hRepoA7 : PsRepoOnJvmHeap jhA7 repoAddr :=
    ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_set_ne
      (ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_alloc hRepoA2 _) _ hRepoNeArrA) _ hRepoNeArrA) _ hRepoNeArrA) _ hRepoNeArrA
  have hFnA7 : jhA7.get? fnAddr = some (.instance clsPrune2
      [("this$0", .heapRef repoAddr), ("$maxAge", .i64 0), ("label", .i32 0)]) := by
    have hFnA3 : jhA3.get? fnAddr = some (.instance clsPrune2
        [("this$0", .heapRef repoAddr), ("$maxAge", .i64 0), ("label", .i32 0)]) := by
      have hlt := Jvm.jvmHeap_get?_some_lt hFnA2
      simpa [jhA3, Jvm.jvmHeap_get?_alloc_old jhA2 _ hlt] using hFnA2
    rw [Jvm.jvmHeap_get?_set_ne _ _ hFnNeArrA, Jvm.jvmHeap_get?_set_ne _ _ hFnNeArrA,
      Jvm.jvmHeap_get?_set_ne _ _ hFnNeArrA, Jvm.jvmHeap_get?_set_ne _ _ hFnNeArrA]
    exact hFnA3
  let jhA7' := jhA7.writeField fnAddr "L$0" (.ext (.coroutineScope 0))
  have hJhA7'Eq : jhA7' = jhA7.set fnAddr (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 0), ("label", .i32 0)]) :=
    ps_writeField_eq_set hFnA7 "L$0" (.ext (.coroutineScope 0))
  have hFnA7' : jhA7'.get? fnAddr = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 0), ("label", .i32 0)]) := by
    rw [hJhA7'Eq]; exact Jvm.jvmHeap_get?_set_self hFnA7
  have hRepoA7' : PsRepoOnJvmHeap jhA7' repoAddr := by
    rw [hJhA7'Eq]; exact ps_repoOnJvmHeap_set_ne hRepoA7 _ hNeAddr3
  rcases ps_prune2_exec (psMidHooks wf rf) (ps_prune2Compat_psMidHooks wf rf)
      hNeAddr3 hRepoA7' hFnA7' hWf hLid hInnerFuel with
    ⟨innerEnd, lists', sets', iters', nextSid', nextIid', hInnerRun, hInnerRepo, hInnerHp⟩
  have hBasePrune : PsBaseHookCompat hPrune :=
    { isZero?_eq := rfl, checkCast_eq := rfl, isSubtypeOf_eq := rfl, checkInstanceOf_eq := rfl,
      beqRefExt_eq := rfl, extDisjoint_eq := rfl, resolveStatic_eq := rfl, stepNewClass_eq := rfl,
      stepInvokeInterface_eq := rfl, stepInvokeDynamic_eq := rfl, formatConcatArgExt_eq := rfl }
  have hRunInnerPrune :
      Jvm.runJvmResFast hPrune 40
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3) =
      some (.boxedBool true,
        ⟨36, [.boxedBool true],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    have hAux : ∀ (h : Jvm.JvmHooks DataExt DataHeap) (hB : PsBaseHookCompat h),
        (∀ st, h.stepInvokeSpecial st
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V" =
        dataStepInvokeSpecial st
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V") →
        (∀ st, h.stepInvokeStatic st "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" =
          dataStepInvokeStatic st "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;") →
        (Jvm.stepInvokeStaticGeneric h
          ⟨35, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals,
            jhA7, hp⟩
          "kotlinx/coroutines/BuildersKt" "withContext"
          "(Lkotlin/coroutines/CoroutineContext;Lkotlin/jvm/functions/Function2;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
          .inl (some ⟨36, [.boxedBool true],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals,
            innerEnd.jvmHeap, innerEnd.heap⟩)) →
        Jvm.runJvmResFast h 40
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog
          (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3) =
        some (.boxedBool true,
          ⟨36, [.boxedBool true],
            (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals,
            innerEnd.jvmHeap, innerEnd.heap⟩) := by
      intro h hB hSp hLongS hWC
      let locs := (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals
      have hL0 : locs 0 = .heapRef repoAddr := rfl
      have hL1 : locs 1 = .i64 0 := rfl
      have hL3 : locs 3 = .ext (.continuation 0) := rfl
      have hSubRepo : (clsCellStateRepositoryImpl == "com/alexvanyo/composelife/data/CellStateRepositoryImpl" ||
          h.isSubtypeOf clsCellStateRepositoryImpl "com/alexvanyo/composelife/data/CellStateRepositoryImpl") = true := by
        rw [hB.isSubtypeOf_eq]; rfl
      have hGetIO : Jvm.stepInvokeInterfaceGeneric h ⟨2, [.ext (.dispatchers 0)], locs, jh3, hp⟩
          "com/alexvanyo/composelife/dispatchers/ComposeLifeDispatchers" "getIO"
          "()Lkotlin/coroutines/CoroutineContext;" = .inl (some ⟨3, [.ext .coroutineContext], locs, jh3, hp⟩) := by
        change h.stepInvokeInterface _ _ _ _ = _; rw [hB.stepInvokeInterface_eq]; rfl
      have hPruneInit : Jvm.stepInvokeSpecialGeneric h
          ⟨8, [.null, .i64 0, .heapRef repoAddr, .heapRef fnAddr, .heapRef fnAddr, .ext .coroutineContext],
            locs, jhA1, hp⟩
          "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" "<init>"
          "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;)V" =
          .inl (some ⟨9, [.heapRef fnAddr, .ext .coroutineContext], locs, jhA2, hp⟩) := by
        change h.stepInvokeSpecial _ _ _ _ = _; rw [hSp]; rfl
      have hCastFn2 : Jvm.evalCheckCast h jhA2 "kotlin/jvm/functions/Function2" (.heapRef fnAddr) =
          some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hB hFnA2
      have hArrA3 : jhA3.get? arrA = some (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal))) :=
        Jvm.jvmHeap_get?_alloc_self jhA2 _
      let jhA4 := jhA3.set arrA (.objArray "java/lang/Object" ea1)
      have hArrA4 : jhA4.get? arrA = some (.objArray "java/lang/Object" ea1) := Jvm.jvmHeap_get?_set_self hArrA3
      have hRepoA4 : PsRepoOnJvmHeap jhA4 repoAddr :=
        ps_repoOnJvmHeap_set_ne (ps_repoOnJvmHeap_alloc hRepoA2 _) _ hRepoNeArrA
      let jhA5 := jhA4.set arrA (.objArray "java/lang/Object" ea2)
      have hArrA5 : jhA5.get? arrA = some (.objArray "java/lang/Object" ea2) := Jvm.jvmHeap_get?_set_self hArrA4
      let jhA6 := jhA5.set arrA (.objArray "java/lang/Object" ea3)
      have hArrA6 : jhA6.get? arrA = some (.objArray "java/lang/Object" ea3) := Jvm.jvmHeap_get?_set_self hArrA5
      have hLongVal : ∀ jhX, Jvm.stepInvokeStaticGeneric h
          ⟨31, [.i64 0, .i32 3, .heapRef arrA, .heapRef arrA, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
          "java/lang/Long" "valueOf" "(J)Ljava/lang/Long;" =
          .inl (some ⟨32, [.boxedLong 0, .i32 3, .heapRef arrA, .heapRef arrA, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) := by
        intro jhX; change h.stepInvokeStatic _ _ _ _ = _; rw [hLongS]; rfl
      have hWrap : ∀ jhX, Jvm.stepInvokeStaticGeneric h
          ⟨34, [.ext (.continuation 0), .heapRef arrA, .i32 164,
                .str "CellStateRepositoryImpl.kt", .str "pruneUnusedAutosavedCellStates-VtjQ1oo",
                .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
                .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩
          "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
          "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
          .inl (some ⟨35, [.ext (.continuation 0), .heapRef fnAddr, .ext .coroutineContext], locs, jhX, hp⟩) :=
        fun _ => rfl
      have hCompatRepo : Jvm.isArrayElemCompat h jhA4 "java/lang/Object" (.heapRef repoAddr) = true := by
        simp [Jvm.isArrayElemCompat, hRepoA4.1]
      change Jvm.runJvmResFast h (2 + 38)
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog 0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_prog ⟨0, [], locs, jh3, hp⟩ = _
      conv => lhs; arg 5; rw [ps_prune_outer_prog_def]
      rw [ps_step_aload, hL0, ps_step_getfield hRepo3.1 hSubRepo rfl,
        Jvm.runJvmResFast_invokeinterface_step h hGetIO,
        ps_step_newClass hB,
        show (jh3.allocFast (.instance "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" [])).2 = jhA1 from rfl,
        ps_step_dup, ps_step_aload, hL0, ps_step_lload, hL1,
        ps_step_aconstNull, Jvm.runJvmResFast_invokespecial_step h hPruneInit,
        ps_step_checkcast hCastFn2, ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr,
        ps_step_iconst, ps_step_iconst, Jvm.runJvmResFast_anewarray h (by decide),
        show UInt32.toNat 4 = 4 from rfl,
        show (jhA2.alloc (.objArray "java/lang/Object" (Array.replicate 4 (Jvm.JvmVal.null : DataVal)))).2 = jhA3 from rfl,
        ps_step_dup, ps_step_iconst, ps_step_ldcStr,
        ps_step_aastore_obj (idx := 0) hArrA3 (by decide) (by decide) rfl,
        ps_step_dup, ps_step_iconst, ps_step_aload, hL0,
        ps_step_aastore_obj (idx := 1) hArrA4 (by decide) (by simp [ea1]) hCompatRepo,
        ps_step_dup, ps_step_iconst, ps_step_ldcStr,
        ps_step_aastore_obj (idx := 2) hArrA5 (by decide) (by simp [ea2, ea1]) rfl,
        ps_step_dup, ps_step_iconst, ps_step_lload, hL1,
        Jvm.runJvmResFast_invokestatic_step h (hLongVal jhA6),
        ps_step_aastore_obj (idx := 3) hArrA6 (by decide) (by simp [ea3, ea2, ea1]) rfl,
        ps_step_aload, hL3, Jvm.runJvmResFast_invokestatic_step h (hWrap jhA7),
        Jvm.runJvmResFast_invokestatic_step h hWC, ps_step_areturn]
    exact hAux hPrune hBasePrune (fun _ => rfl) (fun _ => rfl) (pf_hPrune_wc hFnA7 hInnerRun)
  -- Step 3: Execute `pruneUnusedAutosavedCellStates-VtjQ1oo$default` (12 instructions)
  have hRunDefault :
      Jvm.runJvmResFast (pfDefHooks wf rf pf) 20
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog
        (initDataJvmState
          [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0)), (4, .i32 1), (5, .null)]
          hp jh3) =
      some (.boxedBool true,
        ⟨11, [.boxedBool true],
          setLocal (initDataJvmState
            [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0)), (4, .i32 1), (5, .null)]
            hp jh3).locals 1 (.i64 0),
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    haveI : Jvm.HasDefaultIsZero (pfDefHooks wf rf pf) := ⟨rfl⟩
    let locsD := (initDataJvmState
      [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0)), (4, .i32 1), (5, .null)] hp jh3).locals
    have hD0 : locsD 0 = .heapRef repoAddr := rfl
    have hD3 : locsD 3 = .ext (.continuation 0) := rfl
    have hD4 : locsD 4 = .i32 1 := rfl
    have hResDur : (pfDefHooks wf rf pf).resolveStatic ⟨4, [], locsD, jh3, hp⟩
        "kotlin/time/Duration" "Companion" "Lkotlin/time/Duration$Companion;" = some (.ext .durationCompanion) := rfl
    have hGetZero : Jvm.stepInvokeVirtualGeneric (pfDefHooks wf rf pf) ⟨5, [.ext .durationCompanion], locsD, jh3, hp⟩
        "kotlin/time/Duration$Companion" "getZERO-UwyO8pc" "()J" = .inl (some ⟨6, [.i64 0], locsD, jh3, hp⟩) := rfl
    have hCallPrune : Jvm.stepInvokeSpecialGeneric (pfDefHooks wf rf pf)
        ⟨10, [.ext (.continuation 0), .i64 0, .heapRef repoAddr], setLocal locsD 1 (.i64 0), jh3, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo"
        "(JLkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨11, [.boxedBool true], setLocal locsD 1 (.i64 0), innerEnd.jvmHeap, innerEnd.heap⟩) :=
      pf_hDef_prune (endSt := ⟨36, [.boxedBool true],
        (initDataJvmState [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0))] hp jh3).locals,
        innerEnd.jvmHeap, innerEnd.heap⟩) hRunInnerPrune
    change Jvm.runJvmResFast (pfDefHooks wf rf pf) (8 + 12)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_VtjQ1oo_default_prog ⟨0, [], locsD, jh3, hp⟩ = _
    conv => lhs; arg 5; rw [pf_pruneDefault_prog_def]
    rw [ps_step_iload, hD4, ps_step_iconst, pf_step_iand,
      Jvm.runJvmResFast_ifeq_fallthrough (pfDefHooks wf rf pf) (by rfl),
      ps_step_getstatic (ps_getStatic?_eq_none_of_statics_nil hRepo3.2 _ _) hResDur,
      Jvm.runJvmResFast_invokevirtual_step (pfDefHooks wf rf pf) hGetZero,
      ps_step_lstore, ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hD0,
      ps_step_lload, ps_setLocal_self,
      ps_step_aload, ps_setLocal_ne _ _ _ _ (by decide), hD3,
      Jvm.runJvmResFast_invokespecial_step (pfDefHooks wf rf pf) hCallPrune, ps_step_areturn]
  -- Step 4: Execute public `CellStateRepositoryImpl.pruneUnusedCellStates` (22 instructions)
  have hRunPub :
      Jvm.runJvmResFast (psRepoHooks wf rf af cf pf) 30
        CellStateRepositoryImpl_pruneUnusedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedCellStates_prog
        (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh) =
      some (.boxedBool true,
        ⟨21, [.boxedBool true],
          (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh).locals,
          innerEnd.jvmHeap, innerEnd.heap⟩) := by
    let h := psRepoHooks wf rf af cf pf
    let locsP := (initDataJvmState [(0, .heapRef repoAddr), (1, .ext (.continuation 0))] hp jh).locals
    have hP0 : locsP 0 = .heapRef repoAddr := rfl
    have hP1 : locsP 1 = .ext (.continuation 0) := rfl
    have hCompatRepo : Jvm.isArrayElemCompat h jh2 "java/lang/Object" (.heapRef repoAddr) = true := by
      simp [Jvm.isArrayElemCompat, hRepo2.1]
    have hWrap : Jvm.stepInvokeStaticGeneric h
        ⟨17, [.ext (.continuation 0), .heapRef arrAddr, .i32 162, .str "CellStateRepositoryImpl.kt",
              .str "pruneUnusedCellStates", .str "com.alexvanyo.composelife.data.CellStateRepositoryImpl",
              .i64 0, .heapRef repoAddr], locsP, jh3, hp⟩
        "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
        "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" =
        .inl (some ⟨18, [.ext (.continuation 0), .i64 0, .heapRef repoAddr], locsP, jh3, hp⟩) := rfl
    have hCallDef : Jvm.stepInvokeStaticGeneric h
        ⟨20, [.null, .i32 1, .ext (.continuation 0), .i64 0, .heapRef repoAddr], locsP, jh3, hp⟩
        "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "pruneUnusedAutosavedCellStates-VtjQ1oo$default"
        "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;JLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
        .inl (some ⟨21, [.boxedBool true], locsP, innerEnd.jvmHeap, innerEnd.heap⟩) :=
      pf_repo_pruneDefault (endSt := ⟨11, [.boxedBool true],
        setLocal (initDataJvmState
          [(0, .heapRef repoAddr), (1, .i64 0), (3, .ext (.continuation 0)), (4, .i32 1), (5, .null)]
          hp jh3).locals 1 (.i64 0),
        innerEnd.jvmHeap, innerEnd.heap⟩) hRunDefault
    change Jvm.runJvmResFast h (8 + 22)
        CellStateRepositoryImpl_pruneUnusedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedCellStates_prog ⟨0, [], locsP, jh, hp⟩ = _
    conv => lhs; arg 5; rw [pf_prunePublic_prog_def]
    rw [ps_step_aload, hP0, pf_step_lconst, ps_step_ldcStr, ps_step_ldcStr, ps_step_ldcStr,
      ps_step_iconst, ps_step_iconst, Jvm.runJvmResFast_anewarray h (by decide),
      show UInt32.toNat 2 = 2 from rfl,
      show (jh.alloc (.objArray "java/lang/Object" (Array.replicate 2 (Jvm.JvmVal.null : DataVal)))).2 = jh1 from rfl,
      ps_step_dup, ps_step_iconst, ps_step_ldcStr,
      ps_step_aastore_obj (idx := 0) hArr1 (by decide) (by decide) rfl,
      ps_step_dup, ps_step_iconst, ps_step_aload, hP0,
      ps_step_aastore_obj (idx := 1) hArr2 (by decide) (by simp [e1]) hCompatRepo,
      ps_step_aload, hP1, Jvm.runJvmResFast_invokestatic_step h hWrap,
      ps_step_iconst, ps_step_aconstNull, Jvm.runJvmResFast_invokestatic_step h hCallDef,
      ps_step_areturn]
  -- Step 5: Derive all invariants from `hInnerHp` (identical post-heap to `ps_pruneUnusedAutosavedCellStates_exec` at `maxAge = 0`!)
  have hHpEnd : innerEnd.heap = { hp with
      lists := lists', sets := sets', iters := iters'
      pathLinks := (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks
      nextListId := hp.nextListId + 3, nextSetId := nextSid', nextIterId := nextIid'
      files := hp.files.filter (fun f => !psShouldDeleteFile hp 0 f)
      deletedPaths := ((hp.files.filter (psShouldDeleteFile hp 0)).map (·.path)).reverse ++ hp.deletedPaths } := by
    rw [hInnerHp, ps_pruneStepFiles_eq_shouldDelete hWf 0]
  have hWf' : PsHeapWellFormed innerEnd.heap := by
    rw [hHpEnd]; exact ps_heapWellFormed_after_prune hWf 0 lists' sets' iters' (hp.nextListId + 3) nextSid' nextIid'
  refine ⟨_, hRunPub, hInnerRepo, hWf', ?_, ?_, ?_, ?_, ?_⟩
  · -- NoDanglingFilePaths
    intro entry hRow rp hCol
    rw [hHpEnd] at hRow
    rcases List.mem_map.mp (hNoDang entry hRow rp hCol) with ⟨f, hfMem, hfPath⟩
    have hNotDel := ps_not_shouldDelete_of_referenced_db_row hWf 0 hRow hCol hfMem hfPath
    rw [hHpEnd]; exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfMem, by simp [hNotDel]⟩, hfPath⟩
  · -- NoOrphanAutosaveFiles 0
    intro f hf hDir hOld
    rw [hHpEnd] at hf
    rcases List.mem_filter.mp hf with ⟨hfOrig, hfNotDel⟩
    have hDelFalse : psShouldDeleteFile hp 0 f = false := by simpa using hfNotDel
    unfold psShouldDeleteFile at hDelFalse
    have hNeDir : (psAutosaveDir == f.path) = false := beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile f hfOrig))
    have hRelEq : innerEnd.heap.relativeOf f.path psBasePath = hp.relativeOf f.path psBasePath := by
      have hfEnd : f ∈ innerEnd.heap.files := by rw [hHpEnd]; exact List.mem_filter.mpr ⟨hfOrig, hfNotDel⟩
      unfold DataHeap.relativeOf DataHeap.findFile?
      rw [ps_find?_of_mem_nodup hWf'.filePathsUnique hfEnd,
        ps_find?_of_mem_nodup hWf.filePathsUnique hfOrig, hHpEnd]
      simp only [List.find?_cons, hNeDir, Bool.false_and]
    rw [hRelEq, hHpEnd]; dsimp only
    cases hCont : (psAutosavedRelPaths hp.dbCellStates).contains (hp.relativeOf f.path psBasePath) with
    | true => exact List.contains_iff_mem.mp hCont
    | false =>
      have hOld' : i64Slt 0 (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs) = true := by
        simpa [hHpEnd] using hOld
      simp only [hDir, beq_self_eq_true, hCont, Bool.not_false, Bool.true_and, hOld'] at hDelFalse
      cases hDelFalse
  · -- MostRecentAutosaveRetained
    refine ⟨by simp [psMostRecentAutosaved, DataHeap.mostRecentAutosaved?, hHpEnd],
      fun rid row relPath hRecent hCol => ?_⟩
    have hRowMem := (List.mem_filter.mp (ps_mem_of_maxByCellStateId?_eq_some hRecent)).1
    rw [hHpEnd]; exact ps_findFile?_filter_of_not_deleted hWf 0 hRowMem hCol
  · -- PatternCollectionEntriesRetained
    refine ⟨by simp [psPatternCollectionRows, hHpEnd],
      fun entry hRow _ => ⟨by rw [hHpEnd]; exact hRow, fun relPath hCol => ?_⟩⟩
    rw [hHpEnd]; exact ps_findFile?_filter_of_not_deleted hWf 0 hRow hCol
  · -- Future-dated files retained
    intro hNowSigned f hf m hMod hmSigned hFuture
    have hNotDel : psShouldDeleteFile hp 0 f = false := by
      unfold psShouldDeleteFile
      have hSlt : i64Slt 0 (hp.clockNowMs - f.lastModMs?.getD hp.clockNowMs) = false := by
        rw [hMod]; exact ps_i64Slt_future_false hNowSigned hmSigned (by decide) hFuture
      simp [hSlt]
    refine ⟨?_, ?_⟩
    · rw [hHpEnd]; exact List.mem_filter.mpr ⟨hf, by simp [hNotDel]⟩
    · rw [hHpEnd]; unfold DataHeap.findFile?
      exact ps_findFile?_filter_preserved hWf.filePathsUnique
        (ps_find?_of_mem_nodup hWf.filePathsUnique hf) (by simp [hNotDel])

/-! ### Section F: Universal `IOException` Fault-Path Verification Over Lifted `catch (exception: Exception)` Handler -/

/-- Fault-injection `JvmThrowHook` modeling `AsyncFileSystem.delete` throwing an `IOException`
(represented as `.ext (.exception msg)`, matching `java/lang/Exception` and `java/lang/Throwable`
in `dataExtMatchesClass`) when invoked on `failPath`. All other instructions and paths proceed
normally (`none`). -/
def psDeleteIOExceptionThrowHook (failPath : String) (msg : String) :
    Jvm.JvmThrowHook DataExt DataHeap :=
  fun st instr =>
    match instr, st.stack with
    | .invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default" _,
        _ :: _ :: _ :: _ :: .ext (.okioPath p) :: _ :: _ =>
      if p == failPath then some (.ext (.exception msg), st.jvmHeap, st.heap) else none
    | _, _ => none

private theorem pf_prune2_handlers_def :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers =
    [Jvm.JvmExceptionHandler.mk 180 229 400 (some "java/lang/Exception"),
     Jvm.JvmExceptionHandler.mk 268 349 400 (some "java/lang/Exception"),
     Jvm.JvmExceptionHandler.mk 392 399 400 (some "java/lang/Exception")] := by
  jvm_rfl

private theorem pf_prune2_drop400 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 400 =
    .astore 14 :: .aload 6 ::
    .invokestatic "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getLogger$p" "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/logging/Logger;" ::
    .aload 14 :: .checkcast "java/lang/Throwable" :: .aconstNull ::
    .invokedynamic "LambdaMetafactory" "REF_invokeStatic com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend$lambda$1$0:()Ljava/lang/String;" "()Lkotlin/jvm/functions/Function0;" ::
    .iconst 2 :: .aconstNull ::
    .invokestatic "com/alexvanyo/composelife/logging/Logger" "e$default" "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V" ::
    .aload 2 ::
    .invokeinterface "kotlinx/coroutines/CoroutineScope" "getCoroutineContext" "()Lkotlin/coroutines/CoroutineContext;" ::
    .invokestatic "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" ::
    .iconst 0 :: .istore 21 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 415 := by
  jvm_rfl

private theorem pf_prune2_drop419 :
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 419 =
    .iconst 0 ::
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 420 := by
  jvm_rfl

private theorem pf_hstep_normal {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 : Nat} {instr : JvmInstr} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    {st' : DataState}
    (hNotAthrow : match instr with | .athrow => False | _ => True)
    (hNotBr : Jvm.isBranchInstr instr = false)
    (hNoThrow : (if Jvm.canThrowInstr instr then throwHook ⟨pc, stk, locs, jh, hp⟩ instr else none) = none)
    (hStep : Jvm.stepInstr h instr ⟨pc, stk, locs, jh, hp⟩ = .inl (some st'))
    (hPc : st'.pc = pc + 1) :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h handlers throwHook f prog (pc + 1) rest st' := by
  cases instr
  case athrow => exact False.elim hNotAthrow
  all_goals
    simp only [Jvm.runJvmResWithHandlersFast, hNotBr, Bool.false_eq_true, ↓reduceIte, hNoThrow, hStep, hPc]

private theorem pf_hstep_areturn {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 : Nat} {prog rest : List JvmInstr} {v : DataVal} {stk : List DataVal}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap} :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (.areturn :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      some (.returned v, ⟨pc, v :: stk, locs, jh, hp⟩) := rfl

private def pfPureStep (instr : JvmInstr) (stk : List DataVal) (locs : Nat → DataVal) :
    Option (List DataVal × (Nat → DataVal)) :=
  match instr, stk with
  | .nop, _ => some (stk, locs)
  | .aload n, _ => some (locs n :: stk, locs)
  | .iload n, _ => some (locs n :: stk, locs)
  | .lload n, _ => some (locs n :: stk, locs)
  | .astore n, v :: s => some (s, setLocal locs n v)
  | .istore n, v :: s => some (s, setLocal locs n v)
  | .lstore n, v :: s => some (s, setLocal locs n v)
  | .iconst k, _ => some (.i32 k :: stk, locs)
  | .lconst k, _ => some (.i64 k :: stk, locs)
  | .aconstNull, _ => some (.null :: stk, locs)
  | .ldcStr s, _ => some (.str s :: stk, locs)
  | .dup, v :: _ => if v.isCat2 then none else some (v :: stk, locs)
  | .pop, v :: s => if v.isCat2 then none else some (s, locs)
  | _, _ => none

private theorem pf_hstep_pure {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 : Nat} {instr : JvmInstr} {prog rest : List JvmInstr}
    {stk stk' : List DataVal} {locs locs' : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hPure : pfPureStep instr stk locs = some (stk', locs')) :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h handlers throwHook f prog (pc + 1) rest ⟨pc + 1, stk', locs', jh, hp⟩ := by
  cases instr <;> cases stk <;> simp only [pfPureStep, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hPure
  all_goals
    first
    | (rcases hPure with ⟨rfl, rfl⟩; exact pf_hstep_normal trivial rfl rfl rfl rfl)
    | (rename_i hd tl; cases hcat : hd.isCat2 <;> simp [hcat] at hPure
       rcases hPure with ⟨rfl, rfl⟩
       exact pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; simp only [hcat, Bool.false_eq_true, ↓reduceIte]) rfl)

private theorem pf_dispatchBranch_eq_evalBranchTarget {h : Jvm.JvmHooks DataExt DataHeap}
    {α : Type} (pc : Nat) (instr : JvmInstr) (stack : List DataVal)
    (onTaken : Nat → List DataVal → Option α) (onFallthrough : List DataVal → Option α) :
    Jvm.dispatchBranch h pc instr stack onTaken onFallthrough =
      match Jvm.evalBranchTarget h pc instr stack with
      | some (true, target, s) => onTaken target s
      | some (false, _, s) => onFallthrough s
      | none => none := by
  cases instr <;> simp [Jvm.dispatchBranch, Jvm.evalBranchTarget] <;>
    rcases stack with _ | ⟨v0, s0⟩ <;> try rfl
  all_goals first
  | ((split <;> rfl); done)
  | ((cases h0 : h.isZero? v0 <;> simp [h0] <;> try (split <;> rfl)); done)
  | ((cases h0 : v0.asI32? <;> simp [h0] <;> try (split <;> rfl)); done)
  | (rcases s0 with _ | ⟨v1, s⟩ <;> try dsimp <;> first
    | rfl
    | ((cases h1 : v1.asI32? with
        | none => simp
        | some _ => cases h0 : v0.asI32? with
          | none => simp
          | some _ => simp; split <;> rfl); done)
    | ((cases h1 : Jvm.JvmVal.refEq? h.beqRefExt v1 v0 h.extDisjointFromHeap <;> simp <;> try (split <;> rfl)); done))

private theorem pf_hstep_branch_taken {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 target : Nat} {instr : JvmInstr} {prog rest : List JvmInstr}
    {stk s' : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hBr : Jvm.isBranchInstr instr = true)
    (hEv : Jvm.evalBranchTarget h pc instr stk = some (true, target, s')) :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h handlers throwHook f prog target (prog.drop target) ⟨target, s', locs, jh, hp⟩ := by
  have h1 :
      Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
        match Jvm.evalBranchTarget h pc instr stk with
        | some (true, t, s) =>
          Jvm.runJvmResWithHandlersFast h handlers throwHook f prog t (prog.drop t) ⟨t, s, locs, jh, hp⟩
        | some (false, _, s) =>
          Jvm.runJvmResWithHandlersFast h handlers throwHook f prog (pc + 1) rest ⟨pc + 1, s, locs, jh, hp⟩
        | none => none := by
    rw [← pf_dispatchBranch_eq_evalBranchTarget]
    cases instr <;> simp [Jvm.isBranchInstr] at hBr <;> simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr]
  rw [h1, hEv]

private theorem pf_hstep_branch_fallthrough {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 target : Nat} {instr : JvmInstr} {prog rest : List JvmInstr}
    {stk s' : List DataVal} {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hBr : Jvm.isBranchInstr instr = true)
    (hEv : Jvm.evalBranchTarget h pc instr stk = some (false, target, s')) :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h handlers throwHook f prog (pc + 1) rest ⟨pc + 1, s', locs, jh, hp⟩ := by
  have h1 :
      Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (instr :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
        match Jvm.evalBranchTarget h pc instr stk with
        | some (true, t, s) =>
          Jvm.runJvmResWithHandlersFast h handlers throwHook f prog t (prog.drop t) ⟨t, s, locs, jh, hp⟩
        | some (false, _, s) =>
          Jvm.runJvmResWithHandlersFast h handlers throwHook f prog (pc + 1) rest ⟨pc + 1, s, locs, jh, hp⟩
        | none => none := by
    rw [← pf_dispatchBranch_eq_evalBranchTarget]
    cases instr <;> simp [Jvm.isBranchInstr] at hBr <;> simp [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr]
  rw [h1, hEv]

private theorem pf_hstep_invokestatic_throw {h : Jvm.JvmHooks DataExt DataHeap}
    {handlers : List Jvm.JvmExceptionHandler} {throwHook : Jvm.JvmThrowHook DataExt DataHeap}
    {f pc pc0 : Nat} {cls m d : String} {prog rest : List JvmInstr}
    {stk : List DataVal} {locs : Nat → DataVal} {jh jh' : Jvm.JvmHeap DataExt} {hp hp' : DataHeap}
    {exVal : DataVal} {st1 : DataState}
    (hThrow : throwHook ⟨pc, stk, locs, jh, hp⟩ (.invokestatic cls m d) = some (exVal, jh', hp'))
    (hDisp : Jvm.dispatchException h handlers pc ⟨pc, stk, locs, jh', hp'⟩ exVal = some (.inl st1)) :
    Jvm.runJvmResWithHandlersFast h handlers throwHook (f + 1) prog pc (.invokestatic cls m d :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h handlers throwHook f prog st1.pc (prog.drop st1.pc) st1 := by
  simp only [Jvm.runJvmResWithHandlersFast, Jvm.isBranchInstr, Bool.false_eq_true, ↓reduceIte,
    Jvm.canThrowInstr, hThrow, hDisp]

/-- Symbolic execution of the real lifted `catch (exception: Exception)` block (PC 400..426) in
`CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend`:
logs the caught exception via `Logger.e$default` (`logCount + 1`), checks
`coroutineContext.ensureActive()`, and exits `.all { ... }` returning `BoxedBoolean(false)`. -/
private theorem pf_prune2_withHandlers_catch400 (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {failPath msg : String} {f repoAddr : Nat}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hLoc2 : locs 2 = .ext (.coroutineScope 0))
    (hLoc6 : locs 6 = .heapRef repoAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr) :
    let hpLog := { hp with logCount := hp.logCount + 1 }
    ∃ locsFin,
      Jvm.runJvmResWithHandlersFast h
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        (psDeleteIOExceptionThrowHook failPath msg)
        (f + 24)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 400
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 400)
        ⟨400, [.ext (.exception msg)], locs, jh, hp⟩ =
      some (.returned (.boxedBool false), ⟨426, [.boxedBool false], locsFin, jh, hpLog⟩) := by
  let th := psDeleteIOExceptionThrowHook failPath msg
  let hdls := CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
  let locs1 := setLocal locs 14 (.ext (.exception msg))
  let hpLog := { hp with logCount := hp.logCount + 1 }
  have hGetLog : Jvm.stepInvokeStaticGeneric h ⟨402, [.heapRef repoAddr], locs1, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getLogger$p"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/logging/Logger;" =
      .inl (some ⟨403, [.ext (.logger 0)], locs1, jh, hp⟩) := by
    have hS := hh.stepInvokeStatic_base ⟨402, [.heapRef repoAddr], locs1, jh, hp⟩
      "com/alexvanyo/composelife/data/CellStateRepositoryImpl" "access$getLogger$p"
      "(Lcom/alexvanyo/composelife/data/CellStateRepositoryImpl;)Lcom/alexvanyo/composelife/logging/Logger;"
      (by decide) (by decide) (by decide) (by decide)
    have hRead : jh.readField? (.heapRef repoAddr) "logger" = some (.ext (.logger 0)) := by
      rw [ps_readField?_of_get? hRepo.1]; rfl
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]
    change (match jh.readField? (.heapRef repoAddr) "logger" with
      | some v => Sum.inl (some (Jvm.JvmState.mk 403 [v] locs1 jh hp)) | none => Sum.inr none) = _
    rw [hRead]
  have hCastTh : Jvm.evalCheckCast h jh "java/lang/Throwable" (.ext (.exception msg)) =
      some (.ext (.exception msg)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
  have hIndy : Jvm.stepInstr h
      (.invokedynamic "LambdaMetafactory"
        "REF_invokeStatic com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend$lambda$1$0:()Ljava/lang/String;"
        "()Lkotlin/jvm/functions/Function0;")
      ⟨406, [.null, .ext (.exception msg), .ext (.logger 0)], locs1, jh, hp⟩ =
      .inl (some ⟨407, [.ext (.lambda0 0), .null, .ext (.exception msg), .ext (.logger 0)], locs1, jh, hp⟩) := by
    unfold Jvm.stepInstr; dsimp only; rw [hh.stepInvokeDynamic_eq]; rfl
  have hLogE : Jvm.stepInvokeStaticGeneric h
      ⟨409, [.null, .i32 2, .ext (.lambda0 0), .null, .ext (.exception msg), .ext (.logger 0)], locs1, jh, hp⟩
      "com/alexvanyo/composelife/logging/Logger" "e$default"
      "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V" =
      .inl (some ⟨410, [], locs1, jh, hpLog⟩) := by
    have hS := hh.stepInvokeStatic_base
      ⟨409, [.null, .i32 2, .ext (.lambda0 0), .null, .ext (.exception msg), .ext (.logger 0)], locs1, jh, hp⟩
      "com/alexvanyo/composelife/logging/Logger" "e$default"
      "(Lcom/alexvanyo/composelife/logging/Logger;Ljava/lang/Throwable;Ljava/lang/String;Lkotlin/jvm/functions/Function0;ILjava/lang/Object;)V"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  have hGetCtx : Jvm.stepInvokeInterfaceGeneric h ⟨411, [.ext (.coroutineScope 0)], locs1, jh, hpLog⟩
      "kotlinx/coroutines/CoroutineScope" "getCoroutineContext" "()Lkotlin/coroutines/CoroutineContext;" =
      .inl (some ⟨412, [.ext .coroutineContext], locs1, jh, hpLog⟩) := by
    change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]; rfl
  have hEnsure : Jvm.stepInvokeStaticGeneric h ⟨412, [.ext .coroutineContext], locs1, jh, hpLog⟩
      "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V" =
      .inl (some ⟨413, [], locs1, jh, hpLog⟩) := by
    have hS := hh.stepInvokeStatic_base ⟨412, [.ext .coroutineContext], locs1, jh, hpLog⟩
      "kotlinx/coroutines/JobKt" "ensureActive" "(Lkotlin/coroutines/CoroutineContext;)V"
      (by decide) (by decide) (by decide) (by decide)
    change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
  let locs2 := setLocal locs1 21 (.i32 0)
  have hIfEq416 : Jvm.evalBranchTarget h 416 (.ifeq 419) [.i32 0] = some (true, 419, []) := by
    unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
  have hIfNe421 : Jvm.evalBranchTarget h 421 (.ifne 169) [.i32 0] = some (false, 422, []) := by
    unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
  refine ⟨locs2, ?_⟩
  conv => lhs; rw [pf_prune2_drop400]
  rw [pf_hstep_pure rfl,
    show setLocal locs 14 (.ext (.exception msg)) = locs1 from rfl,
    pf_hstep_pure rfl,
    show locs1 6 = .heapRef repoAddr by simp [locs1, setLocal, hLoc6],
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hGetLog) rfl,
    pf_hstep_pure rfl,
    show locs1 14 = .ext (.exception msg) by simp [locs1, setLocal],
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastTh]) rfl,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl hIndy rfl,
    pf_hstep_pure rfl,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hLogE) rfl,
    pf_hstep_pure rfl,
    show locs1 2 = .ext (.coroutineScope 0) by simp [locs1, setLocal, hLoc2],
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hGetCtx) rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hEnsure) rfl,
    pf_hstep_pure rfl,
    pf_hstep_pure rfl,
    show setLocal locs1 21 (.i32 0) = locs2 from rfl,
    ps_prune2_drop415,
    pf_hstep_pure rfl,
    show locs2 21 = .i32 0 by simp [locs2, setLocal],
    pf_hstep_branch_taken rfl hIfEq416,
    pf_prune2_drop419,
    pf_hstep_pure rfl,
    ps_prune2_drop420,
    pf_hstep_pure rfl,
    pf_hstep_branch_fallthrough rfl hIfNe421,
    pf_hstep_pure rfl,
    pf_hstep_branch_taken rfl rfl,
    ps_prune2_drop425,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_boxBoolean hh) rfl,
    pf_hstep_areturn]
  rfl

/-- Symbolic proof that whenever `psDeleteIOExceptionThrowHook failPath msg` never triggers during a
`runJvmResFast` prefix — specifically on PC 311..348 spill + `delete$default` throw at PC 348 —
`runJvmResWithHandlersFast` dispatches via the real lifted handler `[268, 349) → 400 (java/lang/Exception)`
directly to `pf_prune2_withHandlers_catch400` and returns `some (.returned (.boxedBool false), endSt)`. -/
private theorem pf_prune2_withHandlers_spill311_throws (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    {failPath msg : String} {f repoAddr fnAddr : Nat} {fnFields : List (String × DataVal)}
    {locs : Nat → DataVal} {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeAddr : repoAddr ≠ fnAddr)
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc2 : locs 2 = .ext (.coroutineScope 0))
    (hLoc6 : locs 6 = .heapRef repoAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields)) :
    let hpLog := { hp with logCount := hp.logCount + 1 }
    ∃ endSt,
      Jvm.runJvmResWithHandlersFast h
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        (psDeleteIOExceptionThrowHook failPath msg)
        (f + 62)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 311
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 311)
        ⟨311, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath failPath), .ext (.fileSystem 0)],
          locs, jh, hp⟩ =
      some (.returned (.boxedBool false), endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = hpLog := by
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hPut : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal)
      (fields : List (String × DataVal)),
      Jvm.narrowForFieldDesc desc v = v →
      Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc)
        ⟨pc, v :: .heapRef fnAddr :: stk, locs, jh.set fnAddr (.instance clsPrune2 fields), hp⟩ =
      .inl (some ⟨pc + 1, stk, locs,
        jh.set fnAddr (.instance clsPrune2 ((fname, v) :: fields.filter (fun p => p.1 != fname))), hp⟩) := by
    intro pc fname desc v stk fields hvn
    have hg : (jh.set fnAddr (.instance clsPrune2 fields)).get? fnAddr = some (.instance clsPrune2 fields) :=
      Jvm.jvmHeap_get?_set_self hFn
    rw [Jvm.stepInstr_putfield_instance h hg hSub hvn, ps_jvmHeap_set_set]
  have hPutInit : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal),
      Jvm.narrowForFieldDesc desc v = v →
      Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc)
        ⟨pc, v :: .heapRef fnAddr :: stk, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, stk, locs,
        jh.set fnAddr (.instance clsPrune2 ((fname, v) :: fnFields.filter (fun p => p.1 != fname))), hp⟩) := by
    intro pc fname desc v stk hvn
    exact Jvm.stepInstr_putfield_instance h hFn hSub hvn
  have hNarrowObj : ∀ (v : DataVal), Jvm.narrowForFieldDesc "Ljava/lang/Object;" v = v := fun _ => rfl
  have hNarrowJ : ∀ (v : DataVal), Jvm.narrowForFieldDesc "J" v = v := fun _ => rfl
  have hNarrowI : ∀ (v : DataVal), Jvm.narrowForFieldDesc "I" v = v := fun _ => rfl
  have hDisp348 : ∀ (jhX : Jvm.JvmHeap DataExt) stkX,
      Jvm.dispatchException h
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        348 ⟨348, stkX, locs, jhX, hp⟩ (.ext (.exception msg)) =
      some (.inl ⟨400, [.ext (.exception msg)], locs, jhX, hp⟩) := by
    intro jhX stkX
    rw [pf_prune2_handlers_def]
    have h1 : Jvm.dispatchException h
        [Jvm.JvmExceptionHandler.mk 180 229 400 (some "java/lang/Exception"),
         Jvm.JvmExceptionHandler.mk 268 349 400 (some "java/lang/Exception"),
         Jvm.JvmExceptionHandler.mk 392 399 400 (some "java/lang/Exception")]
        348 ⟨348, stkX, locs, jhX, hp⟩ (.ext (.exception msg)) =
      match Jvm.evalInstanceOf? h jhX "java/lang/Exception" (.ext (.exception msg)) with
      | some true => some (.inl ⟨400, [.ext (.exception msg)], locs, jhX, hp⟩)
      | some false => Jvm.dispatchException.go h 348 ⟨348, stkX, locs, jhX, hp⟩ (.ext (.exception msg))
          [Jvm.JvmExceptionHandler.mk 392 399 400 (some "java/lang/Exception")]
      | none => none := rfl
    rw [h1]
    have hInst : Jvm.evalInstanceOf? h jhX "java/lang/Exception" (.ext (.exception msg)) = some true := by
      unfold Jvm.evalInstanceOf? Jvm.evalInstanceOf; rw [hh.checkInstanceOf_eq]; rfl
    rw [hInst]
  have hThrow348 : ∀ jhX,
      psDeleteIOExceptionThrowHook failPath msg
        ⟨348, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath failPath), .ext (.fileSystem 0)],
          locs, jhX, hp⟩
        (.invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
          "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;") =
      some (.ext (.exception msg), jhX, hp) := by
    intro jhX; simp [psDeleteIOExceptionThrowHook]
  -- Build the final `jhEnd` after PC 311..347 spills
  let jhEnd := jh.set fnAddr (.instance clsPrune2
    (("label", .i32 4) ::
      (("J$0", locs 7) ::
        (("L$8", .null) ::
          (("L$7", .null) ::
            (("L$6", .null) ::
              (("L$5", locs 10) ::
                (("L$4", locs 6) ::
                  (("L$3", .null) ::
                    (("L$2", locs 4) ::
                      (("L$1", locs 3) ::
                        (("L$0", locs 2) :: fnFields.filter (fun p => p.1 != "L$0")).filter
                        (fun p => p.1 != "L$1")).filter (fun p => p.1 != "L$2")).filter
                      (fun p => p.1 != "L$3")).filter (fun p => p.1 != "L$4")).filter
                    (fun p => p.1 != "L$5")).filter (fun p => p.1 != "L$6")).filter
                  (fun p => p.1 != "L$7")).filter (fun p => p.1 != "L$8")).filter
                (fun p => p.1 != "J$0")).filter (fun p => p.1 != "label")))
  have hRepoEnd : PsRepoOnJvmHeap jhEnd repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
  rcases pf_prune2_withHandlers_catch400 h hh (failPath := failPath) (msg := msg) (f := f)
      hLoc2 hLoc6 hRepoEnd with ⟨locsFin, hCatch⟩
  refine ⟨⟨426, [.boxedBool false], locsFin, jhEnd, { hp with logCount := hp.logCount + 1 }⟩, ?_, hRepoEnd, rfl⟩
  have hFuelSplit : f + 62 = (f + 24) + 38 := by omega
  rw [hFuelSplit]
  conv => lhs; rw [ps_prune2_drop311]
  rw [pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPutInit _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowJ _)) rfl,
    pf_hstep_pure rfl, hLoc0,
    pf_hstep_pure rfl,
    pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowI _)) rfl,
    pf_hstep_invokestatic_throw (hThrow348 _) (hDisp348 _ _)]
  exact hCatch

/-- Generic transfer lemma: if `Jvm.runJvmResWithHandlersFast` executes a program segment in
`n` steps without hitting `.athrow` or triggering `throwHook`, it matches `Jvm.runJvmResFast`.
Used here to transfer the non-throwing prefix of `pruneUnusedAutosavedCellStates$2.invokeSuspend`
(PC 0..169 and any non-failing files in Loop 2 before `failFile`) directly into `runJvmResWithHandlers`. -/
private theorem pf_prune2_withHandlers_loop2_ioException
    (h : Jvm.JvmHooks DataExt DataHeap) (hh : PsPrune2HookCompat h)
    (refPaths : List String) (clockNowMs maxAge : UInt64)
    (failPath msg : String) (sid iid1 repoAddr fnAddr : Nat) (hNeAddr : repoAddr ≠ fnAddr)
    (pfx : List HeapFileRec) (failFile : HeapFileRec) (sfx : List HeapFileRec)
    (fuel : Nat) (hFuel : 165 * (pfx.length + 1) + 62 ≤ fuel)
    (locs : Nat → DataVal) (jh : Jvm.JvmHeap DataExt) (hp : DataHeap)
    (fnFields : List (String × DataVal))
    (hLoc0 : locs 0 = .heapRef fnAddr)
    (hLoc2 : locs 2 = .ext (.coroutineScope 0))
    (hLoc3 : locs 3 = .ext (.instant clockNowMs))
    (hLoc4 : locs 4 = .ext (.setRef sid))
    (hLoc6 : locs 6 = .heapRef repoAddr)
    (hLoc7 : locs 7 = .i64 maxAge)
    (hLoc10 : locs 10 = .ext (.iterRef iid1))
    (hLoc22 : locs 22 = .ext .coroutineSuspended)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2 fnFields))
    (hLazy : hp.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)))
    (hSet : hp.getSet sid = refPaths.map Jvm.JvmVal.str)
    (hIter : hp.getIter iid1 = (pfx ++ failFile :: sfx).map (fun f => .ext (.okioPath f.path)))
    (hFailPath : failFile.path = failPath)
    (hFailDelete : psMatchDeletePred refPaths clockNowMs maxAge hp.pathLinks failFile = true)
    (hNodup : ((pfx ++ failFile :: sfx).map (·.path)).Nodup)
    (hIn : ∀ f ∈ pfx ++ failFile :: sfx, hp.findFile? f.path = some f) :
    ∃ endSt iters',
      Jvm.runJvmResWithHandlersFast h
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        (psDeleteIOExceptionThrowHook failPath msg)
        fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
        ⟨169, [], locs, jh, hp⟩ =
        some (.returned (.boxedBool false), endSt) ∧
      PsRepoOnJvmHeap endSt.jvmHeap repoAddr ∧
      endSt.heap = { hp with
        iters := iters'
        logCount := hp.logCount + 1
        files := (psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks pfx hp.files hp.deletedPaths).1
        deletedPaths := (psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks pfx hp.files hp.deletedPaths).2 } := by
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  let hdls := CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
  let th := psDeleteIOExceptionThrowHook failPath msg
  have hNarrowObj : ∀ (v : DataVal), Jvm.narrowForFieldDesc "Ljava/lang/Object;" v = v := fun _ => rfl
  have hNarrowJ : ∀ (v : DataVal), Jvm.narrowForFieldDesc "J" v = v := fun _ => rfl
  have hNarrowI : ∀ (v : DataVal), Jvm.narrowForFieldDesc "I" v = v := fun _ => rfl
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  -- Helper: PC 397 -> 169 loop-back under `runJvmResWithHandlersFast`
  have hTail397 : ∀ (f0 : Nat) (locsA : Nat → DataVal) (jhA : Jvm.JvmHeap DataExt) (hpA : DataHeap),
      Jvm.runJvmResWithHandlersFast h hdls th (f0 + 9)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 397
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 397)
        ⟨397, [], locsA, jhA, hpA⟩ =
      Jvm.runJvmResWithHandlersFast h hdls th f0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
        ⟨169, [], setLocal locsA 21 (.i32 1), jhA, hpA⟩ := by
    intro f0 locsA jhA hpA
    have hIfEqF : Jvm.evalBranchTarget h 416 (.ifeq 419) [.i32 1] = some (false, 417, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    have hIfNeT : Jvm.evalBranchTarget h 421 (.ifne 169) [.i32 1] = some (true, 169, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    conv => lhs; rw [ps_prune2_drop397]
    rw [pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_branch_taken rfl rfl,
      ps_prune2_drop415,
      pf_hstep_pure rfl, ps_setLocal_self,
      pf_hstep_branch_fallthrough rfl hIfEqF,
      pf_hstep_pure rfl,
      pf_hstep_branch_taken rfl rfl,
      ps_prune2_drop420,
      pf_hstep_pure rfl,
      pf_hstep_branch_taken rfl hIfNeT]
  -- Helper: PC 193 -> 272 (calls `metadata`, never throws)
  have hSpill193 : ∀ (f0 : Nat) (fnF : List (String × DataVal)) (p : String) (fRec : HeapFileRec)
      (locsA : Nat → DataVal) (jhA : Jvm.JvmHeap DataExt) (hpA : DataHeap),
      locsA 0 = .heapRef fnAddr → locsA 22 = .ext .coroutineSuspended →
      jhA.get? fnAddr = some (.instance clsPrune2 fnF) → hpA.findFile? p = some fRec →
      ∃ fnF',
        Jvm.runJvmResWithHandlersFast h hdls th (f0 + 39)
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 193
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 193)
          ⟨193, [.heapRef fnAddr, .ext (.okioPath p), .ext (.fileSystem 0)], locsA, jhA, hpA⟩ =
        Jvm.runJvmResWithHandlersFast h hdls th f0
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 272
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272)
          ⟨272, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)], locsA,
            jhA.set fnAddr (.instance clsPrune2 fnF'), hpA⟩ := by
    intro f0 fnF p fRec locsA jhA hpA hL0 hL22 hF hFile
    have hPutInit : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal),
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, v :: .heapRef fnAddr :: stk, locsA, jhA, hpA⟩ =
        .inl (some ⟨pc + 1, stk, locsA, jhA.set fnAddr (.instance clsPrune2 ((fname, v) :: fnF.filter (fun x => x.1 != fname))), hpA⟩) := by
      intro pc fname desc v stk hvn; exact Jvm.stepInstr_putfield_instance h hF hSub hvn
    have hPut : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal) (fields : List (String × DataVal)),
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc)
          ⟨pc, v :: .heapRef fnAddr :: stk, locsA, jhA.set fnAddr (.instance clsPrune2 fields), hpA⟩ =
        .inl (some ⟨pc + 1, stk, locsA, jhA.set fnAddr (.instance clsPrune2 ((fname, v) :: fields.filter (fun x => x.1 != fname))), hpA⟩) := by
      intro pc fname desc v stk fields hvn
      have hg : (jhA.set fnAddr (.instance clsPrune2 fields)).get? fnAddr = some (.instance clsPrune2 fields) :=
        Jvm.jvmHeap_get?_set_self hF
      rw [Jvm.stepInstr_putfield_instance h hg hSub hvn, ps_jvmHeap_set_set]
    have hMeta : ∀ jhX, Jvm.stepInvokeInterfaceGeneric h
        ⟨228, [.heapRef fnAddr, .ext (.okioPath p), .ext (.fileSystem 0)], locsA, jhX, hpA⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "metadata"
        "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨229, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)], locsA, jhX, hpA⟩) := by
      intro jhX; change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
      change Sum.inl (some (Jvm.JvmState.mk 229
        [.ext (match hpA.findFile? p with | some x => .fileMetadata x.lastModMs? x.isDir | none => .fileMetadata none false)]
        locsA jhX hpA)) = _
      rw [hFile]
    have hAcmp : Jvm.evalBranchTarget h 231 (.if_acmpne 272)
        [.ext .coroutineSuspended, .ext (.fileMetadata fRec.lastModMs? fRec.isDir), .ext (.fileMetadata fRec.lastModMs? fRec.isDir)] =
        some (true, 272, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)]) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [Jvm.JvmVal.refEq?, hh.beqRefExt_eq, beqRefDataExt]
    apply Exists.intro
    conv => lhs; rw [ps_prune2_drop193]
    rw [pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPutInit _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowJ _)) rfl,
      pf_hstep_pure rfl, hL0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowI _)) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hMeta _) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, hL22,
      pf_hstep_branch_taken rfl hAcmp]
  -- Helper: PC 272 -> 297 (reads `lastModifiedAtMillis`, never throws)
  have hMetaTo297 : ∀ (f0 : Nat) (fRec : HeapFileRec) (locs1 : Nat → DataVal)
      (jhA : Jvm.JvmHeap DataExt) (hpA : DataHeap),
      jhA.statics = [] → locs1 3 = .ext (.instant clockNowMs) →
      ∃ f2 locs2,
        f0 ≤ f2 ∧ (∀ k ≤ 12, locs2 k = locs1 k) ∧ locs2 22 = locs1 22 ∧
        Jvm.runJvmResWithHandlersFast h hdls th (f0 + 24)
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 272
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 272)
          ⟨272, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)], locs1, jhA, hpA⟩ =
        Jvm.runJvmResWithHandlersFast h hdls th f2
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 297
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297)
          ⟨297, [.ext (.instant (fRec.lastModMs?.getD clockNowMs))], locs2, jhA, hpA⟩ := by
    intro f0 fRec locs1 jhA hpA hStA hL1_3
    have hCastMeta : Jvm.evalCheckCast h jhA "okio/FileMetadata"
        (.ext (.fileMetadata fRec.lastModMs? fRec.isDir)) = some (.ext (.fileMetadata fRec.lastModMs? fRec.isDir)) :=
      ps_evalCheckCast_ext hh.toPsBaseHookCompat jhA _ _ _ rfl
    have hGetMod : Jvm.stepInvokeVirtualGeneric h
        ⟨273, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)], locs1, jhA, hpA⟩
        "okio/FileMetadata" "getLastModifiedAtMillis" "()Ljava/lang/Long;" =
        .inl (some ⟨274, [match fRec.lastModMs? with | some ms => .boxedLong ms | none => .null], locs1, jhA, hpA⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨273, [.ext (.fileMetadata fRec.lastModMs? fRec.isDir)], locs1, jhA, hpA⟩
        "okio/FileMetadata" "getLastModifiedAtMillis" "()Ljava/lang/Long;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
    cases hMod : fRec.lastModMs? with
    | none =>
      refine ⟨f0 + 18, setLocal locs1 14 .null, by omega,
        fun k hk => by simp [setLocal, show k ≠ 14 by omega], by simp [setLocal], ?_⟩
      conv => lhs; rw [ps_prune2_drop272]
      rw [pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hMod] at hCastMeta; rw [hCastMeta]) rfl,
        pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; rw [hMod] at hGetMod; exact hGetMod) rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl, ps_setLocal_self,
        pf_hstep_branch_taken rfl rfl,
        ps_prune2_drop296,
        pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), hL1_3]
      rfl
    | some ms =>
      let locs2 : Nat → DataVal :=
        setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locs1
          14 (.boxedLong ms)) 15 (.boxedLong ms)) 16 (.ext .instantCompanion))
          17 (.i64 ms)) 19 (.i32 0)) 20 (.ext (.instant ms))
      have hCastNum : Jvm.evalCheckCast h jhA "java/lang/Number" (.boxedLong ms) = some (.boxedLong ms) := by
        unfold Jvm.evalCheckCast; rw [hh.checkCast_eq]; rfl
      have hFromEpoch : ∀ locsX, Jvm.stepInvokeVirtualGeneric h
          ⟨289, [.i64 ms, .ext .instantCompanion], locsX, jhA, hpA⟩
          "kotlin/time/Instant$Companion" "fromEpochMilliseconds" "(J)Lkotlin/time/Instant;" =
          .inl (some ⟨290, [.ext (.instant ms)], locsX, jhA, hpA⟩) := by
        intro locsX
        have hVir := hh.stepInvokeVirtual_base ⟨289, [.i64 ms, .ext .instantCompanion], locsX, jhA, hpA⟩
          "kotlin/time/Instant$Companion" "fromEpochMilliseconds" "(J)Lkotlin/time/Instant;"
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
      have hResInst : ∀ locsX, h.resolveStatic ⟨279, [], locsX, jhA, hpA⟩
          "kotlin/time/Instant" "Companion" "Lkotlin/time/Instant$Companion;" = some (.ext .instantCompanion) :=
        fun _ => by rw [hh.resolveStatic_eq]; rfl
      have hLongVal : ∀ locsX,
          Jvm.stepInstr h (.invokevirtual "java/lang/Number" "longValue" "()J")
            ⟨283, [.boxedLong ms], locsX, jhA, hpA⟩ =
          .inl (some ⟨284, [.i64 ms], locsX, jhA, hpA⟩) := fun _ => rfl
      refine ⟨f0, locs2, by omega,
        fun k hk => by simp [locs2, setLocal, show k ≠ 20 by omega, show k ≠ 19 by omega,
          show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega, show k ≠ 14 by omega],
        by simp [locs2, setLocal], ?_⟩
      conv => lhs; rw [ps_prune2_drop272]
      rw [pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hMod] at hCastMeta; rw [hCastMeta]) rfl,
        pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; rw [hMod] at hGetMod; exact hGetMod) rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl, ps_setLocal_self,
        pf_hstep_branch_fallthrough rfl rfl,
        pf_hstep_pure rfl, ps_setLocal_self,
        pf_hstep_pure rfl,
        pf_hstep_normal trivial rfl rfl (by
          unfold Jvm.stepInstr; dsimp only
          rw [ps_getStatic?_eq_none_of_statics_nil hStA, hResInst]) rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
        pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastNum]) rfl,
        pf_hstep_normal trivial rfl rfl (hLongVal _) rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
        pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
        pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hFromEpoch _) rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl,
        pf_hstep_pure rfl, ps_setLocal_self,
        pf_hstep_branch_fallthrough rfl rfl,
        pf_hstep_pure rfl, ps_setLocal_self,
        pf_hstep_branch_taken rfl rfl]
      rfl
  induction pfx generalizing fuel locs jh hp fnFields with
  | nil =>
    -- Now at `failFile`: `psMatchDeletePred ... failFile = true`, so it reaches PC 348 and throws!
    simp only [List.nil_append, List.map_cons, List.nodup_cons] at hIter hNodup
    have hF : hp.findFile? failFile.path = some failFile := hIn failFile (List.mem_cons_self ..)
    let rel : String :=
      match hp.pathLinks.find? (fun t => t.1 == failFile.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if failFile.relPath == "" then failFile.path else failFile.relPath
    have hPredParts : refPaths.contains rel = false ∧
        i64Slt maxAge (clockNowMs - failFile.lastModMs?.getD clockNowMs) = true := by
      unfold psMatchDeletePred at hFailDelete
      rcases Bool.and_eq_true _ _ |>.mp hFailDelete with ⟨hNotC, hOld⟩
      exact ⟨by rw [Bool.not_eq_true'] at hNotC; exact hNotC, hOld⟩
    let hp1 : DataHeap := hp.setIter iid1 (sfx.map (fun g => .ext (.okioPath g.path)))
    have hF1 : hp1.findFile? failFile.path = some failFile := by
      simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hF
    have hRelEq : hp1.relativeOf failFile.path psBasePath = rel := by
      unfold DataHeap.relativeOf; rw [hF1]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal locs 11 (.ext (.okioPath failFile.path))) 12 (.ext (.okioPath failFile.path))) 13 (.i32 0)
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨170, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨171, [.i32 1], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
    have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨173, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "next" "()Ljava/lang/Object;" =
        .inl (some ⟨174, [.ext (.okioPath failFile.path)], locs, jh, hp1⟩) :=
      ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
    have hCastPath : Jvm.evalCheckCast h jh "okio/Path" (.ext (.okioPath failFile.path)) =
        some (.ext (.okioPath failFile.path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
    have hLazy1 : hp1.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
      simpa [hp1, DataHeap.setIter] using hLazy
    have hRelTo : Jvm.stepInvokeVirtualGeneric h
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath failFile.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;" =
        .inl (some ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath failFile.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]
      change Sum.inl (some (Jvm.JvmState.mk 186 [.ext (.okioPath (hp1.relativeOf failFile.path psBasePath)), .ext (.setRef sid)] locs1 jh hp1)) = _
      rw [hRelEq]
    have hToStr : Jvm.stepInvokeVirtualGeneric h
        ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;" =
        .inl (some ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
    have hContains : Jvm.stepInvokeInterfaceGeneric h
        ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩
        "java/util/Set" "contains" "(Ljava/lang/Object;)Z" =
        .inl (some ⟨188, [.i32 0], locs1, jh, hp1⟩) := by
      have hSet1 : hp1.getSet sid = refPaths.map Jvm.JvmVal.str := by
        simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet
      change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
      change Sum.inl (some (Jvm.JvmState.mk 188
        [.i32 (if (hp1.getSet sid).any (dataValEq jh (.str rel)) then 1 else 0)] locs1 jh hp1)) = _
      rw [hSet1, ps_str_any_dataValEq, hPredParts.1]; rfl
    have hL1_0 : locs1 0 = .heapRef fnAddr := by simp [locs1, setLocal, hLoc0]
    have hL1_2 : locs1 2 = .ext (.coroutineScope 0) := by simp [locs1, setLocal, hLoc2]
    have hL1_3 : locs1 3 = .ext (.instant clockNowMs) := by simp [locs1, setLocal, hLoc3]
    have hL1_4 : locs1 4 = .ext (.setRef sid) := by simp [locs1, setLocal, hLoc4]
    have hL1_6 : locs1 6 = .heapRef repoAddr := by simp [locs1, setLocal, hLoc6]
    have hL1_7 : locs1 7 = .i64 maxAge := by simp [locs1, setLocal, hLoc7]
    have hL1_12 : locs1 12 = .ext (.okioPath failFile.path) := by simp [locs1, setLocal]
    have hL1_22 : locs1 22 = .ext .coroutineSuspended := by simp [locs1, setLocal, hLoc22]
    obtain ⟨fA, rfl⟩ : ∃ fA, fuel = fA + 63 := ⟨fuel - 63, by simp at hFuel; omega⟩
    obtain ⟨fnF1, hSp1⟩ := hSpill193 fA fnFields failFile.path failFile locs1 jh hp1 hL1_0 hL1_22 hFn hF1
    let jh1 := jh.set fnAddr (.instance clsPrune2 fnF1)
    have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
    have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 fnF1) := Jvm.jvmHeap_get?_set_self hFn
    obtain ⟨fB, rfl⟩ : ∃ fB, fA = fB + 24 := ⟨fA - 24, by simp at hFuel; omega⟩
    obtain ⟨f2, locs2, hF2, hL2Le, _, hTo297⟩ := hMetaTo297 fB failFile locs1 jh1 hp1 hRepo1.2 hL1_3
    let lastModMs := failFile.lastModMs?.getD clockNowMs
    let age := clockNowMs - lastModMs
    let locs3 := setLocal locs2 21 (.ext (.instant lastModMs))
    have hMinus : Jvm.stepInvokeVirtualGeneric h
        ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
        "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J" =
        .inl (some ⟨301, [.i64 age], locs3, jh1, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
        "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
    let cmpVal : UInt32 := if i64Slt age maxAge then 4294967295 else if age == maxAge then 0 else 1
    have hCmp : Jvm.stepInvokeStaticGeneric h
        ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
        "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I" =
        .inl (some ⟨303, [.i32 cmpVal], locs3, jh1, hp1⟩) := by
      have hS := hh.stepInvokeStatic_base ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
        "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I"
        (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
    have hIfLeF : Jvm.evalBranchTarget h 303 (.ifle 397) [.i32 cmpVal] = some (false, 304, []) := by
      have hSleF : cmpVal.toBitVec.sle 0#32 = false := by
        dsimp only [cmpVal]; rw [ps_durationCompare_sle, hPredParts.2]; rfl
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [hSleF]
    obtain ⟨fC, rfl⟩ : ∃ fC, f2 = fC + 76 := ⟨f2 - 76, by simp at hFuel; omega⟩
    have hL3_0 : locs3 0 = .heapRef fnAddr := by simp [locs3, setLocal, hL2Le 0 (by omega), hL1_0]
    have hL3_2 : locs3 2 = .ext (.coroutineScope 0) := by simp [locs3, setLocal, hL2Le 2 (by omega), hL1_2]
    have hL3_6 : locs3 6 = .heapRef repoAddr := by simp [locs3, setLocal, hL2Le 6 (by omega), hL1_6]
    have hL3_7 : locs3 7 = .i64 maxAge := by simp [locs3, setLocal, hL2Le 7 (by omega), hL1_7]
    have hL3_12 : locs3 12 = .ext (.okioPath failPath) := by
      simp [locs3, setLocal, hL2Le 12 (by omega), hL1_12, hFailPath]
    rcases pf_prune2_withHandlers_spill311_throws h hh (failPath := failPath) (msg := msg)
        (f := fC) (hp := hp1) hNeAddr hL3_0 hL3_2 hL3_6 hRepo1 hFn1 with ⟨endSt, hThrowRun, hRepoEnd, hHpEnd⟩
    have hIfEqF : Jvm.evalBranchTarget h 171 (.ifeq 424) [.i32 1] = some (false, 172, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    have hIfNeF : Jvm.evalBranchTarget h 188 (.ifne 397) [.i32 0] = some (false, 189, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    refine ⟨endSt, hp1.iters, ?_, hRepoEnd, by rw [hHpEnd]; rfl⟩
    conv => lhs; rw [ps_prune2_drop169]
    rw [pf_hstep_pure rfl, hLoc10,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHasNext) rfl,
      pf_hstep_branch_fallthrough rfl hIfEqF,
      pf_hstep_pure rfl, hLoc10,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hNext) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_self,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastPath]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      show setLocal (setLocal (setLocal locs 11 (.ext (.okioPath failFile.path))) 12 (.ext (.okioPath failFile.path))) 13 (.i32 0) = locs1 from rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, hL1_4,
      pf_hstep_pure rfl, hL1_12,
      pf_hstep_pure rfl, hL1_6,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hRelTo) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hToStr) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hContains) rfl,
      pf_hstep_branch_fallthrough rfl hIfNeF,
      pf_hstep_pure rfl, hL1_6,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetFileSystem hh hRepo) rfl,
      pf_hstep_pure rfl, hL1_12,
      pf_hstep_pure rfl, hL1_0,
      hSp1, hTo297]
    conv => lhs; rw [ps_prune2_drop297]
    rw [pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide),
      hL2Le 3 (by omega), hL1_3,
      pf_hstep_pure rfl, ps_setLocal_self,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hMinus) rfl,
      pf_hstep_pure rfl, hL3_7,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hCmp) rfl,
      pf_hstep_branch_fallthrough rfl hIfLeF,
      pf_hstep_pure rfl, hL3_6,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetFileSystem hh hRepo1) rfl,
      pf_hstep_pure rfl, hL3_12,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, hL3_0,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl]
    exact hThrowRun
  | cons f rest ih =>
    -- Prefix file `f` has `f.path ≠ failPath` (by `hNodup`), so it runs normally without throwing!
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hIter hNodup
    have hNeFail : f.path ≠ failPath := by
      intro hEq
      apply hNodup.1
      rw [hEq, ← hFailPath]
      exact List.mem_map.mpr ⟨failFile, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    have hF : hp.findFile? f.path = some f := hIn f (List.mem_cons_self ..)
    have hRestIn : ∀ g ∈ rest ++ failFile :: sfx, hp.findFile? g.path = some g :=
      fun g hg => hIn g (List.mem_cons_of_mem _ hg)
    let rel : String :=
      match hp.pathLinks.find? (fun t => t.1 == f.path && t.2.1 == psBasePath) with
      | some (_, _, child) => child
      | none => if f.relPath == "" then f.path else f.relPath
    let hp1 : DataHeap := hp.setIter iid1 ((rest ++ failFile :: sfx).map (fun g => .ext (.okioPath g.path)))
    have hF1 : hp1.findFile? f.path = some f := by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hF
    have hRelEq : hp1.relativeOf f.path psBasePath = rel := by unfold DataHeap.relativeOf; rw [hF1]; rfl
    let locs1 : Nat → DataVal :=
      setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0)
    have hHasNext : Jvm.stepInvokeInterfaceGeneric h ⟨170, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨171, [.i32 1], locs, jh, hp⟩) :=
      ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIter
    have hNext : Jvm.stepInvokeInterfaceGeneric h ⟨173, [.ext (.iterRef iid1)], locs, jh, hp⟩
        "java/util/Iterator" "next" "()Ljava/lang/Object;" =
        .inl (some ⟨174, [.ext (.okioPath f.path)], locs, jh, hp1⟩) :=
      ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIter
    have hCastPath : Jvm.evalCheckCast h jh "okio/Path" (.ext (.okioPath f.path)) =
        some (.ext (.okioPath f.path)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
    have hLazy1 : hp1.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
      simpa [hp1, DataHeap.setIter] using hLazy
    have hRelTo : Jvm.stepInvokeVirtualGeneric h
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath f.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;" =
        .inl (some ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base
        ⟨185, [.ext (.okioPath psBasePath), .ext (.okioPath f.path), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "relativeTo" "(Lokio/Path;)Lokio/Path;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]
      change Sum.inl (some (Jvm.JvmState.mk 186 [.ext (.okioPath (hp1.relativeOf f.path psBasePath)), .ext (.setRef sid)] locs1 jh hp1)) = _
      rw [hRelEq]
    have hToStr : Jvm.stepInvokeVirtualGeneric h
        ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;" =
        .inl (some ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩) := by
      have hVir := hh.stepInvokeVirtual_base ⟨186, [.ext (.okioPath rel), .ext (.setRef sid)], locs1, jh, hp1⟩
        "okio/Path" "toString" "()Ljava/lang/String;"
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
    have hContains : Jvm.stepInvokeInterfaceGeneric h
        ⟨187, [.str rel, .ext (.setRef sid)], locs1, jh, hp1⟩
        "java/util/Set" "contains" "(Ljava/lang/Object;)Z" =
        .inl (some ⟨188, [.i32 (if refPaths.contains rel then 1 else 0)], locs1, jh, hp1⟩) := by
      have hSet1 : hp1.getSet sid = refPaths.map Jvm.JvmVal.str := by
        simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet
      change h.stepInvokeInterface _ _ _ _ = _; rw [hh.stepInvokeInterface_eq]
      change Sum.inl (some (Jvm.JvmState.mk 188
        [.i32 (if (hp1.getSet sid).any (dataValEq jh (.str rel)) then 1 else 0)] locs1 jh hp1)) = _
      rw [hSet1, ps_str_any_dataValEq]
    have hL1_0 : locs1 0 = .heapRef fnAddr := by simp [locs1, setLocal, hLoc0]
    have hL1_2 : locs1 2 = .ext (.coroutineScope 0) := by simp [locs1, setLocal, hLoc2]
    have hL1_3 : locs1 3 = .ext (.instant clockNowMs) := by simp [locs1, setLocal, hLoc3]
    have hL1_4 : locs1 4 = .ext (.setRef sid) := by simp [locs1, setLocal, hLoc4]
    have hL1_6 : locs1 6 = .heapRef repoAddr := by simp [locs1, setLocal, hLoc6]
    have hL1_7 : locs1 7 = .i64 maxAge := by simp [locs1, setLocal, hLoc7]
    have hL1_10 : locs1 10 = .ext (.iterRef iid1) := by simp [locs1, setLocal, hLoc10]
    have hL1_12 : locs1 12 = .ext (.okioPath f.path) := by simp [locs1, setLocal]
    have hL1_22 : locs1 22 = .ext .coroutineSuspended := by simp [locs1, setLocal, hLoc22]
    have hIfEqF : Jvm.evalBranchTarget h 171 (.ifeq 424) [.i32 1] = some (false, 172, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    cases hMem : refPaths.contains rel with
    | true =>
      obtain ⟨f1, rfl⟩ : ∃ f1, fuel = f1 + 29 := ⟨fuel - 29, by simp at hFuel; omega⟩
      have hIfNeT : Jvm.evalBranchTarget h 188 (.ifne 397) [.i32 1] = some (true, 397, []) := by
        unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
      have hIH := ih f1 (by simp at hFuel; omega) (setLocal locs1 21 (.i32 1)) jh hp1 fnFields
        (by simp [setLocal, hL1_0]) (by simp [setLocal, hL1_2]) (by simp [setLocal, hL1_3])
        (by simp [setLocal, hL1_4]) (by simp [setLocal, hL1_6]) (by simp [setLocal, hL1_7])
        (by simp [setLocal, hL1_10]) (by simp [setLocal, hL1_22]) hRepo hFn hLazy1
        (by simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
        (ps_getIter_setIter_self hp iid1 _) hFailDelete hNodup.2
        (fun g hg => by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hRestIn g hg)
      rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
      refine ⟨endSt, iters', ?_, hRepo', ?_⟩
      · conv => lhs; rw [ps_prune2_drop169]
        rw [pf_hstep_pure rfl, hLoc10,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHasNext) rfl,
          pf_hstep_branch_fallthrough rfl hIfEqF,
          pf_hstep_pure rfl, hLoc10,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hNext) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastPath]) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          show setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0) = locs1 from rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, hL1_4,
          pf_hstep_pure rfl, hL1_12,
          pf_hstep_pure rfl, hL1_6,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hRelTo) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hToStr) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; rw [hMem] at hContains; simpa using hContains) rfl,
          pf_hstep_branch_taken rfl hIfNeT,
          hTail397]
        exact hRun'
      · have hStep : psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks (f :: rest) hp.files hp.deletedPaths =
            psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths := by
          change (if refPaths.contains rel = true then
            psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths
          else
            if i64Slt maxAge (clockNowMs - f.lastModMs?.getD clockNowMs) = true then
              psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest
                (hp.files.filter (fun x => x.path != f.path)) (f.path :: hp.deletedPaths)
            else psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths) = _
          rw [hMem]; rfl
        rw [hHp', hStep]; rfl
    | false =>
      have hIfNeF : Jvm.evalBranchTarget h 188 (.ifne 397) [.i32 0] = some (false, 189, []) := by
        unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
      obtain ⟨fA, rfl⟩ : ∃ fA, fuel = fA + 63 := ⟨fuel - 63, by simp at hFuel; omega⟩
      obtain ⟨fnF1, hSp1⟩ := hSpill193 fA fnFields f.path f locs1 jh hp1 hL1_0 hL1_22 hFn hF1
      let jh1 := jh.set fnAddr (.instance clsPrune2 fnF1)
      have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
      have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 fnF1) := Jvm.jvmHeap_get?_set_self hFn
      obtain ⟨fB, rfl⟩ : ∃ fB, fA = fB + 24 := ⟨fA - 24, by simp at hFuel; omega⟩
      obtain ⟨f2, locs2, hF2, hL2Le, hL2_22, hTo297⟩ := hMetaTo297 fB f locs1 jh1 hp1 hRepo1.2 hL1_3
      let lastModMs := f.lastModMs?.getD clockNowMs
      let age := clockNowMs - lastModMs
      let locs3 := setLocal locs2 21 (.ext (.instant lastModMs))
      have hMinus : Jvm.stepInvokeVirtualGeneric h
          ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
          "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J" =
          .inl (some ⟨301, [.i64 age], locs3, jh1, hp1⟩) := by
        have hVir := hh.stepInvokeVirtual_base
          ⟨300, [.ext (.instant lastModMs), .ext (.instant clockNowMs)], locs3, jh1, hp1⟩
          "kotlin/time/Instant" "minus-UwyO8pc" "(Lkotlin/time/Instant;)J"
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeVirtual _ _ _ _ = _; rw [hVir]; rfl
      let cmpVal : UInt32 := if i64Slt age maxAge then 4294967295 else if age == maxAge then 0 else 1
      have hCmp : Jvm.stepInvokeStaticGeneric h
          ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
          "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I" =
          .inl (some ⟨303, [.i32 cmpVal], locs3, jh1, hp1⟩) := by
        have hS := hh.stepInvokeStatic_base ⟨302, [.i64 maxAge, .i64 age], locs3, jh1, hp1⟩
          "kotlin/time/Duration" "compareTo-LRDsOJo" "(JJ)I"
          (by decide) (by decide) (by decide) (by decide)
        change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
      have hPre297 :
          Jvm.runJvmResWithHandlersFast h hdls th (fB + 24 + 63)
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
            ⟨169, [], locs, jh, hp⟩ =
          Jvm.runJvmResWithHandlersFast h hdls th f2
            CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 297
            (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 297)
            ⟨297, [.ext (.instant lastModMs)], locs2, jh1, hp1⟩ := by
        conv => lhs; rw [ps_prune2_drop169]
        rw [pf_hstep_pure rfl, hLoc10,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHasNext) rfl,
          pf_hstep_branch_fallthrough rfl hIfEqF,
          pf_hstep_pure rfl, hLoc10,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hNext) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastPath]) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          show setLocal (setLocal (setLocal locs 11 (.ext (.okioPath f.path))) 12 (.ext (.okioPath f.path))) 13 (.i32 0) = locs1 from rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, hL1_4,
          pf_hstep_pure rfl, hL1_12,
          pf_hstep_pure rfl, hL1_6,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetPersistedDataPath hh hRepo hLazy1) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hRelTo) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hToStr) rfl,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; rw [hMem] at hContains; simpa using hContains) rfl,
          pf_hstep_branch_fallthrough rfl hIfNeF,
          pf_hstep_pure rfl, hL1_6,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetFileSystem hh hRepo) rfl,
          pf_hstep_pure rfl, hL1_12,
          pf_hstep_pure rfl, hL1_0,
          hSp1, hTo297]
      cases hOld : i64Slt maxAge age with
      | true =>
        -- Prefix file `f` deleted normally (`f.path ≠ failPath`, so `throwHook` returns `none`!)
        have hIfLeF : Jvm.evalBranchTarget h 303 (.ifle 397) [.i32 cmpVal] = some (false, 304, []) := by
          have hSleF : cmpVal.toBitVec.sle 0#32 = false := by
            dsimp only [cmpVal]; rw [ps_durationCompare_sle, hOld]; rfl
          unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [hSleF]
        obtain ⟨fC, rfl⟩ : ∃ fC, f2 = fC + 65 := ⟨f2 - 65, by simp at hFuel; omega⟩
        have hL3_0 : locs3 0 = .heapRef fnAddr := by simp [locs3, setLocal, hL2Le 0 (by omega), hL1_0]
        have hL3_6 : locs3 6 = .heapRef repoAddr := by simp [locs3, setLocal, hL2Le 6 (by omega), hL1_6]
        have hL3_7 : locs3 7 = .i64 maxAge := by simp [locs3, setLocal, hL2Le 7 (by omega), hL1_7]
        have hL3_12 : locs3 12 = .ext (.okioPath f.path) := by simp [locs3, setLocal, hL2Le 12 (by omega), hL1_12]
        have hL3_22 : locs3 22 = .ext .coroutineSuspended := by simp [locs3, setLocal, hL2_22, hL1_22]
        let hp2 : DataHeap := { hp1 with files := hp1.files.filter (fun x => x.path != f.path), deletedPaths := f.path :: hp1.deletedPaths }
        have hNoThrowDel : ∀ jhX,
            (if Jvm.canThrowInstr (.invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
                "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;")
             then th ⟨348, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath f.path), .ext (.fileSystem 0)], locs3, jhX, hp1⟩
                (.invokestatic "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
                "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;")
             else none) = none := by
          intro jhX
          simp [th, psDeleteIOExceptionThrowHook, beq_false_of_ne hNeFail]
        have hDelStep : ∀ jhX, Jvm.stepInvokeStaticGeneric h
            ⟨348, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath f.path), .ext (.fileSystem 0)], locs3, jhX, hp1⟩
            "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
            "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;" =
            .inl (some ⟨349, [.ext .unit], locs3, jhX, hp2⟩) := by
          intro jhX
          have hS := hh.stepInvokeStatic_base
            ⟨348, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath f.path), .ext (.fileSystem 0)], locs3, jhX, hp1⟩
            "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "delete$default"
            "(Lcom/alexvanyo/composelife/filesystem/AsyncFileSystem;Lokio/Path;ZLkotlin/coroutines/Continuation;ILjava/lang/Object;)Ljava/lang/Object;"
            (by decide) (by decide) (by decide) (by decide)
          change h.stepInvokeStatic _ _ _ _ = _; rw [hS]; rfl
        have hAcmp351 : Jvm.evalBranchTarget h 351 (.if_acmpne 396) [.ext .coroutineSuspended, .ext .unit, .ext .unit] =
            some (true, 396, [.ext .unit]) := by
          unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [Jvm.JvmVal.refEq?, hh.beqRefExt_eq, beqRefDataExt]
        have hPutInit : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal),
            Jvm.narrowForFieldDesc desc v = v →
            Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, v :: .heapRef fnAddr :: stk, locs3, jh1, hp1⟩ =
            .inl (some ⟨pc + 1, stk, locs3, jh1.set fnAddr (.instance clsPrune2 ((fname, v) :: fnF1.filter (fun x => x.1 != fname))), hp1⟩) := by
          intro pc fname desc v stk hvn; exact Jvm.stepInstr_putfield_instance h hFn1 hSub hvn
        have hPut : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal) (fields : List (String × DataVal)),
            Jvm.narrowForFieldDesc desc v = v →
            Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc)
              ⟨pc, v :: .heapRef fnAddr :: stk, locs3, jh1.set fnAddr (.instance clsPrune2 fields), hp1⟩ =
            .inl (some ⟨pc + 1, stk, locs3, jh1.set fnAddr (.instance clsPrune2 ((fname, v) :: fields.filter (fun x => x.1 != fname))), hp1⟩) := by
          intro pc fname desc v stk fields hvn
          have hg : (jh1.set fnAddr (.instance clsPrune2 fields)).get? fnAddr = some (.instance clsPrune2 fields) :=
            Jvm.jvmHeap_get?_set_self hFn1
          rw [Jvm.stepInstr_putfield_instance h hg hSub hvn, ps_jvmHeap_set_set]
        have hSpill311 : ∃ fnF2,
            Jvm.runJvmResWithHandlersFast h hdls th (fC + 10 + 41)
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 311
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 311)
              ⟨311, [.null, .i32 2, .heapRef fnAddr, .i32 0, .ext (.okioPath f.path), .ext (.fileSystem 0)], locs3, jh1, hp1⟩ =
            Jvm.runJvmResWithHandlersFast h hdls th (fC + 10)
              CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 396
              (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 396)
              ⟨396, [.ext .unit], locs3, jh1.set fnAddr (.instance clsPrune2 fnF2), hp2⟩ := by
          apply Exists.intro
          conv => lhs; rw [ps_prune2_drop311]
          rw [pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPutInit _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_spilling hh) rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowJ _)) rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowI _)) rfl,
            pf_hstep_normal trivial rfl (hNoThrowDel _) (by unfold Jvm.stepInstr; exact hDelStep _) rfl,
            pf_hstep_pure rfl,
            pf_hstep_pure rfl, hL3_22,
            pf_hstep_branch_taken rfl hAcmp351]
        rcases hSpill311 with ⟨fnF2, hSp2⟩
        let jh2 := jh1.set fnAddr (.instance clsPrune2 fnF2)
        have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := ps_repoOnJvmHeap_set_ne hRepo1 _ hNeAddr
        have hFn2 : jh2.get? fnAddr = some (.instance clsPrune2 fnF2) := Jvm.jvmHeap_get?_set_self hFn1
        have hIH := ih fC (by simp at hFuel; omega) (setLocal locs3 21 (.i32 1)) jh2 hp2 fnF2
          (by simp [locs3, setLocal, hL2Le 0 (by omega), hL1_0])
          (by simp [locs3, setLocal, hL2Le 2 (by omega), hL1_2])
          (by simp [locs3, setLocal, hL2Le 3 (by omega), hL1_3])
          (by simp [locs3, setLocal, hL2Le 4 (by omega), hL1_4])
          (by simp [locs3, setLocal, hL2Le 6 (by omega), hL1_6])
          (by simp [locs3, setLocal, hL2Le 7 (by omega), hL1_7])
          (by simp [locs3, setLocal, hL2Le 10 (by omega), hL1_10])
          (by simp [locs3, setLocal, hL2_22, hL1_22])
          hRepo2 hFn2
          (by simpa [hp2, hp1, DataHeap.setIter] using hLazy)
          (by simpa [hp2, hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
          (by simpa [hp2, hp1, DataHeap.getIter] using ps_getIter_setIter_self hp iid1 ((rest ++ failFile :: sfx).map (fun g => .ext (.okioPath g.path))))
          hFailDelete hNodup.2
          (fun g hg => by
            have hne : g.path ≠ f.path := by
              intro heq; apply hNodup.1; rw [← heq]; exact List.mem_map.mpr ⟨g, hg, rfl⟩
            simp only [hp2, hp1, DataHeap.findFile?, DataHeap.setIter]
            rw [ps_find?_filter_ne hp.files f.path g.path hne]
            exact hRestIn g hg)
        rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
        refine ⟨endSt, iters', ?_, hRepo', ?_⟩
        · rw [hPre297]
          conv => lhs; rw [ps_prune2_drop297]
          rw [pf_hstep_pure rfl,
            pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide),
            hL2Le 3 (by omega), hL1_3,
            pf_hstep_pure rfl, ps_setLocal_self,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hMinus) rfl,
            pf_hstep_pure rfl, hL3_7,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hCmp) rfl,
            pf_hstep_branch_fallthrough rfl hIfLeF,
            pf_hstep_pure rfl, hL3_6,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetFileSystem hh hRepo1) rfl,
            pf_hstep_pure rfl, hL3_12,
            pf_hstep_pure rfl,
            pf_hstep_pure rfl, hL3_0,
            pf_hstep_pure rfl,
            pf_hstep_pure rfl,
            hSp2, ps_prune2_drop396, pf_hstep_pure rfl, hTail397]
          exact hRun'
        · have hStep : psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks (f :: rest) hp.files hp.deletedPaths =
              psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest
                (hp.files.filter (fun x => x.path != f.path)) (f.path :: hp.deletedPaths) := by
            change (if refPaths.contains rel = true then
              psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths
            else
              if i64Slt maxAge age = true then
                psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest
                  (hp.files.filter (fun x => x.path != f.path)) (f.path :: hp.deletedPaths)
              else psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths) = _
            rw [hMem, hOld]; rfl
          rw [hHp', hStep]; rfl
      | false =>
        -- Prefix file `f` kept (`age ≤ maxAge`)
        have hIfLeT : Jvm.evalBranchTarget h 303 (.ifle 397) [.i32 cmpVal] = some (true, 397, []) := by
          have hSleT : cmpVal.toBitVec.sle 0#32 = true := by
            dsimp only [cmpVal]; rw [ps_durationCompare_sle, hOld]; rfl
          unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [hSleT]
        obtain ⟨fC, rfl⟩ : ∃ fC, f2 = fC + 16 := ⟨f2 - 16, by simp at hFuel; omega⟩
        have hL3_7 : locs3 7 = .i64 maxAge := by simp [locs3, setLocal, hL2Le 7 (by omega), hL1_7]
        have hIH := ih fC (by simp at hFuel; omega) (setLocal locs3 21 (.i32 1)) jh1 hp1 fnF1
          (by simp [locs3, setLocal, hL2Le 0 (by omega), hL1_0])
          (by simp [locs3, setLocal, hL2Le 2 (by omega), hL1_2])
          (by simp [locs3, setLocal, hL2Le 3 (by omega), hL1_3])
          (by simp [locs3, setLocal, hL2Le 4 (by omega), hL1_4])
          (by simp [locs3, setLocal, hL2Le 6 (by omega), hL1_6])
          (by simp [locs3, setLocal, hL2Le 7 (by omega), hL1_7])
          (by simp [locs3, setLocal, hL2Le 10 (by omega), hL1_10])
          (by simp [locs3, setLocal, hL2_22, hL1_22])
          hRepo1 hFn1 hLazy1
          (by simpa [hp1, DataHeap.getSet, DataHeap.setIter] using hSet)
          (ps_getIter_setIter_self hp iid1 _) hFailDelete hNodup.2
          (fun g hg => by simpa [hp1, DataHeap.findFile?, DataHeap.setIter] using hRestIn g hg)
        rcases hIH with ⟨endSt, iters', hRun', hRepo', hHp'⟩
        refine ⟨endSt, iters', ?_, hRepo', ?_⟩
        · rw [hPre297]
          conv => lhs; rw [ps_prune2_drop297]
          rw [pf_hstep_pure rfl,
            pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide),
            hL2Le 3 (by omega), hL1_3,
            pf_hstep_pure rfl, ps_setLocal_self,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hMinus) rfl,
            pf_hstep_pure rfl, hL3_7,
            pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hCmp) rfl,
            pf_hstep_branch_taken rfl hIfLeT, hTail397]
          exact hRun'
        · have hStep : psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks (f :: rest) hp.files hp.deletedPaths =
              psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths := by
            change (if refPaths.contains rel = true then
              psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths
            else
              if i64Slt maxAge age = true then
                psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest
                  (hp.files.filter (fun x => x.path != f.path)) (f.path :: hp.deletedPaths)
              else psPruneStepFiles refPaths clockNowMs maxAge hp.pathLinks rest hp.files hp.deletedPaths) = _
            rw [hMem, hOld]; rfl
          rw [hHp', hStep]; rfl

/-- **Universal `IOException` Fault-Path Theorem (Over Real Lifted Exception Table)**:
Executing the real lifted JVM bytecode of
`CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2.invokeSuspend` under
`Jvm.runJvmResWithHandlers` with its **real lifted exception table**
(`CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers`) and
`psDeleteIOExceptionThrowHook failFile.path msg` on ANY well-formed database+filesystem state `hp`
satisfying `NoDanglingFilePaths hp` whose `AutosavedCellStates` directory contains a stale
unreferenced file `failFile` (`hp.files.filter (·.dir == psAutosaveDir) = pfx ++ failFile :: sfx`,
`psShouldDeleteFile hp maxAge failFile = true`):
1. Catches the `IOException` thrown by `AsyncFileSystem.delete$default` at PC 348 via the lifted
   `catch (exception: Exception)` handler `[268, 349) → 400`, logging the failure (`logCount + 1`),
   checking `coroutineContext.ensureActive()`, and returning **`some (.returned (.boxedBool false), endSt)`**
   WITHOUT crashing or escaping uncaught,
2. Leaves `dbCellStates` and `deletedCellStateIds` untouched and leaves `failFile` on disk,
3. Preserves **`NoDanglingFilePaths endSt.heap`**, **`MostRecentAutosaveRetained hp endSt.heap`**,
   and **`PatternCollectionEntriesRetained hp endSt.heap`**! -/
theorem pruneUnusedAutosavedCellStates_ioException_returns_false_and_preserves_invariants
    {wf rf repoAddr fnAddr fuel : Nat} {maxAge : UInt64} {msg : String}
    {pfx sfx : List HeapFileRec} {failFile : HeapFileRec}
    {jh : Jvm.JvmHeap DataExt} {hp : DataHeap}
    (hNeAddr : repoAddr ≠ fnAddr)
    (hRepo : PsRepoOnJvmHeap jh repoAddr)
    (hFn : jh.get? fnAddr = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
       ("$maxAge", .i64 maxAge), ("label", .i32 0)]))
    (hWf : PsHeapWellFormed hp)
    (hNoDang : NoDanglingFilePaths hp)
    (hMatchSplit : hp.files.filter (fun f => f.dir == psAutosaveDir) = pfx ++ failFile :: sfx)
    (hFailDel : psShouldDeleteFile hp maxAge failFile = true)
    (hLid : hp.nextListId + 1 < 2 ^ 32)
    (hFuel : psPruneInnerFuel hp + 62 ≤ fuel) :
    ∃ endSt,
      Jvm.runJvmResWithHandlers (psMidHooks wf rf)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        (psDeleteIOExceptionThrowHook failFile.path msg)
        fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
        some (.returned (.boxedBool false), endSt) ∧
      endSt.heap.logCount = hp.logCount + 1 ∧
      endSt.heap.dbCellStates = hp.dbCellStates ∧
      endSt.heap.deletedCellStateIds = hp.deletedCellStateIds ∧
      failFile ∈ endSt.heap.files ∧
      NoDanglingFilePaths endSt.heap ∧
      MostRecentAutosaveRetained hp endSt.heap ∧
      PatternCollectionEntriesRetained hp endSt.heap := by
  let h := psMidHooks wf rf
  have hh : PsPrune2HookCompat h := ps_prune2Compat_psMidHooks wf rf
  haveI : Jvm.HasDefaultIsZero h := ⟨hh.isZero?_eq⟩
  let hdls := CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
  let th := psDeleteIOExceptionThrowHook failFile.path msg
  have hSub : (clsPrune2 == "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" ||
      h.isSubtypeOf clsPrune2 "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2") = true := by
    simp [clsPrune2]
  have hNarrowObj : ∀ (v : DataVal), Jvm.narrowForFieldDesc "Ljava/lang/Object;" v = v := fun _ => rfl
  have hNarrowI : ∀ (v : DataVal), Jvm.narrowForFieldDesc "I" v = v := fun _ => rfl
  -- Step 1: Entry PC 0 -> 64 (55 steps, never hits `delete$default`)
  let autos := hp.dbCellStates.filter (fun p => p.2.wasAutosaved)
  let lid0 := hp.nextListId
  let lid1 := lid0 + 1
  let iid0 := hp.nextIterId
  let arrAddr := jh.objects.size
  have hRepoNeArr : repoAddr ≠ arrAddr := by have := Jvm.jvmHeap_get?_some_lt hRepo.1; omega
  have hFnNeArr : fnAddr ≠ arrAddr := by have := Jvm.jvmHeap_get?_some_lt hFn; omega
  let locs0 := (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh).locals
  have hL0_0 : locs0 0 = .heapRef fnAddr := rfl
  have hL0_1 : locs0 1 = .ext .unit := rfl
  let fnFields64 : List (String × DataVal) :=
    [("label", .i32 1), ("L$1", .ext (.instant hp.clockNowMs)),
     ("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge)]
  let jh1 := jh.set fnAddr (.instance clsPrune2 fnFields64)
  have hFn1 : jh1.get? fnAddr = some (.instance clsPrune2 fnFields64) := Jvm.jvmHeap_get?_set_self hFn
  have hRepo1 : PsRepoOnJvmHeap jh1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo _ hNeAddr
  have hSz1 : jh1.objects.size = arrAddr := by
    rcases jh with ⟨o, s⟩; simp only [jh1, arrAddr, Jvm.JvmHeap.set]; split <;> simp
  let jh2 := (jh1.allocFast (.instance "java/util/ArrayList" [])).2
  have hArr2 : jh2.get? arrAddr = some (.instance "java/util/ArrayList" []) := by
    rw [← hSz1]; exact ps_allocFast_get?_self jh1 _
  let jh3 := jh2.writeField arrAddr "listId" (.i32 lid1.toUInt32)
  have hJh3Eq : jh3 = jh2.set arrAddr (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]) :=
    ps_writeField_eq_set hArr2 "listId" (.i32 lid1.toUInt32)
  have hArr3 : jh3.get? arrAddr = some (.instance "java/util/ArrayList" [("listId", .i32 lid1.toUInt32)]) := by
    rw [hJh3Eq]; exact Jvm.jvmHeap_get?_set_self hArr2
  have hRepo2 : PsRepoOnJvmHeap jh2 repoAddr := by
    rw [show jh2 = (jh1.alloc (.instance "java/util/ArrayList" [])).2 from ps_allocFast_snd_eq_alloc _ _]
    exact ps_repoOnJvmHeap_alloc hRepo1 _
  have hRepo3 : PsRepoOnJvmHeap jh3 repoAddr := by rw [hJh3Eq]; exact ps_repoOnJvmHeap_set_ne hRepo2 _ hRepoNeArr
  have hFn2 : jh2.get? fnAddr = some (.instance clsPrune2 fnFields64) := by
    have hlt := Jvm.jvmHeap_get?_some_lt hFn1
    rw [show jh2 = (jh1.alloc (.instance "java/util/ArrayList" [])).2 from ps_allocFast_snd_eq_alloc _ _,
      Jvm.jvmHeap_get?_alloc_old jh1 _ hlt]; exact hFn1
  have hFn3 : jh3.get? fnAddr = some (.instance clsPrune2 fnFields64) := by
    rw [hJh3Eq, Jvm.jvmHeap_get?_set_ne jh2 _ hFnNeArr]; exact hFn2
  let hp1 : DataHeap := { hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1))) with nextListId := lid1 }
  let hp2 : DataHeap := { hp1.setList lid1 [] with nextListId := lid1 + 1 }
  let hp3 : DataHeap :=
    { ((hp.setList lid0 (autos.map (fun p => .ext (.dbCellState p.1)))).setList lid1 []).setIter iid0
        (autos.map (fun p => .ext (.dbCellState p.1))) with
      nextListId := lid1 + 1, nextIterId := iid0 + 1 }
  let locsA : Nat → DataVal :=
    setLocal (setLocal (setLocal locs0 2 (.ext (.coroutineScope 0))) 22 (.ext .coroutineSuspended))
      3 (.ext (.instant hp.clockNowMs))
  let locs64 : Nat → DataVal :=
    setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal (setLocal locsA
      5 (.ext (.listRef lid0))) 6 (.i32 0)) 7 (.ext (.listRef lid0))) 8 (.heapRef arrAddr))
      9 (.i32 0)) 10 (.ext (.listRef lid0))) 11 (.i32 0)) 12 (.ext (.iterRef iid0))
  have hEntry64 : ∀ f0,
      Jvm.runJvmResWithHandlersFast h hdls th (f0 + 55)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog ⟨0, [], locs0, jh, hp⟩ =
      Jvm.runJvmResWithHandlersFast h hdls th f0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
        ⟨64, [], locs64, jh3, hp3⟩ := by
    intro f0
    have hCastScope : Jvm.evalCheckCast h jh "kotlinx/coroutines/CoroutineScope" (.ext (.coroutineScope 0)) =
        some (.ext (.coroutineScope 0)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh _ _ _ rfl
    have hCastCont : Jvm.evalCheckCast h jh "kotlin/coroutines/Continuation" (.heapRef fnAddr) =
        some (.heapRef fnAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hFn
    have hCastIter : Jvm.evalCheckCast h jh1 "java/lang/Iterable" (.ext (.listRef lid0)) =
        some (.ext (.listRef lid0)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh1 _ _ _ rfl
    have hCastCol : Jvm.evalCheckCast h jh3 "java/util/Collection" (.heapRef arrAddr) =
        some (.heapRef arrAddr) := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat hArr3
    have hGetAutos : Jvm.stepInvokeVirtualGeneric h ⟨30, [.heapRef fnAddr, .ext (.cellStateQueriesWrapper 0)], locsA, jh1, hp⟩
        "com/alexvanyo/composelife/database/CellStateQueriesWrapper" "getAutosavedCellStates"
        "(Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" = .inl (some ⟨31, [.ext (.listRef lid0)], locsA, jh1, hp1⟩) := rfl
    have hAcmp33 : Jvm.evalBranchTarget h 33 (.if_acmpne 43) [.ext .coroutineSuspended, .ext (.listRef lid0), .ext (.listRef lid0)] =
        some (true, 43, [.ext (.listRef lid0)]) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [Jvm.JvmVal.refEq?, hh.beqRefExt_eq, beqRefDataExt]
    have hArrInit : ∀ locsX, Jvm.stepInvokeSpecialGeneric h ⟨52, [.heapRef arrAddr, .heapRef arrAddr], locsX, jh2, hp1⟩
        "java/util/ArrayList" "<init>" "()V" = .inl (some ⟨53, [.heapRef arrAddr], locsX, jh3, hp2⟩) := by
      intro locsX
      have hEq : Jvm.stepInvokeSpecialGeneric h ⟨52, [.heapRef arrAddr, .heapRef arrAddr], locsX, jh2, hp1⟩
          "java/util/ArrayList" "<init>" "()V" =
        (match jh2.get? arrAddr with
          | some (.instance "java/util/ArrayList" _) =>
            let lid := hp1.nextListId; let hp' := { hp1.setList lid [] with nextListId := lid + 1 }
            let jh' := jh2.writeField arrAddr "listId" (.i32 lid.toUInt32)
            Sum.inl (some (Jvm.JvmState.mk 53 [.heapRef arrAddr] locsX jh' hp'))
          | _ => Sum.inr none) := rfl
      rw [hEq, hArr2]; rfl
    have hHp2Get0 : hp2.getList lid0 = autos.map (fun p => .ext (.dbCellState p.1)) := by
      have hne : (lid1 == lid0) = false := beq_false_of_ne (by omega)
      unfold DataHeap.getList
      change (match ((lid1, []) :: ((lid0, autos.map (fun p => .ext (.dbCellState p.1))) ::
          hp.lists.filter (fun p => p.1 != lid0)).filter (fun p => p.1 != lid1)).find? (fun p => p.1 == lid0) with
        | some (_, xs) => xs | none => []) = _
      simp only [List.find?_cons, hne, ↓reduceIte, List.filter_cons,
        show (lid0 != lid1) = true from bne_iff_ne.mpr (by omega), beq_self_eq_true]
    have hIter0 : ∀ locsX, Jvm.stepInvokeInterfaceGeneric h ⟨62, [.ext (.listRef lid0)], locsX, jh3, hp2⟩
        "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" = .inl (some ⟨63, [.ext (.iterRef iid0)], locsX, jh3, hp3⟩) := by
      intro locsX
      have hEq : Jvm.stepInvokeInterfaceGeneric h ⟨62, [.ext (.listRef lid0)], locsX, jh3, hp2⟩
          "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" =
        (let elems := hp2.getList lid0; let iid := hp2.nextIterId
          let hp' := { hp2.setIter iid elems with nextIterId := iid + 1 }
          Sum.inl (some (Jvm.JvmState.mk 63 [.ext (.iterRef iid)] locsX jh3 hp'))) := rfl
      rw [hEq, hHp2Get0]; rfl
    have hPutInit : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal),
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, v :: .heapRef fnAddr :: stk, locsA, jh, hp⟩ =
        .inl (some ⟨pc + 1, stk, locsA, jh.set fnAddr (.instance clsPrune2 ((fname, v) ::
          [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)].filter
            (fun x => x.1 != fname))), hp⟩) := by
      intro pc fname desc v stk hvn; exact Jvm.stepInstr_putfield_instance h hFn hSub hvn
    have hPut : ∀ (pc : Nat) (fname desc : String) (v : DataVal) (stk : List DataVal) (fields : List (String × DataVal)),
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc)
          ⟨pc, v :: .heapRef fnAddr :: stk, locsA, jh.set fnAddr (.instance clsPrune2 fields), hp⟩ =
        .inl (some ⟨pc + 1, stk, locsA, jh.set fnAddr (.instance clsPrune2 ((fname, v) :: fields.filter (fun x => x.1 != fname))), hp⟩) := by
      intro pc fname desc v stk fields hvn
      have hg : (jh.set fnAddr (.instance clsPrune2 fields)).get? fnAddr = some (.instance clsPrune2 fields) :=
        Jvm.jvmHeap_get?_set_self hFn
      rw [Jvm.stepInstr_putfield_instance h hg hSub hvn, ps_jvmHeap_set_set]
    have hGf : ∀ pc fname desc v stk,
        (([("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)].find?
          (fun p => p.1 == fname)).map Prod.snd = some v) →
        Jvm.stepInstr h (.getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, .heapRef fnAddr :: stk, locs0, jh, hp⟩ =
        .inl (some ⟨pc + 1, v :: stk, locs0, jh, hp⟩) := by
      intro pc fname desc v stk hv; unfold Jvm.stepInstr; dsimp only; rw [hFn]; dsimp only; rw [hSub]; simp [hv]
    have hGfLocs : ∀ pc fname desc v stk locsX,
        (([("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr), ("$maxAge", .i64 maxAge), ("label", .i32 0)].find?
          (fun p => p.1 == fname)).map Prod.snd = some v) →
        Jvm.stepInstr h (.getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, .heapRef fnAddr :: stk, locsX, jh, hp⟩ =
        .inl (some ⟨pc + 1, v :: stk, locsX, jh, hp⟩) := by
      intro pc fname desc v stk locsX hv; unfold Jvm.stepInstr; dsimp only; rw [hFn]; dsimp only; rw [hSub]; simp [hv]
    have hNewArr : ∀ locsX stk,
        Jvm.stepInstr h (.newClass "java/util/ArrayList") ⟨50, stk, locsX, jh1, hp1⟩ =
        .inl (some ⟨51, .heapRef arrAddr :: stk, locsX, jh2, hp1⟩) := by
      intro locsX stk
      change Sum.inl (some (Jvm.JvmState.mk 51 (.heapRef jh1.objects.size :: stk) locsX jh2 hp1)) = _
      rw [hSz1]
    have hClockNow : ∀ locsX,
        Jvm.stepInstr h (.invokeinterface "kotlin/time/Clock" "now" "()Lkotlin/time/Instant;")
          ⟨14, [.ext (.clock 0)], locsX, jh, hp⟩ =
        .inl (some ⟨15, [.ext (.instant hp.clockNowMs)], locsX, jh, hp⟩) := fun _ => rfl
    conv => lhs; arg 7; rw [ps_prune2_drop0]
    rw [pf_hstep_pure rfl, hL0_0,
      pf_hstep_normal trivial rfl rfl (hGf _ _ _ _ _ rfl) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastScope]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_getSuspended hh) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      pf_hstep_normal trivial rfl rfl (hGfLocs _ _ _ _ _ _ rfl) rfl,
      pf_hstep_branch_taken (target := 9) rfl (by unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rfl),
      ps_prune2_drop9,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_1,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_throwOnFailure_unit hh) rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL0_0,
      pf_hstep_normal trivial rfl rfl (hGfLocs _ _ _ _ _ _ rfl) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetClock hh hRepo) rfl,
      pf_hstep_normal trivial rfl rfl (hClockNow _) rfl,
      pf_hstep_pure rfl,
      show setLocal (setLocal (setLocal locs0 2 (.ext (.coroutineScope 0))) 22 (.ext .coroutineSuspended))
        3 (.ext (.instant hp.clockNowMs)) = locsA from rfl,
      pf_hstep_pure rfl, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      pf_hstep_normal trivial rfl rfl (hGfLocs _ _ _ _ _ _ rfl) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetCellStateQueries hh hRepo) rfl,
      pf_hstep_pure rfl, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastCont]) rfl,
      pf_hstep_pure rfl, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      pf_hstep_pure rfl, show locsA 2 = .ext (.coroutineScope 0) by simp [locsA, setLocal],
      pf_hstep_normal trivial rfl rfl (hPutInit _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      pf_hstep_pure rfl, show locsA 3 = .ext (.instant hp.clockNowMs) by simp [locsA, setLocal],
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, show locsA 0 = .heapRef fnAddr by simp [locsA, setLocal, hL0_0],
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut _ _ _ _ _ _ (hNarrowI _)) rfl,
      show jh.set fnAddr (.instance clsPrune2
        (("label", .i32 1) :: (("L$1", .ext (.instant hp.clockNowMs)) ::
          (("L$0", .ext (.coroutineScope 0)) ::
            [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef repoAddr),
             ("$maxAge", .i64 maxAge), ("label", .i32 0)].filter (fun x => x.1 != "L$0")).filter
          (fun x => x.1 != "L$1")).filter (fun x => x.1 != "label"))) = jh1 from rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hGetAutos) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, show locsA 22 = .ext .coroutineSuspended by simp [locsA, setLocal],
      pf_hstep_branch_taken rfl hAcmp33,
      ps_prune2_drop43,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastIter]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hNewArr _ _) rfl,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hArrInit _) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastCol]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hIter0 _) rfl,
      pf_hstep_pure rfl]
  -- Step 2: Loop 1 (PC 64 -> 94, never hits `delete$default`)
  have hLoop1Aux : ∀ (rem : List (Nat × DbCellStateRec)) (acc : List String) (fL : Nat)
      (locsL : Nat → DataVal) (hpL : DataHeap),
      35 * rem.length + 5 ≤ fL →
      locsL 12 = .ext (.iterRef iid0) → locsL 8 = .heapRef arrAddr →
      (∀ p ∈ rem, hpL.getDbCellState? p.1 = some p.2) →
      hpL.getIter iid0 = rem.map (fun p => .ext (.dbCellState p.1)) →
      hpL.getList lid1 = acc.map Jvm.JvmVal.str →
      ∃ f94 locs94 iters94 lists94,
        fL - (35 * rem.length + 5) ≤ f94 ∧
        (∀ k ≤ 12, locs94 k = locsL k) ∧ locs94 22 = locsL 22 ∧
        ({ hpL with iters := iters94, lists := lists94 } : DataHeap).getList lid1 =
          (acc ++ rem.filterMap (fun p => p.2.serializedCellStateFile)).map Jvm.JvmVal.str ∧
        Jvm.runJvmResWithHandlersFast h hdls th fL
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 64
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 64)
          ⟨64, [], locsL, jh3, hpL⟩ =
        Jvm.runJvmResWithHandlersFast h hdls th f94
          CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 94
          (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94)
          ⟨94, [], locs94, jh3, { hpL with iters := iters94, lists := lists94 }⟩ := by
    intro rem
    induction rem with
    | nil =>
      intro acc fL locsL hpL hFL hL12 hL8 _ hIt hLi
      obtain ⟨f0, rfl⟩ : ∃ f0, fL = f0 + 3 := ⟨fL - 3, by omega⟩
      have hHN : Jvm.stepInvokeInterfaceGeneric h ⟨65, [.ext (.iterRef iid0)], locsL, jh3, hpL⟩
          "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨66, [.i32 0], locsL, jh3, hpL⟩) :=
        ps_invokeInterface_hasNext_nil hh.toPsBaseHookCompat (by simpa using hIt)
      have hIfEqT : Jvm.evalBranchTarget h 66 (.ifeq 94) [.i32 0] = some (true, 94, []) := by
        unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
      refine ⟨f0, locsL, hpL.iters, hpL.lists, by omega, fun _ _ => rfl, rfl, by simpa using hLi, ?_⟩
      conv => lhs; rw [ps_prune2_drop64]
      rw [pf_hstep_pure rfl, hL12,
        pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHN) rfl,
        pf_hstep_branch_taken rfl hIfEqT]
    | cons p rest ih =>
      intro acc fL locsL hpL hFL hL12 hL8 hDb hIt hLi
      have hHN : Jvm.stepInvokeInterfaceGeneric h ⟨65, [.ext (.iterRef iid0)], locsL, jh3, hpL⟩
          "java/util/Iterator" "hasNext" "()Z" = .inl (some ⟨66, [.i32 1], locsL, jh3, hpL⟩) :=
        ps_invokeInterface_hasNext_cons hh.toPsBaseHookCompat hIt
      let hpL1 := hpL.setIter iid0 (rest.map (fun q => .ext (.dbCellState q.1)))
      have hNx : Jvm.stepInvokeInterfaceGeneric h ⟨68, [.ext (.iterRef iid0)], locsL, jh3, hpL⟩
          "java/util/Iterator" "next" "()Ljava/lang/Object;" =
          .inl (some ⟨69, [.ext (.dbCellState p.1)], locsL, jh3, hpL1⟩) :=
        ps_invokeInterface_next_cons hh.toPsBaseHookCompat hIt
      have hDbP : hpL1.getDbCellState? p.1 = some p.2 := by
        simpa [hpL1, DataHeap.getDbCellState?, DataHeap.setIter] using hDb p (List.mem_cons_self ..)
      have hCastDb : Jvm.evalCheckCast h jh3 "com/alexvanyo/composelife/database/CellState" (.ext (.dbCellState p.1)) =
          some (.ext (.dbCellState p.1)) := ps_evalCheckCast_ext hh.toPsBaseHookCompat jh3 _ _ _ rfl
      have hGetSer : ∀ locsX, Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState p.1)], locsX, jh3, hpL1⟩
          "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
          .inl (some ⟨81, [match p.2.serializedCellStateFile with | some s => .str s | none => .null], locsX, jh3, hpL1⟩) := by
        intro locsX
        have hEq : Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState p.1)], locsX, jh3, hpL1⟩
            "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
          (match hpL1.getDbCellState? p.1 with
            | some r => Sum.inl (some (Jvm.JvmState.mk 81 [match r.serializedCellStateFile with | some s => .str s | none => .null] locsX jh3 hpL1))
            | none => Sum.inr none) := rfl
        rw [hEq, hDbP]
      have hIfEqF : Jvm.evalBranchTarget h 66 (.ifeq 94) [.i32 1] = some (false, 67, []) := by
        unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
      let locsM : Nat → DataVal :=
        setLocal (setLocal (setLocal (setLocal (setLocal locsL
          13 (.ext (.dbCellState p.1))) 14 (.ext (.dbCellState p.1))) 15 (.i32 0))
          16 (.ext (.dbCellState p.1))) 17 (.i32 0)
      cases hSer : p.2.serializedCellStateFile with
      | none =>
        obtain ⟨f0, rfl⟩ : ∃ f0, fL = f0 + 22 := ⟨fL - 22, by simp at hFL; omega⟩
        have hGetSerN : ∀ locsX, Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState p.1)], locsX, jh3, hpL1⟩
            "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
            .inl (some ⟨81, [.null], locsX, jh3, hpL1⟩) := fun locsX => by simpa [hSer] using hGetSer locsX
        rcases ih acc f0 locsM hpL1 (by simp at hFL; omega)
            (by simp [locsM, setLocal, hL12]) (by simp [locsM, setLocal, hL8])
            (fun q hq => by simpa [hpL1, DataHeap.getDbCellState?, DataHeap.setIter] using hDb q (List.mem_cons_of_mem _ hq))
            (ps_getIter_setIter_self hpL iid0 _)
            (by simpa [hpL1, DataHeap.getList, DataHeap.setIter] using hLi) with
          ⟨f94, locs94, it94, li94, hF94, hLe94, h22, hLi94, hRun94⟩
        refine ⟨f94, locs94, it94, li94, by simp at hFL ⊢; omega,
          fun k hk => by rw [hLe94 k hk]; simp [locsM, setLocal, show k ≠ 17 by omega, show k ≠ 16 by omega,
            show k ≠ 15 by omega, show k ≠ 14 by omega, show k ≠ 13 by omega],
          by rw [h22]; simp [locsM, setLocal], by simpa [hpL1, DataHeap.setIter, hSer] using hLi94, ?_⟩
        conv => lhs; rw [ps_prune2_drop64]
        rw [pf_hstep_pure rfl, hL12,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHN) rfl,
          pf_hstep_branch_fallthrough rfl hIfEqF,
          pf_hstep_pure rfl, hL12,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hNx) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_self,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastDb]) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hGetSerN _) rfl,
          pf_hstep_pure rfl,
          pf_hstep_branch_taken rfl rfl, ps_prune2_drop91,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_branch_taken rfl rfl]
        exact hRun94
      | some s =>
        obtain ⟨f0, rfl⟩ : ∃ f0, fL = f0 + 29 := ⟨fL - 29, by simp at hFL; omega⟩
        have hGetSerS : ∀ locsX, Jvm.stepInvokeVirtualGeneric h ⟨80, [.ext (.dbCellState p.1)], locsX, jh3, hpL1⟩
            "com/alexvanyo/composelife/database/CellState" "getSerializedCellStateFile" "()Ljava/lang/String;" =
            .inl (some ⟨81, [.str s], locsX, jh3, hpL1⟩) := fun locsX => by simpa [hSer] using hGetSer locsX
        let locsM2 := setLocal (setLocal locsM 18 (.str s)) 19 (.i32 0)
        let hpL2 := hpL1.setList lid1 ((acc ++ [s]).map Jvm.JvmVal.str)
        have hLidNat : lid1.toUInt32.toNat = lid1 := ps_toUInt32_toNat_of_lt hLid
        have hAdd : Jvm.stepInvokeInterfaceGeneric h ⟨88, [.str s, .heapRef arrAddr], locsM2, jh3, hpL1⟩
            "java/util/Collection" "add" "(Ljava/lang/Object;)Z" = .inl (some ⟨89, [.i32 1], locsM2, jh3, hpL2⟩) := by
          have hRead : jh3.readField? (.heapRef arrAddr) "listId" = some (.i32 lid1.toUInt32) := by
            rw [ps_readField?_of_get? hArr3]; rfl
          unfold Jvm.stepInvokeInterfaceGeneric; simp only; rw [hArr3]
          have hEq : h.stepInvokeInterface ⟨88, [.str s, .heapRef arrAddr], locsM2, jh3, hpL1⟩
              "java/util/Collection" "add" "(Ljava/lang/Object;)Z" =
            (match getCollectionId? jh3 (.heapRef arrAddr) with
              | some lid =>
                let cur := hpL1.getList lid
                let hp' := hpL1.setList lid (cur ++ [.str s])
                Sum.inl (some (Jvm.JvmState.mk 89 [.i32 1] locsM2 jh3 hp'))
              | none => Sum.inr none) := rfl
          rw [hEq]
          have hCid : getCollectionId? jh3 (.heapRef arrAddr) = some lid1 := by simp [getCollectionId?, hRead, hLidNat]
          rw [hCid]; dsimp only
          have hCur : hpL1.getList lid1 = acc.map Jvm.JvmVal.str := by
            simpa [hpL1, DataHeap.getList, DataHeap.setIter] using hLi
          rw [hCur]; simp [hpL2, List.map_append]
        rcases ih (acc ++ [s]) f0 locsM2 hpL2 (by simp at hFL; omega)
            (by simp [locsM2, locsM, setLocal, hL12]) (by simp [locsM2, locsM, setLocal, hL8])
            (fun q hq => by simpa [hpL2, hpL1, DataHeap.getDbCellState?, DataHeap.setList, DataHeap.setIter] using hDb q (List.mem_cons_of_mem _ hq))
            (by simpa [hpL2, DataHeap.getIter, DataHeap.setList] using ps_getIter_setIter_self hpL iid0 _)
            (ps_getList_setList_self hpL1 lid1 _) with
          ⟨f94, locs94, it94, li94, hF94, hLe94, h22, hLi94, hRun94⟩
        refine ⟨f94, locs94, it94, li94, by simp at hFL ⊢; omega,
          fun k hk => by rw [hLe94 k hk]; simp [locsM2, locsM, setLocal, show k ≠ 19 by omega, show k ≠ 18 by omega,
            show k ≠ 17 by omega, show k ≠ 16 by omega, show k ≠ 15 by omega, show k ≠ 14 by omega, show k ≠ 13 by omega],
          by rw [h22]; simp [locsM2, locsM, setLocal], by simpa [hpL2, hpL1, DataHeap.setList, DataHeap.setIter, hSer, List.append_assoc] using hLi94, ?_⟩
        conv => lhs; rw [ps_prune2_drop64]
        rw [pf_hstep_pure rfl, hL12,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hHN) rfl,
          pf_hstep_branch_fallthrough rfl hIfEqF,
          pf_hstep_pure rfl, hL12,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hNx) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_self,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastDb]) rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_self,
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hGetSerS _) rfl,
          pf_hstep_pure rfl,
          pf_hstep_branch_fallthrough rfl rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          pf_hstep_pure rfl,
          show setLocal (setLocal locsM 18 (.str s)) 19 (.i32 0) = locsM2 from rfl,
          pf_hstep_pure rfl, show locsM2 8 = .heapRef arrAddr by simp [locsM2, locsM, setLocal, hL8],
          pf_hstep_pure rfl, show locsM2 18 = .str s by simp [locsM2, setLocal],
          pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hAdd) rfl,
          pf_hstep_pure rfl,
          pf_hstep_branch_taken rfl rfl, ps_prune2_drop92,
          pf_hstep_pure rfl,
          pf_hstep_branch_taken rfl rfl]
        exact hRun94
  have hAutosLen : autos.length ≤ hp.dbCellStates.length := List.length_filter_le _ _
  have hMatchLen : (pfx ++ failFile :: sfx).length ≤ hp.files.length := by
    rw [← hMatchSplit]; exact List.length_filter_le _ _
  have hFuelUnf : 200 + 40 * hp.dbCellStates.length + 180 * hp.files.length + 62 ≤ fuel := hFuel
  have hDbAutos : ∀ p ∈ autos, hp3.getDbCellState? p.1 = some p.2 := by
    intro p hpMem
    have hMem := (List.mem_filter.mp hpMem).1
    have hFind := ps_getDbCellState?_of_mem_nodup hWf.dbKeysUnique hMem
    simpa [hp3, DataHeap.getDbCellState?, DataHeap.setIter, DataHeap.setList] using hFind
  rcases hLoop1Aux autos [] (fuel - 55) locs64 hp3 (by omega)
      (by simp [locs64, setLocal]) (by simp [locs64, setLocal]) hDbAutos
      (by simp [hp3, DataHeap.getIter, DataHeap.setIter])
      (by simp [hp3, DataHeap.getList, DataHeap.setIter, DataHeap.setList]) with
    ⟨f94, locs94, it94, li94, hF94, hLe94, h94_22, hList94, hRunLoop1⟩
  let hp94 : DataHeap := { hp3 with iters := it94, lists := li94 }
  -- Step 3: PC 94 -> 169 (`toSet`, `listOrNull`, `isEmpty = false`, `iterator`, 58 steps)
  let refPaths := psAutosavedRelPaths hp.dbCellStates
  let sid := hp94.nextSetId
  let hpS1 : DataHeap := { hp94.setSet sid (refPaths.map Jvm.JvmVal.str) with nextSetId := sid + 1 }
  let hpS1b : DataHeap := hpS1.recordPathLink psAutosaveDir psBasePath "AutosavedCellStates"
  let lid2 := hpS1b.nextListId
  let hpS2 : DataHeap := { hpS1b.setList lid2 ((pfx ++ failFile :: sfx).map (fun f => .ext (.okioPath f.path))) with nextListId := lid2 + 1 }
  let iid1 := hpS2.nextIterId
  let hpS3 : DataHeap := { hpS2.setIter iid1 ((pfx ++ failFile :: sfx).map (fun f => .ext (.okioPath f.path))) with nextIterId := iid1 + 1 }
  let locs94_1 := setLocal locs94 4 (.ext (.setRef sid))
  let locs94_2 := setLocal (setLocal (setLocal (setLocal locs94_1 5 (.ext (.listRef lid2)))
    6 (.heapRef repoAddr)) 7 (.i64 maxAge)) 9 (.i32 0)
  let fnFields1 : List (String × DataVal) :=
    ("label", .i32 2) :: (("L$2", .ext (.setRef sid)) :: (("L$1", .ext (.instant hp.clockNowMs)) ::
      (("L$0", .ext (.coroutineScope 0)) :: fnFields64.filter (fun p => p.1 != "L$0")).filter
      (fun p => p.1 != "L$1")).filter (fun p => p.1 != "L$2")).filter (fun p => p.1 != "label")
  let jhM1 := jh3.set fnAddr (.instance clsPrune2 fnFields1)
  have hRepoM1 : PsRepoOnJvmHeap jhM1 repoAddr := ps_repoOnJvmHeap_set_ne hRepo3 _ hNeAddr
  have hFnM1 : jhM1.get? fnAddr = some (.instance clsPrune2 fnFields1) := Jvm.jvmHeap_get?_set_self hFn3
  have hLazy94 : hp94.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
    simpa [hp94, hp3, DataHeap.setIter, DataHeap.setList] using hWf.persistedPath
  have hLazyS1 : hpS1.lazyValues.find? (fun p => p.1 == 0) = some (0, .ext (.okioPath psBasePath)) := by
    simpa [hpS1, DataHeap.setSet] using hLazy94
  have hFiles94 : hp94.files = hp.files := by simp [hp94, hp3, DataHeap.setIter, DataHeap.setList]
  have hMatchNodup : ((pfx ++ failFile :: sfx).map (·.path)).Nodup := by
    rw [← hMatchSplit]; exact hWf.filePathsUnique.sublist (List.filter_sublist.map (fun f : HeapFileRec => f.path))
  have hFailInHp : failFile ∈ hp.files := by
    have hm : failFile ∈ hp.files.filter (fun f => f.dir == psAutosaveDir) := by rw [hMatchSplit]; simp
    exact (List.mem_filter.mp hm).1
  have hFailNeDir : (psAutosaveDir == failFile.path) = false :=
    beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile failFile hFailInHp))
  have hFailPredS3 : psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks failFile = true := by
    have hPL : hpS3.pathLinks = (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks := by
      simp [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet]
    unfold psMatchDeletePred
    rw [hPL, List.find?_cons]
    simp only [hFailNeDir, Bool.false_and]
    have hRel := ps_relativeOf_eq_link_of_mem hWf hFailInHp
    unfold psShouldDeleteFile at hFailDel
    rcases Bool.and_eq_true _ _ |>.mp hFailDel with ⟨hDirCont, hOld⟩
    rcases Bool.and_eq_true _ _ |>.mp hDirCont with ⟨_, hNotCont⟩
    rw [hRel] at hNotCont
    simp only [refPaths, hNotCont, hOld, Bool.and_self]
  have hS3In : ∀ f ∈ pfx ++ failFile :: sfx, hpS3.findFile? f.path = some f := by
    intro f hf
    have hfHp : f ∈ hp.files := by
      have hm : f ∈ hp.files.filter (fun x => x.dir == psAutosaveDir) := by rw [hMatchSplit]; exact hf
      exact (List.mem_filter.mp hm).1
    simpa [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.findFile?, DataHeap.recordPathLink,
      DataHeap.setIter, DataHeap.setList, DataHeap.setSet] using ps_find?_of_mem_nodup hWf.filePathsUnique hfHp
  obtain ⟨fLoop, hF94Eq⟩ : ∃ fLoop, f94 = fLoop + 58 := ⟨f94 - 58, by simp at hMatchLen; omega⟩
  rcases pf_prune2_withHandlers_loop2_ioException h hh refPaths hp.clockNowMs maxAge
      failFile.path msg sid iid1 repoAddr fnAddr hNeAddr pfx failFile sfx fLoop
      (by simp at hMatchLen; omega)
      (setLocal locs94_2 10 (.ext (.iterRef iid1))) jhM1 hpS3 fnFields1
      (by simp [locs94_2, locs94_1, setLocal, hLe94 0 (by omega), locs64, locsA, hL0_0])
      (by simp [locs94_2, locs94_1, setLocal, hLe94 2 (by omega), locs64, locsA])
      (by simp [locs94_2, locs94_1, setLocal, hLe94 3 (by omega), locs64, locsA])
      (by simp [locs94_2, locs94_1, setLocal])
      (by simp [locs94_2, setLocal])
      (by simp [locs94_2, setLocal])
      (by simp [setLocal])
      (by simp [locs94_2, locs94_1, setLocal, h94_22, locs64, locsA])
      hRepoM1 hFnM1
      (by simpa [hpS3, hpS2, hpS1b, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList] using hLazyS1)
      (by simpa [hpS3, hpS2, hpS1b, DataHeap.getSet, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList] using
        ps_getSet_setSet_self hp94 sid _)
      (by simpa [hpS3, DataHeap.getIter] using ps_getIter_setIter_self hpS2 iid1 _)
      rfl hFailPredS3 hMatchNodup hS3In with
    ⟨endSt, itersEnd, hRunLoop2, _, hHpLoop2⟩
  -- Step 4: Connect PC 94 -> 169 under `runJvmResWithHandlersFast`
  have hMidTo169 :
      Jvm.runJvmResWithHandlersFast h hdls th (fLoop + 58)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 94
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 94)
        ⟨94, [], locs94, jh3, hp94⟩ =
      Jvm.runJvmResWithHandlersFast h hdls th fLoop
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 169
        (CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog.drop 169)
        ⟨169, [], setLocal locs94_2 10 (.ext (.iterRef iid1)), jhM1, hpS3⟩ := by
    have hLidNat : lid1.toUInt32.toNat = lid1 := ps_toUInt32_toNat_of_lt hLid
    have hCastL := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat (cls := "java/util/List") hArr3
    have hCastI := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat (cls := "java/lang/Iterable") hArr3
    have hCastC := ps_evalCheckCast_heapRef hh.toPsBaseHookCompat (cls := "kotlin/coroutines/Continuation") hFn3
    have hCastL2 := ps_evalCheckCast_ext hh.toPsBaseHookCompat jhM1 "java/util/List" (.listRef lid2) (.ext (.listRef lid2)) rfl
    have hCastI2 := ps_evalCheckCast_ext hh.toPsBaseHookCompat jhM1 "java/lang/Iterable" (.listRef lid2) (.ext (.listRef lid2)) rfl
    have hCastCol2 := ps_evalCheckCast_ext hh.toPsBaseHookCompat jhM1 "java/util/Collection" (.listRef lid2) (.ext (.listRef lid2)) rfl
    have hInstCol2 : Jvm.evalInstanceOf? h jhM1 "java/util/Collection" (.ext (.listRef lid2)) = some true := by
      unfold Jvm.evalInstanceOf? Jvm.evalInstanceOf; rw [hh.checkInstanceOf_eq]; rfl
    have hToSet : Jvm.stepInvokeStaticGeneric h ⟨99, [.heapRef arrAddr], locs94, jh3, hp94⟩
        "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" =
        .inl (some ⟨100, [.ext (.setRef sid)], locs94, jh3, hpS1⟩) := by
      have hRead : jh3.readField? (.heapRef arrAddr) "listId" = some (.i32 lid1.toUInt32) := by
        rw [ps_readField?_of_get? hArr3]; rfl
      have hExtNone : Jvm.extractListArray? jh3 arrAddr = none := by simp [Jvm.extractListArray?, hArr3]
      unfold Jvm.stepInvokeStaticGeneric; simp only [hExtNone]
      have hEq : h.stepInvokeStatic ⟨99, [.heapRef arrAddr], locs94, jh3, hp94⟩
          "kotlin/collections/CollectionsKt" "toSet" "(Ljava/lang/Iterable;)Ljava/util/Set;" =
        (let elems := match getCollectionId? jh3 (.heapRef arrAddr) with | some lid => hp94.getList lid | none => []
          let sid0 := hp94.nextSetId; let hp' := { hp94.setSet sid0 elems with nextSetId := sid0 + 1 }
          Sum.inl (some (Jvm.JvmState.mk 100 [.ext (.setRef sid0)] locs94 jh3 hp'))) := rfl
      rw [hEq]
      have hCid : getCollectionId? jh3 (.heapRef arrAddr) = some lid1 := by simp [getCollectionId?, hRead, hLidNat]
      rw [hCid]; dsimp only
      have hL94 : hp94.getList lid1 = refPaths.map Jvm.JvmVal.str := by simpa [refPaths, psAutosavedRelPaths, autos] using hList94
      rw [hL94]
    have hListOrNull : Jvm.stepInvokeInterfaceGeneric h
        ⟨124, [.heapRef fnAddr, .ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs94_1, jhM1, hpS1b⟩
        "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "listOrNull"
        "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        .inl (some ⟨125, [.ext (.listRef lid2)], locs94_1, jhM1, hpS2⟩) := by
      have hEq : Jvm.stepInvokeInterfaceGeneric h
          ⟨124, [.heapRef fnAddr, .ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs94_1, jhM1, hpS1b⟩
          "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "listOrNull"
          "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
        dataStepInvokeInterface
          ⟨124, [.heapRef fnAddr, .ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs94_1, jhM1, hpS1b⟩
          "com/alexvanyo/composelife/filesystem/AsyncFileSystem" "listOrNull"
          "(Lokio/Path;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" := rfl
      rw [hEq]
      have hF1b : hpS1b.files = hp.files := by
        simpa [hpS1b, hpS1, DataHeap.recordPathLink, DataHeap.setSet] using hFiles94
      simp [dataStepInvokeInterface, hpS2, lid2, hF1b, hMatchSplit]
    have hAcmp127 : Jvm.evalBranchTarget h 127 (.if_acmpne 141) [.ext .coroutineSuspended, .ext (.listRef lid2), .ext (.listRef lid2)] =
        some (true, 141, [.ext (.listRef lid2)]) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; simp [Jvm.JvmVal.refEq?, hh.beqRefExt_eq, beqRefDataExt]
    have hIsEmpty : Jvm.stepInvokeInterfaceGeneric h ⟨162, [.ext (.listRef lid2)], locs94_2, jhM1, hpS2⟩
        "java/util/Collection" "isEmpty" "()Z" = .inl (some ⟨163, [.i32 0], locs94_2, jhM1, hpS2⟩) := by
      have hGet2 : hpS2.getList lid2 = (pfx ++ failFile :: sfx).map (fun f => .ext (DataExt.okioPath f.path)) := by
        simpa [hpS2, DataHeap.getList] using ps_getList_setList_self hpS1b lid2 ((pfx ++ failFile :: sfx).map (fun f => .ext (DataExt.okioPath f.path)))
      have hNE : ((pfx ++ failFile :: sfx).map (fun f => Jvm.JvmVal.ext (DataExt.okioPath f.path))).isEmpty = false := by
        cases pfx <;> rfl
      simpa [hNE] using ps_invokeInterface_list_isEmpty hh.toPsBaseHookCompat hGet2
    have hIter2 : Jvm.stepInvokeInterfaceGeneric h ⟨167, [.ext (.listRef lid2)], locs94_2, jhM1, hpS2⟩
        "java/lang/Iterable" "iterator" "()Ljava/util/Iterator;" = .inl (some ⟨168, [.ext (.iterRef iid1)], locs94_2, jhM1, hpS3⟩) :=
      ps_invokeInterface_list_iterator hh.toPsBaseHookCompat (ps_getList_setList_self hpS1b lid2 _)
    have hGf3 : ∀ pc fname desc v stk locsX,
        ((fnFields64.find? (fun p => p.1 == fname)).map Prod.snd = some v) →
        Jvm.stepInstr h (.getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, .heapRef fnAddr :: stk, locsX, jh3, hpS1⟩ =
        .inl (some ⟨pc + 1, v :: stk, locsX, jh3, hpS1⟩) := by
      intro pc fname desc v stk locsX hv; unfold Jvm.stepInstr; dsimp only; rw [hFn3]; dsimp only; rw [hSub]; simp [hv]
    have hGfM1 : ∀ pc fname desc v stk locsX,
        ((fnFields1.find? (fun p => p.1 == fname)).map Prod.snd = some v) →
        Jvm.stepInstr h (.getfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, .heapRef fnAddr :: stk, locsX, jhM1, hpS2⟩ =
        .inl (some ⟨pc + 1, v :: stk, locsX, jhM1, hpS2⟩) := by
      intro pc fname desc v stk locsX hv; unfold Jvm.stepInstr; dsimp only; rw [hFnM1]; dsimp only; rw [hSub]; simp [hv]
    have hPut3Init : ∀ pc fname desc v stk,
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, v :: .heapRef fnAddr :: stk, locs94_1, jh3, hpS1b⟩ =
        .inl (some ⟨pc + 1, stk, locs94_1, jh3.set fnAddr (.instance clsPrune2 ((fname, v) :: fnFields64.filter (fun p => p.1 != fname))), hpS1b⟩) := by
      intro pc fname desc v stk hvn; exact Jvm.stepInstr_putfield_instance h hFn3 hSub hvn
    have hPut3 : ∀ pc fname desc v stk fields,
        Jvm.narrowForFieldDesc desc v = v →
        Jvm.stepInstr h (.putfield "com/alexvanyo/composelife/data/CellStateRepositoryImpl$pruneUnusedAutosavedCellStates$2" fname desc) ⟨pc, v :: .heapRef fnAddr :: stk, locs94_1, jh3.set fnAddr (.instance clsPrune2 fields), hpS1b⟩ =
        .inl (some ⟨pc + 1, stk, locs94_1, jh3.set fnAddr (.instance clsPrune2 ((fname, v) :: fields.filter (fun p => p.1 != fname))), hpS1b⟩) := by
      intro pc fname desc v stk fields hvn
      have hg : (jh3.set fnAddr (.instance clsPrune2 fields)).get? fnAddr = some (.instance clsPrune2 fields) :=
        Jvm.jvmHeap_get?_set_self hFn3
      rw [Jvm.stepInstr_putfield_instance h hg hSub hvn, ps_jvmHeap_set_set]
    have hIfEqF159 : Jvm.evalBranchTarget h 159 (.ifeq 166) [.i32 1] = some (false, 160, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    have hIfEqT163 : Jvm.evalBranchTarget h 163 (.ifeq 166) [.i32 0] = some (true, 166, []) := by
      unfold Jvm.evalBranchTarget Jvm.dispatchBranch; rw [hh.isZero?_eq]; rfl
    have hL94_0 : locs94_1 0 = .heapRef fnAddr := by simp [locs94_1, setLocal, hLe94 0 (by omega), locs64, locsA, hL0_0]
    have hL94_2 : locs94_1 2 = .ext (.coroutineScope 0) := by simp [locs94_1, setLocal, hLe94 2 (by omega), locs64, locsA]
    have hL94_3 : locs94_1 3 = .ext (.instant hp.clockNowMs) := by simp [locs94_1, setLocal, hLe94 3 (by omega), locs64, locsA]
    have hL94_4 : locs94_1 4 = .ext (.setRef sid) := by simp [locs94_1, setLocal]
    have hL94_22 : locs94_1 22 = .ext .coroutineSuspended := by simp [locs94_1, setLocal, h94_22, locs64, locsA]
    have hPathDiv :
        Jvm.stepInstr h (.invokevirtual "okio/Path" "resolve" "(Ljava/lang/String;)Lokio/Path;")
          ⟨109, [.str "AutosavedCellStates", .ext (.okioPath psBasePath), .ext (.fileSystem 0)],
            locs94_1, jh3, hpS1⟩ =
        .inl (some ⟨110, [.ext (.okioPath psAutosaveDir), .ext (.fileSystem 0)], locs94_1, jh3, hpS1b⟩) := rfl
    conv => lhs; rw [ps_prune2_drop94]
    rw [pf_hstep_pure rfl,
      pf_hstep_pure rfl, hLe94 8 (by omega), show locs64 8 = .heapRef arrAddr by simp [locs64, setLocal],
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastL]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastI]) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hToSet) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      show setLocal locs94 4 (.ext (.setRef sid)) = locs94_1 from rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_normal trivial rfl rfl (hGf3 _ _ _ _ _ _ rfl) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetFileSystem hh hRepo3) rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_normal trivial rfl rfl (hGf3 _ _ _ _ _ _ rfl) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact ps_invokeStatic_accessGetPersistedDataPath hh hRepo3 hLazyS1) rfl,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl hPathDiv rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastC]) rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_pure rfl, hL94_2,
      pf_hstep_normal trivial rfl rfl (hPut3Init _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_pure rfl, hL94_3,
      pf_hstep_normal trivial rfl rfl (hPut3 _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_pure rfl, hL94_4,
      pf_hstep_normal trivial rfl rfl (hPut3 _ _ _ _ _ _ (hNarrowObj _)) rfl,
      pf_hstep_pure rfl, hL94_0,
      pf_hstep_pure rfl,
      pf_hstep_normal trivial rfl rfl (hPut3 _ _ _ _ _ _ (hNarrowI _)) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hListOrNull) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, hL94_22,
      pf_hstep_branch_taken rfl hAcmp127,
      ps_prune2_drop141,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastL2]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_branch_taken rfl rfl,
      ps_prune2_drop146,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastI2]) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), hL94_0,
      pf_hstep_normal trivial rfl rfl (hGfM1 _ _ _ _ _ _ rfl) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl, ps_setLocal_ne _ _ _ _ (by decide), ps_setLocal_ne _ _ _ _ (by decide), hL94_0,
      pf_hstep_normal trivial rfl rfl (hGfM1 _ _ _ _ _ _ rfl) rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      pf_hstep_pure rfl,
      show setLocal (setLocal (setLocal (setLocal locs94_1 5 (.ext (.listRef lid2)))
        6 (.heapRef repoAddr)) 7 (.i64 maxAge)) 9 (.i32 0) = locs94_2 from rfl,
      pf_hstep_pure rfl, show locs94_2 5 = .ext (.listRef lid2) by simp [locs94_2, setLocal],
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hInstCol2]) rfl,
      show (if true = true then (1 : UInt32) else 0) = 1 from rfl,
      pf_hstep_branch_fallthrough rfl hIfEqF159,
      pf_hstep_pure rfl, show locs94_2 5 = .ext (.listRef lid2) by simp [locs94_2, setLocal],
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; dsimp only; rw [hCastCol2]) rfl,
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hIsEmpty) rfl,
      pf_hstep_branch_taken rfl hIfEqT163,
      ps_prune2_drop166,
      pf_hstep_pure rfl, show locs94_2 5 = .ext (.listRef lid2) by simp [locs94_2, setLocal],
      pf_hstep_normal trivial rfl rfl (by unfold Jvm.stepInstr; exact hIter2) rfl,
      pf_hstep_pure rfl]
  have hRunFast :
      Jvm.runJvmResWithHandlersFast h hdls th fuel
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog 0
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh) =
      some (.returned (.boxedBool false), endSt) := by
    have hFuel55 : fuel = (fuel - 55) + 55 := by omega
    rw [hFuel55]
    change Jvm.runJvmResWithHandlersFast h hdls th ((fuel - 55) + 55) _ 0 _ ⟨0, [], locs0, jh, hp⟩ = _
    rw [hEntry64, hRunLoop1, hF94Eq, hMidTo169, hRunLoop2]
  have hRunReal := Jvm.runJvmResWithHandlers_of_fast0 h hdls th fuel
    CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
    (initDataJvmState [(0, .heapRef fnAddr), (1, .ext .unit)] hp jh)
    (.returned (.boxedBool false), endSt) rfl hRunFast
  -- Step 5: Characterize `endSt.heap.files` cleanly via `ps_pruneStepFiles_general`
  have hPL : hpS3.pathLinks = (psAutosaveDir, psBasePath, "AutosavedCellStates") :: hp.pathLinks := by
    simp [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet]
  have hFilesS3 : hpS3.files = hp.files := by
    simpa [hpS3, hpS2, hpS1b, hpS1, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet] using hFiles94
  have hDelPred : ∀ x ∈ hp.files,
      (pfx.any (fun r => psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks r && (x.path == r.path))) = true →
      psShouldDeleteFile hp maxAge x = true := by
    intro x hx hAny
    rcases List.any_eq_true.mp hAny with ⟨r, hrPfx, hrCond⟩
    rcases Bool.and_eq_true _ _ |>.mp hrCond with ⟨hrPred, hPathEq⟩
    have hrMatch : r ∈ hp.files.filter (fun g => g.dir == psAutosaveDir) := by
      rw [hMatchSplit]; exact List.mem_append_left _ hrPfx
    rcases List.mem_filter.mp hrMatch with ⟨hrHp, hrDir⟩
    have hEq : x = r := by
      have hxF := ps_find?_of_mem_nodup hWf.filePathsUnique hx
      have hrF := ps_find?_of_mem_nodup hWf.filePathsUnique hrHp
      rw [eq_of_beq hPathEq] at hxF
      exact Option.some.inj (hxF.symm.trans hrF)
    subst hEq
    have hNeDir : (psAutosaveDir == x.path) = false := beq_false_of_ne (Ne.symm (hWf.autosaveDirNotFile x hx))
    unfold psMatchDeletePred at hrPred
    rw [hPL, List.find?_cons] at hrPred
    simp only [hNeDir, Bool.false_and] at hrPred
    unfold psShouldDeleteFile
    rw [ps_relativeOf_eq_link_of_mem hWf hx]
    simp only [hrDir, Bool.true_and]
    exact hrPred
  have hEndFiles : endSt.heap.files =
      hp.files.filter (fun x => !(pfx.any (fun r =>
        psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks r && (x.path == r.path)))) := by
    rw [hHpLoop2]; dsimp only; rw [ps_pruneStepFiles_general, hFilesS3]
  have hEndDb : endSt.heap.dbCellStates = hp.dbCellStates := by
    rw [hHpLoop2]; simp [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet]
  have hEndDelIds : endSt.heap.deletedCellStateIds = hp.deletedCellStateIds := by
    rw [hHpLoop2]; simp [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet]
  have hEndLog : endSt.heap.logCount = hp.logCount + 1 := by
    rw [hHpLoop2]; simp [hpS3, hpS2, hpS1b, hpS1, hp94, hp3, DataHeap.recordPathLink, DataHeap.setIter, DataHeap.setList, DataHeap.setSet]
  -- Helper: any file not satisfying `psShouldDeleteFile hp maxAge` is preserved in `endSt.heap.files`
  have hKeepOfNotDel : ∀ f ∈ hp.files, psShouldDeleteFile hp maxAge f = false →
      Bool.not (pfx.any (fun r => psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks r && (f.path == r.path))) = true := by
    intro f hf hNotDel
    cases hA : pfx.any (fun r => psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks r && (f.path == r.path)) with
    | false => rfl
    | true =>
      have hDelT := hDelPred f hf hA
      rw [hNotDel] at hDelT; cases hDelT
  have hFindPreserved : ∀ entry ∈ hp.dbCellStates, ∀ relPath,
      entry.2.serializedCellStateFile = some relPath →
      endSt.heap.findFile? (resolvePathStr psBasePath relPath) = hp.findFile? (resolvePathStr psBasePath relPath) := by
    intro entry hRow relPath hCol
    unfold DataHeap.findFile?; rw [hEndFiles]
    cases hFind : hp.files.find? (fun x => x.path == resolvePathStr psBasePath relPath) with
    | none =>
      cases hFind' : (hp.files.filter _).find? (fun x => x.path == resolvePathStr psBasePath relPath) with
      | none => rfl
      | some g =>
        have hgMem := (List.mem_filter.mp (List.mem_of_find?_eq_some hFind')).1
        have hgPath : g.path = resolvePathStr psBasePath relPath := eq_of_beq (by simpa using List.find?_some hFind')
        have hEx := ps_find?_of_mem_nodup hWf.filePathsUnique hgMem
        rw [hgPath, hFind] at hEx; cases hEx
    | some f =>
      have hfMem := List.mem_of_find?_eq_some hFind
      have hfPath : f.path = resolvePathStr psBasePath relPath := eq_of_beq (by simpa using List.find?_some hFind)
      have hNotDel := ps_not_shouldDelete_of_referenced_db_row hWf maxAge hRow hCol hfMem hfPath
      exact ps_findFile?_filter_preserved hWf.filePathsUnique hFind (hKeepOfNotDel f hfMem hNotDel)
  refine ⟨endSt, hRunReal, hEndLog, hEndDb, hEndDelIds, ?_, ?_, ?_, ?_⟩
  · -- `failFile ∈ endSt.heap.files` (delete threw before deleting `failFile`, and `failFile ∉ pfx`!)
    rw [hEndFiles]
    refine List.mem_filter.mpr ⟨hFailInHp, ?_⟩
    cases hA : pfx.any (fun r => psMatchDeletePred refPaths hp.clockNowMs maxAge hpS3.pathLinks r && (failFile.path == r.path)) with
    | false => rfl
    | true =>
      exfalso
      rcases List.any_eq_true.mp hA with ⟨r, hrPfx, hrCond⟩
      have hPathEq : failFile.path = r.path := eq_of_beq (Bool.and_eq_true _ _ |>.mp hrCond).2
      have hNodupApp := hMatchNodup
      rw [List.map_append, List.map_cons, List.nodup_append] at hNodupApp
      exact hNodupApp.2.2 r.path (List.mem_map.mpr ⟨r, hrPfx, rfl⟩) failFile.path (List.mem_cons_self ..) hPathEq.symm
  · -- `NoDanglingFilePaths endSt.heap`
    intro entry hRow relPath hCol
    rw [hEndDb] at hRow
    rcases List.mem_map.mp (hNoDang entry hRow relPath hCol) with ⟨f, hfMem, hfPath⟩
    have hNotDel := ps_not_shouldDelete_of_referenced_db_row hWf maxAge hRow hCol hfMem hfPath
    unfold psExistingFiles; rw [hEndFiles]
    exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hfMem, hKeepOfNotDel f hfMem hNotDel⟩, hfPath⟩
  · -- `MostRecentAutosaveRetained hp endSt.heap`
    refine ⟨by simp [psMostRecentAutosaved, DataHeap.mostRecentAutosaved?, hEndDb],
      fun rid row relPath hRecent hCol =>
        hFindPreserved (rid, row) (List.mem_filter.mp (ps_mem_of_maxByCellStateId?_eq_some hRecent)).1 relPath hCol⟩
  · -- `PatternCollectionEntriesRetained hp endSt.heap`
    exact ⟨by simp [psPatternCollectionRows, hEndDb],
      fun entry hRow _ => ⟨by rw [hEndDb]; exact hRow, fun relPath hCol => hFindPreserved entry hRow relPath hCol⟩⟩

/-! ### Section G: Concrete Non-Vacuity Witnesses (Instantiating Sections E & F) -/

private theorem pf_witness_resolvePath_eq {rp expected : String}
    (hPath : "/data/" ++ expected = resolvePathStr psBasePath rp) :
    rp = expected := by
  unfold resolvePathStr psBasePath at hPath
  by_cases h0 : rp = ""
  · subst h0
    have hL := congrArg String.toList hPath
    simp at hL
  · have h0' : (rp == "") = false := beq_false_of_ne h0
    have hB : ("/data" == "" || "/data" == "/") = false := by decide
    simp only [hB, h0', Bool.false_eq_true, ↓reduceIte] at hPath
    have hL := congrArg String.toList hPath
    have hPfx : ("/data" ++ "/" ++ rp).toList = "/data/".toList ++ rp.toList := by simp
    have hRhs : ("/data/" ++ expected).toList = "/data/".toList ++ expected.toList := by simp
    rw [hPfx, hRhs] at hL
    exact String.ext (List.append_cancel_left hL.symm)

def pfWitnessGliderFile : HeapFileRec :=
  { path := "/data/PatternCollections/glider.rle", lines := ["bo$2bo$3o!"],
    dir := "/data/PatternCollections", relPath := "PatternCollections/glider.rle",
    lastModMs? := some 100 }

def pfWitnessActiveFile : HeapFileRec :=
  { path := "/data/AutosavedCellStates/active.rle", lines := ["3o!"],
    dir := "/data/AutosavedCellStates", relPath := "AutosavedCellStates/active.rle",
    lastModMs? := some 4000 }

def pfWitnessStaleFile : HeapFileRec :=
  { path := "/data/AutosavedCellStates/stale.rle", lines := ["old"],
    dir := "/data/AutosavedCellStates", relPath := "AutosavedCellStates/stale.rle",
    lastModMs? := some 500 }

def pfWitnessFutureFile : HeapFileRec :=
  { path := "/data/AutosavedCellStates/future.rle", lines := ["future"],
    dir := "/data/AutosavedCellStates", relPath := "AutosavedCellStates/future.rle",
    lastModMs? := some 9000 }

def pfWitnessHeap : DataHeap := {
  nextCellStateId := 100
  nextDbCellStateRef := 2
  dbCellStates := [
    (0, { id := 10, name := some "Glider", description := some "Classic",
          formatExtension := some "rle", serializedCellState := none,
          serializedCellStateFile := some "PatternCollections/glider.rle",
          generation := 0, wasAutosaved := false, patternCollectionId := some 7 }),
    (1, { id := 20, name := some "Autosave", description := none,
          formatExtension := some "rle", serializedCellState := none,
          serializedCellStateFile := some "AutosavedCellStates/active.rle",
          generation := 5, wasAutosaved := true, patternCollectionId := none })]
  files := [pfWitnessGliderFile, pfWitnessActiveFile, pfWitnessStaleFile, pfWitnessFutureFile]
  lazyValues := [(0, .ext (.okioPath "/data"))]
  clockNowMs := 5000
  nextUuid := 1
}

private theorem pf_witness_wf : PsHeapWellFormed pfWitnessHeap := {
  persistedPath := rfl
  dbKeysUnique := by decide
  dbKeysBound := fun e he => by
    simp [pfWitnessHeap] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  dbIdsUnique := by decide
  dbIdsBound := fun e he => by
    simp [pfWitnessHeap] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  filePathsUnique := by decide
  autosaveDirNotFile := fun f hf => by
    simp [pfWitnessHeap] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> decide
  pathLinksConsistent := fun f hf rp hPath => by
    simp [pfWitnessHeap] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · have hRp := pf_witness_resolvePath_eq (expected := "PatternCollections/glider.rle") hPath
      subst hRp; rfl
    · have hRp := pf_witness_resolvePath_eq (expected := "AutosavedCellStates/active.rle") hPath
      subst hRp; rfl
    · have hRp := pf_witness_resolvePath_eq (expected := "AutosavedCellStates/stale.rle") hPath
      subst hRp; rfl
    · have hRp := pf_witness_resolvePath_eq (expected := "AutosavedCellStates/future.rle") hPath
      subst hRp; rfl
  nonAutosavedOutsideAutosaveDir := fun e he hAuto rp hCol => by
    simp [pfWitnessHeap] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [Option.some.injEq] at hCol; subst hCol
      refine ⟨by decide, fun f hf hPath => ?_⟩
      simp [pfWitnessHeap] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · decide
      · exfalso; revert hPath; decide
      · exfalso; revert hPath; decide
      · exfalso; revert hPath; decide
    · cases hAuto
}

private theorem pf_witness_noDang : NoDanglingFilePaths pfWitnessHeap := fun e he rp hCol => by
  simp [pfWitnessHeap] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Option.some.injEq] at hCol; subst hCol; decide
  · simp only [Option.some.injEq] at hCol; subst hCol; decide

/-- Concrete non-vacuity witness instantiating `pruneUnusedCellStates_preserves_invariants`
(Section E) on a non-trivial state containing:
- a pattern-collection row (`id = 10`, `patternCollectionId = some 7`, `PatternCollections/glider.rle`),
- an active autosaved row (`id = 20`, `AutosavedCellStates/active.rle`),
- a stale unreferenced orphan autosave file (`AutosavedCellStates/stale.rle`, mtime 500 < clockNow 5000), and
- an unreferenced future-dated autosave file (`AutosavedCellStates/future.rle`, mtime 9000 > clockNow 5000).
Confirms all preconditions are satisfiable and that public `CellStateRepositoryImpl.pruneUnusedCellStates`
returns `true` while preserving `NoDanglingFilePaths`, `NoOrphanAutosaveFiles 0`,
`MostRecentAutosaveRetained`, `PatternCollectionEntriesRetained`, and retaining `future.rle`. -/
theorem concrete_pruneUnusedCellStates_witness :
    ∃ endSt,
      Jvm.runJvmResFast (psRepoHooks 350 260 200 260 1500) 30
        CellStateRepositoryImpl_pruneUnusedCellStates_prog 0
        CellStateRepositoryImpl_pruneUnusedCellStates_prog
        (initDataJvmState [(0, .heapRef 0), (1, .ext (.continuation 0))]
          pfWitnessHeap mkCellStateRepoJvmHeap) =
        some (.boxedBool true, endSt) ∧
      NoDanglingFilePaths endSt.heap ∧
      NoOrphanAutosaveFiles 0 endSt.heap ∧
      MostRecentAutosaveRetained pfWitnessHeap endSt.heap ∧
      PatternCollectionEntriesRetained pfWitnessHeap endSt.heap ∧
      pfWitnessFutureFile ∈ endSt.heap.files ∧
      endSt.heap.findFile? pfWitnessFutureFile.path = some pfWitnessFutureFile := by
  have hRepo : PsRepoOnJvmHeap mkCellStateRepoJvmHeap 0 := ⟨rfl, rfl⟩
  rcases pruneUnusedCellStates_preserves_invariants
      (wf := 350) (rf := 260) (af := 200) (cf := 260) (pf := 1500)
      hRepo pf_witness_wf pf_witness_noDang (by decide) (by decide) with
    ⟨endSt, hRun, _, _, hNoDang, hNoOrph, hMostRec, hPcRet, hFut⟩
  have hFutKeep := hFut (by decide) pfWitnessFutureFile (by simp [pfWitnessHeap]) 9000 rfl (by decide) (by decide)
  exact ⟨endSt, hRun, hNoDang, hNoOrph, hMostRec, hPcRet, hFutKeep.1, hFutKeep.2⟩

/-- Concrete non-vacuity witness instantiating
`pruneUnusedAutosavedCellStates_ioException_returns_false_and_preserves_invariants` (Section F)
on the same non-trivial state (`pfx = [active.rle]`, `failFile = stale.rle`, `sfx = [future.rle]`,
`maxAge = 1000`, `msg = "disk full"`, `fuel = 1500`), where `AsyncFileSystem.delete$default` throws
`IOException("disk full")` on `stale.rle`. Confirms all preconditions are satisfiable and that
`Jvm.runJvmResWithHandlers` catches the exception via the real lifted handler table, returns
`some (.returned (.boxedBool false), endSt)` with `logCount = 1`, leaves `stale.rle` on disk and
DB tables intact, and preserves `NoDanglingFilePaths`, `MostRecentAutosaveRetained`, and
`PatternCollectionEntriesRetained`. -/
theorem concrete_pruneUnusedAutosavedCellStates_ioException_witness :
    let jh0 : Jvm.JvmHeap DataExt :=
      (mkCellStateRepoJvmHeap.alloc (.instance clsPrune2
        [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef 0),
         ("$maxAge", .i64 1000), ("label", .i32 0)])).2
    ∃ endSt,
      Jvm.runJvmResWithHandlers (psMidHooks 350 260)
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_handlers
        (psDeleteIOExceptionThrowHook pfWitnessStaleFile.path "disk full")
        1500
        CellStateRepositoryImpl_pruneUnusedAutosavedCellStates_2_invokeSuspend_prog
        (initDataJvmState [(0, .heapRef 1), (1, .ext .unit)] pfWitnessHeap jh0) =
        some (.returned (.boxedBool false), endSt) ∧
      endSt.heap.logCount = 1 ∧
      endSt.heap.dbCellStates = pfWitnessHeap.dbCellStates ∧
      endSt.heap.deletedCellStateIds = pfWitnessHeap.deletedCellStateIds ∧
      pfWitnessStaleFile ∈ endSt.heap.files ∧
      NoDanglingFilePaths endSt.heap ∧
      MostRecentAutosaveRetained pfWitnessHeap endSt.heap ∧
      PatternCollectionEntriesRetained pfWitnessHeap endSt.heap := by
  let jh0 : Jvm.JvmHeap DataExt :=
    (mkCellStateRepoJvmHeap.alloc (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef 0),
       ("$maxAge", .i64 1000), ("label", .i32 0)])).2
  have hRepo : PsRepoOnJvmHeap jh0 0 := ⟨rfl, rfl⟩
  have hFn : jh0.get? 1 = some (.instance clsPrune2
      [("L$0", .ext (.coroutineScope 0)), ("this$0", .heapRef 0),
       ("$maxAge", .i64 1000), ("label", .i32 0)]) := rfl
  exact pruneUnusedAutosavedCellStates_ioException_returns_false_and_preserves_invariants
    (wf := 350) (rf := 260) (repoAddr := 0) (fnAddr := 1) (fuel := 1500)
    (maxAge := 1000) (msg := "disk full")
    (pfx := [pfWitnessActiveFile]) (failFile := pfWitnessStaleFile) (sfx := [pfWitnessFutureFile])
    (by decide) hRepo hFn pf_witness_wf pf_witness_noDang rfl (by decide) (by decide) (by decide)

end Data.KotlinJvmVerification

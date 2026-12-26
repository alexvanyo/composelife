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

import proofs.KotlinJvmEquiv.BackstackHooks

namespace Navigation.KotlinJvmVerification

open Navigation.KotlinJvmBytecode
open Navigation.KotlinModel
open Jvm (setLocal)

set_option maxRecDepth 4000

/-! ### Part 1: `BackstackEntry$iterator$1` (5 lifted methods, inductive over arbitrary chains) -/

/-- `IsEntryChain h cur chain` states that starting from `cur` (either `.null` or `.heapRef a`)
and following `BackstackEntry.previous` fields on heap `h` produces the exact finite list `chain`
of `.heapRef` entry addresses. -/
inductive IsEntryChain (h : Jvm.JvmHeap BsExt) : BsVal → List BsVal → Prop where
  | nil : IsEntryChain h .null []
  | cons (addr : Nat) (prev : BsVal) (rest : List BsVal)
      (hprev : bsHeapGetField? h addr entryCls "previous" = some prev)
      (hrest : IsEntryChain h prev rest) :
      IsEntryChain h (.heapRef addr) (.heapRef addr :: rest)

theorem isEntryChain_of_heap_agree {h h' : Jvm.JvmHeap BsExt} {cur : BsVal} {chain : List BsVal}
    (hc : IsEntryChain h cur chain)
    (hagree : ∀ a, bsHeapGetField? h a entryCls "previous" ≠ none →
      bsHeapGetField? h' a entryCls "previous" = bsHeapGetField? h a entryCls "previous") :
    IsEntryChain h' cur chain := by
  induction hc with
  | nil => exact .nil
  | cons addr prev rest hprev _ ih =>
    refine .cons addr prev rest ?_ ih
    rw [hagree addr (by simp [hprev]), hprev]

theorem backstackEntry_iterator_1_init_equiv (entryVal contVal : BsVal) :
    let (selfAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance iterCls [("label", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes bsHooks 15 BackstackEntry_iterator_1_init_prog
        (initBsSt [(0, .heapRef selfAddr), (1, entryVal), (2, contVal)] h0) =
        some (.unit, endSt) ∧
      bsHeapGetField? endSt.jvmHeap selfAddr iterCls "this$0" = some entryVal ∧
      bsHeapGetField? endSt.jvmHeap selfAddr iterCls "label" = some (.i32 0) :=
  ⟨_, rfl, rfl, rfl⟩

theorem backstackEntry_iterator_1_create_equiv (entryVal scopeVal contVal : BsVal) :
    let (selfAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc
      (.instance iterCls [("this$0", entryVal), ("label", .i32 0)])
    ∃ freshAddr endSt,
      Jvm.runJvmRes bsHooks 20 BackstackEntry_iterator_1_create_prog
        (initBsSt [(0, .heapRef selfAddr), (1, scopeVal), (2, contVal)] h0) =
        some (.heapRef freshAddr, endSt) ∧
      bsHeapGetField? endSt.jvmHeap freshAddr iterCls "L$0" = some scopeVal ∧
      bsHeapGetField? endSt.jvmHeap freshAddr iterCls "this$0" = some entryVal ∧
      bsHeapGetField? endSt.jvmHeap freshAddr iterCls "label" = some (.i32 0) :=
  ⟨1, _, rfl, rfl, rfl, rfl⟩

private theorem runJvmRes_step_at {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (st nextSt : Jvm.JvmState Ext Heap) (instr : Jvm.JvmInstr)
    (hinstr : prog[st.pc]? = some instr) (hnb : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some nextSt)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog nextSt := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hinstr hnb, hstep]

private theorem runJvmRes_ret_at {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (st : Jvm.JvmState Ext Heap) (instr : Jvm.JvmInstr) (v : Jvm.JvmVal Ext)
    (hinstr : prog[st.pc]? = some instr) (hnb : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hinstr hnb, hstep]

private theorem runJvmRes_ifnull_null {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc target : Nat) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hinstr : prog[pc]? = some (.ifnull target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .null :: stk, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes]; simp only [hinstr, Jvm.JvmVal.isNull, ↓reduceIte]

private theorem runJvmRes_ifnull_heapRef {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc target addr : Nat) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hinstr : prog[pc]? = some (.ifnull target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨pc + 1, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes]; simp only [hinstr, Jvm.JvmVal.isNull, Bool.false_eq_true, ↓reduceIte]

private theorem runJvmRes_if_acmpne_false {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc target : Nat) (a b : Jvm.JvmVal Ext) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hinstr : prog[pc]? = some (.if_acmpne target))
    (href : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some false) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: stk, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes]; simp only [hinstr, href]

private theorem runJvmRes_goto_at {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc target : Nat) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hinstr : prog[pc]? = some (.goto target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, stk, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmRes]; simp only [hinstr]; rfl

private theorem runJvmRes_tableswitch_zero_at {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    (fuel : Nat) (prog : List Jvm.JvmInstr) (pc t0 dflt : Nat) (ts : List Nat) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap)
    (hinstr : prog[pc]? = some (.tableswitch 0 (t0 :: ts) dflt)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 0 :: stk, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨t0, stk, locs, jh, hp⟩ := by
  have hts : Jvm.tableswitchTarget 0 0 (t0 :: ts) dflt = t0 := by simp [Jvm.tableswitchTarget]
  rw [Jvm.runJvmRes]; simp only [hinstr, Jvm.JvmVal.asI32?, hts]

private theorem iter1_update_field {h : Jvm.JvmHeap BsExt} {selfAddr : Nat}
    {fields : List (String × BsVal)} (field : String) (v : BsVal)
    (hself : h.get? selfAddr = some (.instance iterCls fields)) :
    let fields' := (field, v) :: fields.filter (fun p => p.fst != field)
    let h' := bsSetHeapAt h selfAddr (.instance iterCls fields')
    Jvm.updateInstanceFieldInList bsIsSubtype iterCls field v h.objects.toList selfAddr =
      .updated h'.objects.toList ∧
    h'.get? selfAddr = some (.instance iterCls fields') ∧
    (∀ a, a ≠ selfAddr → h'.get? a = h.get? a) := by
  have hgetEq : ∀ (j : Jvm.JvmHeap BsExt) (k : Nat), j.get? k = j.objects.toList[k]? := fun j k => by
    simp [Jvm.JvmHeap.get?]
  have hlist : h.objects.toList[selfAddr]? = some (.instance iterCls fields) := by
    rw [← hgetEq]; exact hself
  have hlt : selfAddr < h.objects.toList.length := (List.getElem?_eq_some_iff.mp hlist).1
  have hupd : ∀ (objs : List (Jvm.HeapObj BsExt)) (idx : Nat),
      objs[idx]? = some (.instance iterCls fields) →
      Jvm.updateInstanceFieldInList bsIsSubtype iterCls field v objs idx =
        .updated (objs.set idx (.instance iterCls ((field, v) :: fields.filter (fun p => p.fst != field)))) := by
    intro objs
    induction objs with
    | nil => intro idx h0; simp at h0
    | cons o os ih =>
      intro idx h0
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h0
        subst h0
        have hsub : bsIsSubtype iterCls iterCls = true := by decide
        simp [Jvm.updateInstanceFieldInList, hsub]
      | succ k =>
        simp only [List.getElem?_cons_succ] at h0
        simp [Jvm.updateInstanceFieldInList, ih k h0]
  refine ⟨?_, ?_, ?_⟩
  · simpa [bsSetHeapAt] using hupd h.objects.toList selfAddr hlist
  · rw [hgetEq]
    exact List.getElem?_set_self hlt
  · intro a hne
    rw [hgetEq, hgetEq]
    exact List.getElem?_set_ne (Ne.symm hne)

private theorem iter1_get?_ne_entry_prev {h h' : Jvm.JvmHeap BsExt} {selfAddr : Nat}
    {fields : List (String × BsVal)}
    (hself : h.get? selfAddr = some (.instance iterCls fields))
    (hne : ∀ a, a ≠ selfAddr → h'.get? a = h.get? a) :
    ∀ a, bsHeapGetField? h a entryCls "previous" ≠ none →
      bsHeapGetField? h' a entryCls "previous" = bsHeapGetField? h a entryCls "previous" := by
  intro a hneNone
  by_cases ha : a = selfAddr
  · subst ha
    have hmatch : (iterCls == entryCls || bsIsSubtype iterCls entryCls) = false := by decide
    simp [bsHeapGetField?, hself, Jvm.HeapObj.getField?, hmatch] at hneNone
  · simp [bsHeapGetField?, hne a ha]

private theorem iter1_loop_step (hooks : Jvm.JvmHooks BsExt BsHeap)
    (hbeqRef : hooks.beqRefExt = bsBeqRefExt)
    (hsub : hooks.isSubtypeOf = bsIsSubtype)
    (hyield : ∀ st elem cont rest,
      st.stack = cont :: elem :: .ext .seqScope :: rest →
      hooks.stepInvokeVirtual st "kotlin/sequences/SequenceScope" "yield"
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext .unitVal :: rest
        heap := { st.heap with yieldedEntries := st.heap.yieldedEntries ++ [elem] } }))
    (hprevStep : ∀ st addr prev rest,
      st.stack = .heapRef addr :: rest →
      bsHeapGetField? st.jvmHeap addr entryCls "previous" = some prev →
      hooks.stepInvokeVirtual st entryCls "getPrevious"
        "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;" =
      .inl (some { st with pc := st.pc + 1, stack := prev :: rest }))
    (hunitStatic : ∀ st, hooks.resolveStatic st "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" = some (.ext .unitVal))
    (selfAddr : Nat) :
    ∀ (chain : List BsVal) (cur : BsVal) (h : Jvm.JvmHeap BsExt) (fields : List (String × BsVal))
      (locs : Nat → BsVal) (hp : BsHeap) (fuel : Nat),
      10 + 24 * chain.length ≤ fuel →
      locs 0 = .heapRef selfAddr →
      locs 2 = .ext .seqScope →
      locs 3 = cur →
      locs 4 = .ext .coroutineSuspended →
      h.get? selfAddr = some (.instance iterCls fields) →
      h.getStatic? "kotlin/Unit" "INSTANCE" = none →
      IsEntryChain h cur chain →
      ∃ endSt,
        Jvm.runJvmRes hooks fuel BackstackEntry_iterator_1_invokeSuspend_prog
          ⟨14, [], locs, h, hp⟩ = some (.ext .unitVal, endSt) ∧
        endSt.heap = { hp with yieldedEntries := hp.yieldedEntries ++ chain } ∧
        (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = h.get? a) ∧
        endSt.jvmHeap.statics = h.statics := by
  intro chain
  induction chain with
  | nil =>
    intro cur h fields locs hp fuel hf hl0 hl2 hl3 hl4 hself hstat hc
    cases hc with
    | nil =>
      obtain ⟨k, hk⟩ : ∃ k, fuel = k + 4 := ⟨fuel - 4, by simp at hf; omega⟩
      subst hk
      have s14 := runJvmRes_step_at hooks (k + 3) BackstackEntry_iterator_1_invokeSuspend_prog
        ⟨14, [], locs, h, hp⟩ ⟨15, [.null], locs, h, hp⟩ (.aload 3) rfl rfl
        (by dsimp only [Jvm.stepInstr]; rw [hl3])
      have s15 := runJvmRes_ifnull_null hooks (k + 2) BackstackEntry_iterator_1_invokeSuspend_prog
        15 45 [] locs h hp rfl
      have s45 := runJvmRes_step_at hooks (k + 1) BackstackEntry_iterator_1_invokeSuspend_prog
        ⟨45, [], locs, h, hp⟩ ⟨46, [.ext .unitVal], locs, h, hp⟩
        (.getstatic "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;") rfl rfl
        (by dsimp only [Jvm.stepInstr]; rw [hstat, hunitStatic])
      have s46 := runJvmRes_ret_at hooks k BackstackEntry_iterator_1_invokeSuspend_prog
        ⟨46, [.ext .unitVal], locs, h, hp⟩ .areturn (.ext .unitVal) rfl rfl rfl
      exact ⟨⟨46, [.ext .unitVal], locs, h, hp⟩, s14.trans (s15.trans (s45.trans s46)), by simp, fun _ _ => rfl, rfl⟩
  | cons x rest ih =>
    intro cur h fields locs hp fuel hf hl0 hl2 hl3 hl4 hself hstat hc
    cases hc with
    | cons addr prev _ hprev hrest =>
      obtain ⟨k, hk⟩ : ∃ k, fuel = k + 24 := ⟨fuel - 24, by simp at hf; omega⟩
      subst hk
      obtain ⟨hupd1, hself1, hne1⟩ := iter1_update_field "L$0" (.ext .seqScope) hself
      let f1 := ("L$0", .ext .seqScope) :: fields.filter (fun p => p.fst != "L$0")
      let h1 := bsSetHeapAt h selfAddr (.instance iterCls f1)
      obtain ⟨hupd2, hself2, hne2⟩ := iter1_update_field "L$1" (.heapRef addr) hself1
      let f2 := ("L$1", .heapRef addr) :: f1.filter (fun p => p.fst != "L$1")
      let h2 := bsSetHeapAt h1 selfAddr (.instance iterCls f2)
      obtain ⟨hupd3, hself3, hne3⟩ := iter1_update_field "label" (.i32 1) hself2
      let f3 := ("label", .i32 1) :: f2.filter (fun p => p.fst != "label")
      let h3 := bsSetHeapAt h2 selfAddr (.instance iterCls f3)
      have hne13 : ∀ a, a ≠ selfAddr → h3.get? a = h.get? a := fun a hne =>
        (hne3 a hne).trans ((hne2 a hne).trans (hne1 a hne))
      have hstat3 : h3.statics = h.statics := rfl
      have hgetStat3 : h3.getStatic? "kotlin/Unit" "INSTANCE" = none := by
        simpa [Jvm.JvmHeap.getStatic?, hstat3] using hstat
      have hprev3 : bsHeapGetField? h3 addr entryCls "previous" = some prev := by
        have hagree := iter1_get?_ne_entry_prev hself hne13 addr (by simp [hprev])
        rw [hagree, hprev]
      have hrest3 : IsEntryChain h3 prev rest :=
        isEntryChain_of_heap_agree hrest (iter1_get?_ne_entry_prev hself hne13)
      let hp' : BsHeap := { hp with yieldedEntries := hp.yieldedEntries ++ [.heapRef addr] }
      let locs' := setLocal locs 3 prev
      have hcc : Jvm.evalCheckCast hooks h "kotlin/coroutines/Continuation" (.heapRef selfAddr) =
          some (.heapRef selfAddr) := by
        have hmt : bsIsSubtype iterCls "kotlin/coroutines/Continuation" = true := by decide
        simp only [Jvm.evalCheckCast, Jvm.JvmHeap.checkCast, Jvm.JvmHeap.checkInstanceOf,
          hself, Jvm.HeapObj.matchesType, hsub, hmt, Bool.or_true, ↓reduceIte]
      have href : Jvm.JvmVal.refEq? hooks.beqRefExt (.ext .unitVal) (.ext .coroutineSuspended)
          hooks.extDisjointFromHeap = some false := by
        dsimp only [Jvm.JvmVal.refEq?]
        rw [hbeqRef]; rfl
      have hIter :
          Jvm.runJvmRes hooks (k + 24) BackstackEntry_iterator_1_invokeSuspend_prog
            ⟨14, [], locs, h, hp⟩ =
          Jvm.runJvmRes hooks k BackstackEntry_iterator_1_invokeSuspend_prog
            ⟨14, [], locs', h3, hp'⟩ := by
        rw [runJvmRes_step_at hooks (k + 23) _ _ ⟨15, [.heapRef addr], locs, h, hp⟩ (.aload 3) rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hl3])]
        rw [runJvmRes_ifnull_heapRef hooks (k + 22) _ 15 45 addr [] locs h hp rfl]
        rw [runJvmRes_step_at hooks (k + 21) _ _ ⟨17, [.ext .seqScope], locs, h, hp⟩ (.aload 2) rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hl2])]
        rw [runJvmRes_step_at hooks (k + 20) _ _ ⟨18, [.heapRef addr, .ext .seqScope], locs, h, hp⟩ (.aload 3) rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hl3])]
        rw [runJvmRes_step_at hooks (k + 19) _ _ ⟨19, [.heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h, hp⟩
          (.aload 0) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl0])]
        rw [runJvmRes_step_at hooks (k + 18) _ _ ⟨20, [.heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h, hp⟩
          (.checkcast "kotlin/coroutines/Continuation") rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hcc])]
        rw [runJvmRes_step_at hooks (k + 17) _ _
          ⟨21, [.heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h, hp⟩
          (.aload 0) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl0])]
        rw [runJvmRes_step_at hooks (k + 16) _ _
          ⟨22, [.ext .seqScope, .heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h, hp⟩
          (.aload 2) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl2])]
        rw [runJvmRes_step_at hooks (k + 15) _ _
          ⟨23, [.heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h1, hp⟩
          (.putfield iterCls "L$0" "Ljava/lang/Object;") rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hsub, show Jvm.narrowForFieldDesc "Ljava/lang/Object;" (.ext .seqScope : BsVal) = .ext .seqScope from rfl, hupd1]; rfl)]
        rw [runJvmRes_step_at hooks (k + 14) _ _
          ⟨24, [.heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h1, hp⟩
          (.aload 0) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl0])]
        rw [runJvmRes_step_at hooks (k + 13) _ _
          ⟨25, [.heapRef addr, .heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h1, hp⟩
          (.aload 3) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl3])]
        rw [runJvmRes_step_at hooks (k + 12) _ _
          ⟨26, [.heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h2, hp⟩
          (.putfield iterCls "L$1" "Ljava/lang/Object;") rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hsub, show Jvm.narrowForFieldDesc "Ljava/lang/Object;" (.heapRef addr : BsVal) = .heapRef addr from rfl, hupd2]; rfl)]
        rw [runJvmRes_step_at hooks (k + 11) _ _
          ⟨27, [.heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h2, hp⟩
          (.aload 0) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl0])]
        rw [runJvmRes_step_at hooks (k + 10) _ _
          ⟨28, [.i32 1, .heapRef selfAddr, .heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h2, hp⟩
          (.iconst 1) rfl rfl rfl]
        rw [runJvmRes_step_at hooks (k + 9) _ _
          ⟨29, [.heapRef selfAddr, .heapRef addr, .ext .seqScope], locs, h3, hp⟩
          (.putfield iterCls "label" "I") rfl rfl
          (by dsimp only [Jvm.stepInstr]; rw [hsub, show Jvm.narrowForFieldDesc "I" (.i32 1 : BsVal) = .i32 1 from rfl, hupd3]; rfl)]
        rw [runJvmRes_step_at hooks (k + 8) _ _
          ⟨30, [.ext .unitVal], locs, h3, hp'⟩
          (.invokevirtual "kotlin/sequences/SequenceScope" "yield"
            "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") rfl rfl
          (by dsimp only [Jvm.stepInstr]; exact hyield _ (.heapRef addr) (.heapRef selfAddr) [] rfl)]
        rw [runJvmRes_step_at hooks (k + 7) _ _ ⟨31, [.ext .unitVal, .ext .unitVal], locs, h3, hp'⟩ .dup rfl rfl rfl]
        rw [runJvmRes_step_at hooks (k + 6) _ _
          ⟨32, [.ext .coroutineSuspended, .ext .unitVal, .ext .unitVal], locs, h3, hp'⟩
          (.aload 4) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl4])]
        rw [runJvmRes_if_acmpne_false hooks (k + 5) _ 32 40 (.ext .unitVal) (.ext .coroutineSuspended)
          [.ext .unitVal] locs h3 hp' rfl href]
        rw [runJvmRes_step_at hooks (k + 4) _ _ ⟨41, [], locs, h3, hp'⟩ .pop rfl rfl rfl]
        rw [runJvmRes_step_at hooks (k + 3) _ _ ⟨42, [.heapRef addr], locs, h3, hp'⟩
          (.aload 3) rfl rfl (by dsimp only [Jvm.stepInstr]; rw [hl3])]
        rw [runJvmRes_step_at hooks (k + 2) _ _ ⟨43, [prev], locs, h3, hp'⟩
          (.invokevirtual entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;") rfl rfl
          (by dsimp only [Jvm.stepInstr]; exact hprevStep _ addr prev [] rfl hprev3)]
        rw [runJvmRes_step_at hooks (k + 1) _ _ ⟨44, [], locs', h3, hp'⟩ (.astore 3) rfl rfl rfl]
        rw [runJvmRes_goto_at hooks k _ 44 14 [] locs' h3 hp' rfl]
      obtain ⟨endSt, hEnd, hEndHp, hEndNe, hEndStat⟩ :=
        ih prev h3 f3 locs' hp' k (by simp at hf; omega)
          (by simp [locs', setLocal, hl0]) (by simp [locs', setLocal, hl2])
          (by simp [locs', setLocal]) (by simp [locs', setLocal, hl4])
          hself3 hgetStat3 hrest3
      refine ⟨endSt, hIter.trans hEnd, ?_, fun a ha => (hEndNe a ha).trans (hne13 a ha), hEndStat.trans hstat3⟩
      rw [hEndHp]
      simp [hp', List.append_assoc]

private theorem iter1_invokeSuspend_general (hooks : Jvm.JvmHooks BsExt BsHeap)
    (hbeqRef : hooks.beqRefExt = bsBeqRefExt)
    (hsub : hooks.isSubtypeOf = bsIsSubtype)
    (hyield : ∀ st elem cont rest,
      st.stack = cont :: elem :: .ext .seqScope :: rest →
      hooks.stepInvokeVirtual st "kotlin/sequences/SequenceScope" "yield"
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" =
      .inl (some { st with
        pc := st.pc + 1
        stack := .ext .unitVal :: rest
        heap := { st.heap with yieldedEntries := st.heap.yieldedEntries ++ [elem] } }))
    (hprevStep : ∀ st addr prev rest,
      st.stack = .heapRef addr :: rest →
      bsHeapGetField? st.jvmHeap addr entryCls "previous" = some prev →
      hooks.stepInvokeVirtual st entryCls "getPrevious"
        "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;" =
      .inl (some { st with pc := st.pc + 1, stack := prev :: rest }))
    (hunitStatic : ∀ st, hooks.resolveStatic st "kotlin/Unit" "INSTANCE" "Lkotlin/Unit;" = some (.ext .unitVal))
    (hgetSusp : ∀ st stk,
      st.stack = stk →
      hooks.stepInvokeStatic st "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED"
        "()Ljava/lang/Object;" =
      .inl (some { st with pc := st.pc + 1, stack := .ext .coroutineSuspended :: stk }))
    (hthrowUnit : ∀ st stk,
      st.stack = .ext .unitVal :: stk →
      hooks.stepInvokeStatic st "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" =
      .inl (some { st with pc := st.pc + 1, stack := stk }))
    (hccScope : hooks.checkCast "kotlin/sequences/SequenceScope" (.ext .seqScope) = some (.ext .seqScope))
    (fuel selfAddr : Nat) (head : BsVal) (chain : List BsVal)
    (h : Jvm.JvmHeap BsExt) (hp : BsHeap)
    (hf : 30 + 24 * chain.length ≤ fuel)
    (hself : h.get? selfAddr = some (.instance iterCls
      [("L$0", .ext .seqScope), ("this$0", head), ("label", .i32 0)]))
    (hstat : h.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hc : IsEntryChain h head chain) :
    ∃ endSt,
      Jvm.runJvmRes hooks fuel BackstackEntry_iterator_1_invokeSuspend_prog
        (initBsSt [(0, .heapRef selfAddr), (1, .ext .unitVal)] h hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = { hp with yieldedEntries := hp.yieldedEntries ++ chain } ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = h.get? a) ∧
      endSt.jvmHeap.statics = h.statics := by
  obtain ⟨k, hk⟩ : ∃ k, fuel = k + 14 := ⟨fuel - 14, by omega⟩
  subst hk
  let st0 := initBsSt [(0, .heapRef selfAddr), (1, .ext .unitVal)] h hp
  have hsubSelf : (iterCls == iterCls || bsIsSubtype iterCls iterCls) = true := by decide
  let locs2 := setLocal st0.locals 2 (.ext .seqScope)
  let locs4 := setLocal locs2 4 (.ext .coroutineSuspended)
  let locs14 := setLocal locs4 3 head
  have hl0_st0 : st0.locals 0 = .heapRef selfAddr := rfl
  have hl0_l4 : locs4 0 = .heapRef selfAddr := rfl
  have hl1_l4 : locs4 1 = .ext .unitVal := rfl
  have hPrefix :
      Jvm.runJvmRes hooks (k + 14) BackstackEntry_iterator_1_invokeSuspend_prog st0 =
      Jvm.runJvmRes hooks k BackstackEntry_iterator_1_invokeSuspend_prog ⟨14, [], locs14, h, hp⟩ := by
    rw [runJvmRes_step_at hooks (k + 13) _ _ ⟨1, [.heapRef selfAddr], st0.locals, h, hp⟩ (.aload 0) rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hl0_st0]; rfl)]
    rw [runJvmRes_step_at hooks (k + 12) _ _ ⟨2, [.ext .seqScope], st0.locals, h, hp⟩
      (.getfield iterCls "L$0" "Ljava/lang/Object;") rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hself, hsub]; dsimp only [Jvm.HeapObj.getField?]; rw [hsubSelf]; rfl)]
    rw [runJvmRes_step_at hooks (k + 11) _ _ ⟨3, [.ext .seqScope], st0.locals, h, hp⟩
      (.checkcast "kotlin/sequences/SequenceScope") rfl rfl
      (by dsimp only [Jvm.stepInstr, Jvm.evalCheckCast]; rw [hccScope])]
    rw [runJvmRes_step_at hooks (k + 10) _ _ ⟨4, [], locs2, h, hp⟩ (.astore 2) rfl rfl rfl]
    rw [runJvmRes_step_at hooks (k + 9) _ _ ⟨5, [.ext .coroutineSuspended], locs2, h, hp⟩
      (.invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED" "()Ljava/lang/Object;") rfl rfl
      (by dsimp only [Jvm.stepInstr]; exact hgetSusp _ [] rfl)]
    rw [runJvmRes_step_at hooks (k + 8) _ _ ⟨6, [], locs4, h, hp⟩ (.astore 4) rfl rfl rfl]
    rw [runJvmRes_step_at hooks (k + 7) _ _ ⟨7, [.ext .unitVal], locs4, h, hp⟩ (.aload 1) rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hl1_l4])]
    rw [runJvmRes_step_at hooks (k + 6) _ _ ⟨8, [], locs4, h, hp⟩
      (.invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V") rfl rfl
      (by dsimp only [Jvm.stepInstr]; exact hthrowUnit _ [] rfl)]
    rw [runJvmRes_step_at hooks (k + 5) _ _ ⟨9, [.heapRef selfAddr], locs4, h, hp⟩ (.aload 0) rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hl0_l4])]
    rw [runJvmRes_step_at hooks (k + 4) _ _ ⟨10, [.i32 0], locs4, h, hp⟩
      (.getfield iterCls "label" "I") rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hself, hsub]; dsimp only [Jvm.HeapObj.getField?]; rw [hsubSelf]; rfl)]
    rw [runJvmRes_tableswitch_zero_at hooks (k + 3) _ 10 11 47 [35] [] locs4 h hp rfl]
    rw [runJvmRes_step_at hooks (k + 2) _ _ ⟨12, [.heapRef selfAddr], locs4, h, hp⟩ (.aload 0) rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hl0_l4])]
    rw [runJvmRes_step_at hooks (k + 1) _ _ ⟨13, [head], locs4, h, hp⟩
      (.getfield iterCls "this$0" "Lcom/alexvanyo/composelife/navigation/BackstackEntry;") rfl rfl
      (by dsimp only [Jvm.stepInstr]; rw [hself, hsub]; dsimp only [Jvm.HeapObj.getField?]; rw [hsubSelf]; rfl)]
    rw [runJvmRes_step_at hooks k _ _ ⟨14, [], locs14, h, hp⟩ (.astore 3) rfl rfl rfl]
  obtain ⟨endSt, hLoop, hHp, hNe, hSt⟩ :=
    iter1_loop_step hooks hbeqRef hsub hyield hprevStep hunitStatic selfAddr
      chain head h _ locs14 hp k (by omega)
      (by simp [locs14, locs4, locs2, st0, initBsSt, Jvm.initJvmState, setLocal])
      (by simp [locs14, locs4, locs2, setLocal])
      (by simp [locs14, setLocal])
      (by simp [locs14, locs4, setLocal])
      hself hstat hc
  exact ⟨endSt, hPrefix.trans hLoop, hHp, hNe, hSt⟩

/-- General inductive verification of `BackstackEntry$iterator$1.invokeSuspend`:
for ANY finite `BackstackEntry` chain `chain` on heap `h`, running the real lifted
`BackstackEntry_iterator_1_invokeSuspend_prog` yields the exact sequence of entries in `chain`
via `SequenceScope.yield` and returns `Unit.INSTANCE`. -/
theorem backstackEntry_iterator_1_invokeSuspend_equiv
    (d subFuel fuel : Nat) (selfAddr : Nat) (head : BsVal) (chain : List BsVal)
    (h : Jvm.JvmHeap BsExt) (hp : BsHeap)
    (hf : 30 + 24 * chain.length ≤ fuel)
    (hself : h.get? selfAddr = some (.instance iterCls
      [("L$0", .ext .seqScope), ("this$0", head), ("label", .i32 0)]))
    (hstat : h.getStatic? "kotlin/Unit" "INSTANCE" = none)
    (hc : IsEntryChain h head chain) :
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackStateHooks d subFuel) fuel BackstackEntry_iterator_1_invokeSuspend_prog
        (initBsSt [(0, .heapRef selfAddr), (1, .ext .unitVal)] h hp) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap = { hp with yieldedEntries := hp.yieldedEntries ++ chain } ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = h.get? a) ∧
      endSt.jvmHeap.statics = h.statics := by
  refine iter1_invokeSuspend_general (mkBackstackStateHooks d subFuel)
    (by cases d <;> rfl) (by cases d <;> rfl) ?_ ?_ (fun _ => by cases d <;> rfl) ?_ ?_ (by cases d <;> rfl)
    fuel selfAddr head chain h hp hf hself hstat hc
  · intro st elem cont rest hstk
    cases st with | mk pc stk locs jh bhp =>
      simp only at hstk; subst hstk; cases d <;> rfl
  · intro st addr prev rest hstk hpr
    cases st with | mk pc stk locs jh bhp =>
      simp only at hstk hpr; subst hstk
      have hBase : (mkBackstackStateHooks d subFuel).stepInvokeVirtual
          ⟨pc, .heapRef addr :: rest, locs, jh, bhp⟩
          entryCls "getPrevious" "()Lcom/alexvanyo/composelife/navigation/BackstackEntry;" =
          match bsHeapGetField? jh addr entryCls "previous" with
          | some v => .inl (some ⟨pc + 1, v :: rest, locs, jh, bhp⟩)
          | none => .inr none := by cases d <;> rfl
      rw [hBase, hpr]
  · intro st stk hstk
    cases st with | mk pc s locs jh bhp =>
      simp only at hstk; subst hstk; cases d <;> rfl
  · intro st stk hstk
    cases st with | mk pc s locs jh bhp =>
      simp only at hstk; subst hstk; cases d <;> rfl

/-- End-to-end verification of `BackstackEntry.iterator()` + `BackstackEntry$iterator$1.invoke(Object, Object)`
(through `invoke`, `create`, `<init>`, and `invokeSuspend`) on a 2-entry backstack chain `[child, root]`. -/
theorem backstackEntry_iterator_chain2_equiv (idA idB valA valB : String) :
    let (rootAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc
      (.instance entryCls [("value", .str valA), ("previous", .null), ("id", .ext (.uuid idA))])
    let (childAddr, h1) := h0.alloc
      (.instance entryCls [("value", .str valB), ("previous", .heapRef rootAddr), ("id", .ext (.uuid idB))])
    ∃ itAddr fnAddr midSt endSt,
      Jvm.runJvmRes (mkBackstackInnerHooks (depth := 3) (subFuel := 120)) 30 BackstackEntry_iterator_prog
        (initBsSt [(0, .heapRef childAddr)] h1) = some (.heapRef itAddr, midSt) ∧
      bsHeapGetField? midSt.jvmHeap itAddr "java/util/Iterator" "fn" = some (.heapRef fnAddr) ∧
      Jvm.runJvmRes (mkBackstackInnerHooks (depth := 3) (subFuel := 120)) 30
        BackstackEntry_iterator_1_invoke_1_prog
        (initBsSt [(0, .heapRef fnAddr), (1, .ext .seqScope), (2, .ext .continuation)] midSt.jvmHeap midSt.heap) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.yieldedEntries = [.heapRef childAddr, .heapRef rootAddr] :=
  ⟨3, 2, _, _, rfl, rfl, rfl, rfl⟩

theorem backstackEntry_iterator_1_invoke_equiv (idA valA : String) :
    let (rootAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc
      (.instance entryCls [("value", .str valA), ("previous", .null), ("id", .ext (.uuid idA))])
    let (fnAddr, h1) := h0.alloc (.instance iterCls [("this$0", .heapRef rootAddr), ("label", .i32 0)])
    ∃ endSt,
      Jvm.runJvmRes (mkBackstackInnerHooks (depth := 2) (subFuel := 120)) 20
        BackstackEntry_iterator_1_invoke_prog
        (initBsSt [(0, .heapRef fnAddr), (1, .ext .seqScope), (2, .ext .continuation)] h1) =
        some (.ext .unitVal, endSt) ∧
      endSt.heap.yieldedEntries = [.heapRef rootAddr] :=
  ⟨_, rfl, rfl⟩

/-! ### Part 2: `BackstackStateKt$BackstackMapSerializer$$inlined$SurrogatingSerializer$1` (4 lifted methods) -/

theorem surrogatingSerializer_1_methods_equiv (serialName serTag encTag decTag valIn valDecoded : String) :
    let (serAddr, h0) := ({} : Jvm.JvmHeap BsExt).alloc (.instance surrSerCls [])
    let hooks := mkBackstackStateHooks (deserVal := .ext (.surrogate valDecoded))
    ∃ initSt serSt deserSt,
      Jvm.runJvmRes hooks 30
        BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_init_prog
        (initBsSt [(0, .heapRef serAddr), (1, .str serialName), (2, .ext (.kser serTag)),
          (3, .ext (.fn1 "fromSurr" [])), (4, .ext (.fn1 "toSurr" []))] h0) =
        some (.unit, initSt) ∧
      Jvm.runJvm hooks 10
        BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_getDescriptor_prog
        (initBsSt [(0, .heapRef serAddr)] initSt.jvmHeap) =
        some (.ext (.serialDesc serialName serTag)) ∧
      Jvm.runJvmRes hooks 20
        BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_serialize_prog
        (initBsSt [(0, .heapRef serAddr), (1, .ext (.encoder encTag)), (2, .str valIn)] initSt.jvmHeap) =
        some (.unit, serSt) ∧
      serSt.heap.serializedPayloads = [(serTag, encTag, .ext (.surrogate valIn))] ∧
      Jvm.runJvmRes hooks 20
        BackstackStateKt_BackstackMapSerializer__inlined_SurrogatingSerializer_1_deserialize_prog
        (initBsSt [(0, .heapRef serAddr), (1, .ext (.decoder decTag))] initSt.jvmHeap) =
        some (.str valDecoded, deserSt) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Part 3: `MutableBackstackNavigationControllerKt$rememberMutableBackstackNavigationController$2$1` (4 lifted methods) -/

theorem controller_impl_2_1_methods_equiv (id1 id2 : String) :
    let (mapAddr, h0) := allocMap ({} : Jvm.JvmHeap BsExt) "androidx/compose/runtime/snapshots/SnapshotStateMap" #[]
    let (stAddr, h1) := h0.alloc (.instance "androidx/compose/runtime/MutableState" [("value", .ext (.uuid id1))])
    let (ctrlAddr, h2) := h1.alloc (.instance ctrlImplCls [])
    ∃ initSt setSt,
      Jvm.runJvmRes bsHooks 20
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_init_prog
        (initBsSt [(0, .heapRef ctrlAddr), (1, .heapRef mapAddr), (2, .heapRef stAddr)] h2) =
        some (.unit, initSt) ∧
      Jvm.runJvm bsHooks 10
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getEntryMap_prog
        (initBsSt [(0, .heapRef ctrlAddr)] initSt.jvmHeap) =
        some (.heapRef mapAddr) ∧
      Jvm.runJvm bsHooks 20
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getCurrentEntryId_prog
        (initBsSt [(0, .heapRef ctrlAddr)] initSt.jvmHeap) =
        some (.ext (.uuid id1)) ∧
      Jvm.runJvmRes bsHooks 20
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_setCurrentEntryId_prog
        (initBsSt [(0, .heapRef ctrlAddr), (1, .ext (.uuid id2))] initSt.jvmHeap) =
        some (.unit, setSt) ∧
      Jvm.runJvm bsHooks 20
        MutableBackstackNavigationControllerKt_rememberMutableBackstackNavigationController_2_1_getCurrentEntryId_prog
        (initBsSt [(0, .heapRef ctrlAddr)] setSt.jvmHeap) =
        some (.ext (.uuid id2)) :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

end Navigation.KotlinJvmVerification

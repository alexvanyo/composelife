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

import proofs.KotlinJvmEquiv.ResourceStateInfra

namespace ResourceState.KotlinJvmVerification

open ResourceState.JvmVerification
open ResourceState.KotlinJvmBytecode
open ResourceState.Model

/-! ### Heap Extension & Generic Flow Collection Helpers -/

def HeapExtends (jh jh' : Jvm.JvmHeap RsExt) : Prop :=
  jh.objects.size ≤ jh'.objects.size ∧
  jh'.statics = jh.statics ∧
  ∀ a, a < jh.objects.size → jh'.get? a = jh.get? a

theorem HeapExtends.refl (jh : Jvm.JvmHeap RsExt) : HeapExtends jh jh :=
  ⟨Nat.le_refl _, rfl, fun _ _ => rfl⟩

theorem HeapExtends.trans {j1 j2 j3 : Jvm.JvmHeap RsExt}
    (h12 : HeapExtends j1 j2) (h23 : HeapExtends j2 j3) : HeapExtends j1 j3 :=
  ⟨Nat.le_trans h12.1 h23.1, h23.2.1.trans h12.2.1, fun a ha =>
    (h23.2.2 a (Nat.lt_of_lt_of_le ha h12.1)).trans (h12.2.2 a ha)⟩

theorem HeapExtends.staticsClean {jh jh' : Jvm.JvmHeap RsExt}
    (hext : HeapExtends jh jh') (hclean : HasRsStaticsClean jh) : HasRsStaticsClean jh' := by
  simp only [HasRsStaticsClean, Jvm.JvmHeap.getStatic?, hext.2.1] at hclean ⊢
  exact hclean

theorem HeapExtends.of_alloc (jh : Jvm.JvmHeap RsExt) (obj : Jvm.HeapObj RsExt) :
    HeapExtends jh (jh.alloc obj).2 := by
  refine ⟨by simp [Jvm.JvmHeap.alloc], rfl, fun a ha => ?_⟩
  have hne : a ≠ jh.objects.size := by omega
  simp [Jvm.JvmHeap.get?, Jvm.JvmHeap.alloc, Array.getElem?_push, hne]

theorem HeapExtends.set_ge {jh jh' : Jvm.JvmHeap RsExt}
    (hext : HeapExtends jh jh') {addr : Nat} (hge : jh.objects.size ≤ addr) (obj : Jvm.HeapObj RsExt) :
    HeapExtends jh (jh'.set addr obj) := by
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · simp only [Jvm.JvmHeap.set]; split <;> simp [hext.1]
  · simp only [Jvm.JvmHeap.set]; split <;> exact hext.2.1
  · have hne : a ≠ addr := by omega
    rw [Jvm.jvmHeap_get?_set_ne jh' obj hne, hext.2.2 a ha]

private theorem runJvmResFast_aastore_obj {hooks : Jvm.JvmHooks RsExt RsHeap}
    {f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {idx : UInt32} {v : JvmVal} {elems : Array JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hs : idx.toBitVec.slt 0#32 = false)
    (hget : jh.get? addr = some (.objArray "java/lang/Object" elems))
    (hcompat : Jvm.isArrayElemCompat hooks jh "java/lang/Object" v = true)
    (hlt : idx.toNat < elems.size) :
    let jh' := jh.set addr (.objArray "java/lang/Object" (elems.set idx.toNat v hlt))
    Jvm.runJvmResFast hooks (f + 1) prog pc (.aastore :: rest)
        ⟨pc0, v :: .i32 idx :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast hooks f prog (pc + 1) rest ⟨pc + 1, stk, locs, jh', hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) (Jvm.stepInstr_aastore hooks hcompat hget hs hlt) rfl

private theorem runJvmResFast_integer_valueOf {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {n : UInt32} {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "java/lang/Integer" "valueOf" "(I)Ljava/lang/Integer;" :: rest)
        ⟨pc0, .i32 n :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .boxedInt n :: stk, locs, jh, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

private theorem runJvmResFast_wrapContinuation {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 arrAddr : Nat} {prog rest : List JvmInstr}
    {cont : JvmVal} {line : UInt32} {fName mName declCls : String}
    {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hcont : cont.isNull = false) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
          "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;" :: rest)
        ⟨pc0, cont :: .heapRef arrAddr :: .i32 line :: .str fName :: .str mName :: .str declCls :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, cont :: stk, locs, jh, hp⟩ := by
  refine runJvmResFast_of_step _ rfl (by simp) ?_ rfl
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokestatic "kotlin/coroutines/jvm/internal/TailCallAsyncStackTraceEntryKt" "wrapContinuation"
          "(Ljava/lang/String;Ljava/lang/String;Ljava/lang/String;I[Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
        ⟨pc, cont :: .heapRef arrAddr :: .i32 line :: .str fName :: .str mName :: .str declCls :: stk, locs, jh, hp⟩ =
      (if cont.isNull then .inr none else .inl (some ⟨pc + 1, cont :: stk, locs, jh, hp⟩)) := by
    set_option maxRecDepth 4096 in rfl
  rw [hBase, hcont]
  rfl

theorem jvmHeap_get?_eq_toList (jh : Jvm.JvmHeap RsExt) (a : Nat) :
    jh.get? a = jh.objects.toList[a]? := by
  simp [Jvm.JvmHeap.get?]

theorem jvmHeap_size_mk (objs : List (Jvm.HeapObj RsExt)) (statics : List (String × String × JvmVal)) :
    (Jvm.JvmHeap.mk ⟨objs⟩ statics).objects.size = objs.length := rfl

theorem updateInstanceFieldInList_at_eq {Ext : Type} (sub : String → String → Bool)
    (owner field : String) (v : Jvm.JvmVal Ext) :
    ∀ (objs : List (Jvm.HeapObj Ext)) (idx : Nat) (objCls : String) (fields : List (String × Jvm.JvmVal Ext)),
      objs[idx]? = some (.instance objCls fields) →
      (objCls == owner || sub objCls owner) = true →
      ∃ objs',
        Jvm.updateInstanceFieldInList sub owner field v objs idx = .updated objs' ∧
        objs'.length = objs.length ∧
        objs'[idx]? = some (.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field))) ∧
        (∀ a, a ≠ idx → objs'[a]? = objs[a]?) := by
  intro objs
  induction objs with
  | nil => intro idx _ _ h; simp at h
  | cons o os ih =>
    intro idx objCls fields hget hsub
    cases idx with
    | zero =>
      simp at hget; subst hget
      refine ⟨.instance objCls ((field, v) :: fields.filter (fun (f, _) => f != field)) :: os, ?_, rfl, rfl, ?_⟩
      · simp [Jvm.updateInstanceFieldInList, hsub]
      · intro a hne; cases a with | zero => exact absurd rfl hne | succ _ => rfl
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at hget
      obtain ⟨os', hu, hlen, hself, hne⟩ := ih idx' objCls fields hget hsub
      refine ⟨o :: os', ?_, ?_, ?_, ?_⟩
      · simp [Jvm.updateInstanceFieldInList, hu]
      · simp [hlen]
      · simpa using hself
      · intro a ha
        cases a with
        | zero => rfl
        | succ a' => exact hne a' (fun heq => ha (congrArg Nat.succ heq))

theorem emitAllWith_sinkCollector (subHooks : Jvm.JvmHooks RsExt RsHeap)
    (resolveProg : (String × String × String) → Option (List JvmInstr)) (fuel : Nat)
    (xs : List JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (cont : JvmVal) :
    emitAllWith (emitOneUnit subHooks resolveProg fuel (.ext .sinkCollector) cont) xs jh hp =
      some (jh, { hp with emitted := hp.emitted ++ xs }) := by
  induction xs generalizing hp with
  | nil => simp [emitAllWith]
  | cons x xs ih =>
    simp only [emitAllWith]
    have hstep : emitOneUnit subHooks resolveProg fuel (.ext .sinkCollector) cont x jh hp =
        some (jh, { hp with emitted := hp.emitted ++ [x] }) := rfl
    rw [hstep]
    dsimp only
    rw [ih]
    simp [List.append_assoc]

theorem collectRsFlow_succ (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d fuel : Nat) :
    collectRsFlow resolveProg (d + 1) fuel =
      collectRsFlowWith (mkRsHooks resolveProg d fuel) resolveProg fuel (collectRsFlow resolveProg d fuel) :=
  rfl

theorem collectRsFlow_resFlow_sinkCollector (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d fuel : Nat) (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (cont : JvmVal) :
    collectRsFlow resolveProg d fuel jh hp (.ext (.resFlow tr)) (.ext .sinkCollector) cont =
      some (.ext .unit, jh,
        { hp with
          emitted := hp.emitted ++ tr.emissions.map (fun r => (.ext (.res r) : JvmVal))
          pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? }) := by
  cases d with
  | zero =>
    dsimp only [collectRsFlow, mkRsHooksAndCollect, collectRsFlowWith]
    rw [emitAllWith_sinkCollector]
    cases tr.terminalFailure? <;> rfl
  | succ d' =>
    rw [collectRsFlow_succ]
    dsimp only [collectRsFlowWith]
    rw [emitAllWith_sinkCollector]
    cases tr.terminalFailure? <;> rfl

/-! ### Polymorphic-Depth One-Step Lemmas (Avoids Multi-Level `mkRsHooks` Unfolding) -/

theorem runJvmResFast_vreturn_rs {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.vreturn :: rest) ⟨pc0, stk, locs, jh, hp⟩ =
      some (.unit, ⟨pc, stk, locs, jh, hp⟩) := by
  rw [Jvm.runJvmResFast_step_nonbranch (hbr := rfl) (hno := by simp)]
  rfl

theorem runJvmResFast_getfield_rs {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {cls objCls field desc : String} {fields : List (String × JvmVal)} {v : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (objCls == cls || rsIsSubtypeOf objCls cls) = true)
    (hlookup : (fields.find? (fun x => x.fst == field)).map Prod.snd = some v) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.getfield cls field desc :: rest) ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, v :: stk, locs, jh, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  have his : (mkRsHooks resolveProg (d + 1) subFuel).isSubtypeOf = rsIsSubtypeOf := rfl
  dsimp only [Jvm.stepInstr]
  rw [hget, his]
  simp [hsub, hlookup]

theorem runJvmResFast_putfield_rs {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {cls field desc : String} {v : JvmVal}
    {objs' : List (Jvm.HeapObj RsExt)}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hu : Jvm.updateInstanceFieldInList rsIsSubtypeOf cls field (Jvm.narrowForFieldDesc desc v)
      jh.objects.toList addr = .updated objs') :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.putfield cls field desc :: rest) ⟨pc0, v :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, ⟨⟨objs'⟩, jh.statics⟩, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  cases jh with
  | mk arr statics =>
    cases arr with
    | mk objs =>
      have his : (mkRsHooks resolveProg (d + 1) subFuel).isSubtypeOf = rsIsSubtypeOf := rfl
      dsimp only [Jvm.stepInstr]
      rw [his, hu]

theorem runJvmResFast_object_init {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {objCls : String} {fields : List (String × JvmVal)}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance objCls fields)) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "java/lang/Object" "<init>" "()V" :: rest)
        ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  conv => lhs; whnf
  rw [hget]

theorem runJvmResFast_suspendLambda_init {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {objCls : String} {fields : List (String × JvmVal)} {arity : UInt32} {cont : JvmVal}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : rsIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/SuspendLambda" = true) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>"
          "(ILkotlin/coroutines/Continuation;)V" :: rest)
        ⟨pc0, cont :: .i32 arity :: .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  have h1 :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial "kotlin/coroutines/jvm/internal/SuspendLambda" "<init>"
          "(ILkotlin/coroutines/Continuation;)V")
        ⟨pc, cont :: .i32 arity :: .heapRef addr :: stk, locs, jh, hp⟩ =
      (match jh.get? addr with
       | some (.instance c _) =>
         if rsIsSubtypeOf c "kotlin/coroutines/jvm/internal/SuspendLambda" then
           .inl (some ⟨pc + 1, stk, locs, jh, hp⟩)
         else .inr none
       | _ => .inr none) := rfl
  rw [h1, hget]
  dsimp only
  rw [hsub]
  rfl

theorem runJvmResFast_getCoroutineSuspended {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlin/coroutines/intrinsics/IntrinsicsKt" "getCOROUTINE_SUSPENDED"
          "()Ljava/lang/Object;" :: rest)
        ⟨pc0, stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext .coroutineSuspended :: stk, locs, jh, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

theorem runJvmResFast_throwOnFailure_unit {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlin/ResultKt" "throwOnFailure" "(Ljava/lang/Object;)V" :: rest)
        ⟨pc0, .ext .unit :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, stk, locs, jh, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

theorem runJvmResFast_nullOutSpilled {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {v : JvmVal} {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlin/coroutines/jvm/internal/SpillingKt" "nullOutSpilledVariable"
          "(Ljava/lang/Object;)Ljava/lang/Object;" :: rest)
        ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .null :: stk, locs, jh, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

theorem runJvmResFast_flowkt_flow_generic {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {block : JvmVal} {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    let alloc := jh.alloc (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", block)])
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlinx/coroutines/flow/FlowKt" "flow"
          "(Lkotlin/jvm/functions/Function2;)Lkotlinx/coroutines/flow/Flow;" :: rest)
        ⟨pc0, block :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .heapRef alloc.1 :: stk, locs, alloc.2, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

theorem runJvmResFast_flowkt_catch_generic {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {upstream action : JvmVal} {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    let alloc := jh.alloc
      (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
        [("upstream", upstream), ("action", action)])
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokestatic "kotlinx/coroutines/flow/FlowKt" "catch"
          "(Lkotlinx/coroutines/flow/Flow;Lkotlin/jvm/functions/Function3;)Lkotlinx/coroutines/flow/Flow;" :: rest)
        ⟨pc0, action :: upstream :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .heapRef alloc.1 :: stk, locs, alloc.2, hp⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

private abbrev transform1Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1"
private abbrev transform11Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$successes$$inlined$transform$1$1"
private abbrev map1Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1"
private abbrev map11Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$1"
private abbrev map12Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2"
private abbrev map121Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2$1"
private abbrev catch2Cls :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$2"

private theorem normalize_transform1 :
    normalizeRsClass transform1Cls = "ResourceStateKt$successes$$inlined$transform$1" := rfl
private theorem normalize_transform11 :
    normalizeRsClass transform11Cls = "ResourceStateKt$successes$$inlined$transform$1$1" := rfl
private theorem normalize_map1 :
    normalizeRsClass map1Cls = "ResourceStateKt$asResourceState$$inlined$map$1" := rfl
private theorem normalize_map12 :
    normalizeRsClass map12Cls = "ResourceStateKt$asResourceState$$inlined$map$1$2" := rfl
private theorem normalize_catch2 :
    normalizeRsClass catch2Cls = "ResourceStateKt$asResourceState$2" := rfl

theorem runJvmResFast_if_acmpne_unit_suspended {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 target : Nat} {prog rest : List JvmInstr}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.if_acmpne target :: rest)
        ⟨pc0, .ext .coroutineSuspended :: .ext .unit :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog target (prog.drop target)
        ⟨target, stk, locs, jh, hp⟩ := by
  rw [Jvm.runJvmResFast_at_branch_cons (hbr := rfl)]
  have hbeq : (mkRsHooks resolveProg (d + 1) subFuel).beqRefExt .unit .coroutineSuspended = some false := rfl
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.refEq?]
  rw [hbeq]
  rfl

theorem collectRsFlow_safeFlow {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel flowAddr blockAddr : Nat} {fields blockFields : List (String × JvmVal)}
    {blockCls : String} {colVal contVal : JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hFlow : jh.get? flowAddr = some (.instance "kotlinx/coroutines/flow/SafeFlow" fields))
    (hBlockField : fields.lookup "block" = some (.heapRef blockAddr))
    (hBlock : jh.get? blockAddr = some (.instance blockCls blockFields)) :
    collectRsFlow resolveProg (d + 1) subFuel jh hp (.heapRef flowAddr) colVal contVal =
      match resolveProg (normalizeRsClass blockCls, "invoke",
          "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
      | some prog =>
        match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
            (initRsJvmState [(0, .heapRef blockAddr), (1, colVal), (2, contVal)] hp jh) with
        | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
        | none => none
      | none => none := by
  rw [collectRsFlow_succ]
  dsimp only [collectRsFlowWith]
  rw [hFlow]
  change (match fields.lookup "block" with
      | some (.heapRef ba) =>
        match jh.get? ba with
        | some (.instance bc _) =>
          match resolveProg (normalizeRsClass bc, "invoke",
              "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
          | some prog =>
            match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                (initRsJvmState [(0, .heapRef ba), (1, colVal), (2, contVal)] hp jh) with
            | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
            | none => none
          | none => none
        | _ => none
      | _ => none) = _
  rw [hBlockField]
  dsimp only
  rw [hBlock]

theorem collectRsFlow_catch {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel flowAddr actionAddr : Nat} {fields : List (String × JvmVal)}
    {upstreamVal colVal contVal : JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hFlow : jh.get? flowAddr =
      some (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1" fields))
    (hUp : fields.lookup "upstream" = some upstreamVal)
    (hAct : fields.lookup "action" = some (.heapRef actionAddr)) :
    collectRsFlow resolveProg (d + 1) subFuel jh hp (.heapRef flowAddr) colVal contVal =
      match collectRsFlow resolveProg d subFuel jh { hp with pendingFailure? := none } upstreamVal colVal contVal with
      | some (res, jh1, hp1) =>
        match hp1.pendingFailure? with
        | none => some (res, jh1, { hp1 with pendingFailure? := hp.pendingFailure? })
        | some t =>
          match jh1.get? actionAddr with
          | some (.instance actionCls _) =>
            match resolveProg (normalizeRsClass actionCls, "invoke",
                "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
            | some prog =>
              match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                  (initRsJvmState [(0, .heapRef actionAddr), (1, colVal), (2, .ext (.throwable t)), (3, contVal)]
                    { hp1 with pendingFailure? := none } jh1) with
              | some (res2, endSt) =>
                some (res2, endSt.jvmHeap, { endSt.heap with pendingFailure? := hp.pendingFailure? })
              | none => none
            | none => none
          | _ => none
      | none => none := by
  rw [collectRsFlow_succ]
  dsimp only [collectRsFlowWith]
  rw [hFlow]
  change (match fields.lookup "upstream", fields.lookup "action" with
      | some uv, some (.heapRef aa) =>
        match collectRsFlow resolveProg d subFuel jh { hp with pendingFailure? := none } uv colVal contVal with
        | some (res, jh1, hp1) =>
          match hp1.pendingFailure? with
          | none => some (res, jh1, { hp1 with pendingFailure? := hp.pendingFailure? })
          | some t =>
            match jh1.get? aa with
            | some (.instance ac _) =>
              match resolveProg (normalizeRsClass ac, "invoke",
                  "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") with
              | some prog =>
                match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                    (initRsJvmState [(0, .heapRef aa), (1, colVal), (2, .ext (.throwable t)), (3, contVal)]
                      { hp1 with pendingFailure? := none } jh1) with
                | some (res2, endSt) =>
                  some (res2, endSt.jvmHeap, { endSt.heap with pendingFailure? := hp.pendingFailure? })
                | none => none
              | none => none
            | _ => none
        | none => none
      | _, _ => none) = _
  rw [hUp, hAct]

theorem collectRsFlow_map1 {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel flowAddr : Nat} {fields : List (String × JvmVal)}
    {colVal contVal : JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hFlow : jh.get? flowAddr = some (.instance map1Cls fields)) :
    collectRsFlow resolveProg (d + 1) subFuel jh hp (.heapRef flowAddr) colVal contVal =
      match resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "collect",
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
      | some prog =>
        match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
            (initRsJvmState [(0, .heapRef flowAddr), (1, colVal), (2, contVal)] hp jh) with
        | some (res, endSt) => some (res, endSt.jvmHeap, endSt.heap)
        | none => none
      | none => none := by
  rw [collectRsFlow_succ]
  dsimp only [collectRsFlowWith]
  rw [hFlow]
  rfl

theorem runJvmResFast_checkcast_heapRef {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 addr : Nat} {prog rest : List JvmInstr}
    {tgtCls objCls : String} {fields : List (String × JvmVal)}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hmatch : (tgtCls == objCls || tgtCls == "java/lang/Object" || rsIsSubtypeOf objCls tgtCls) = true) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.checkcast tgtCls :: rest) ⟨pc0, .heapRef addr :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .heapRef addr :: stk, locs, jh, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  have his : (mkRsHooks resolveProg (d + 1) subFuel).isSubtypeOf = rsIsSubtypeOf := rfl
  have hci : jh.checkInstanceOf tgtCls addr (mkRsHooks resolveProg (d + 1) subFuel).isSubtypeOf = true := by
    rw [his]
    simp only [Jvm.JvmHeap.checkInstanceOf, hget, Jvm.HeapObj.matchesType, hmatch]
  dsimp only [Jvm.stepInstr, Jvm.evalCheckCast, Jvm.JvmHeap.checkCast]
  rw [hci]
  rfl

theorem runJvmResFast_instanceof_false {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {tgtCls : String} {v : JvmVal} {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (heval : Jvm.evalInstanceOf? (mkRsHooks resolveProg (d + 1) subFuel) jh tgtCls v = some false) :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.instanceof tgtCls :: rest) ⟨pc0, v :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .i32 0 :: stk, locs, jh, hp⟩ := by
  apply runJvmResFast_of_step _ rfl (by simp) _ rfl
  dsimp only [Jvm.stepInstr]
  rw [heval]
  rfl

theorem runJvmResFast_sinkCollector_emit {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 : Nat} {prog rest : List JvmInstr}
    {val cont : JvmVal} {stk : List JvmVal} {locs : Nat → JvmVal}
    {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.invokeinterface "kotlinx/coroutines/flow/FlowCollector" "emit"
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;" :: rest)
        ⟨pc0, cont :: val :: .ext .sinkCollector :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog (pc + 1) rest
        ⟨pc + 1, .ext .unit :: stk, locs, jh, { hp with emitted := hp.emitted ++ [val] }⟩ :=
  runJvmResFast_of_step _ rfl (by simp) rfl rfl

theorem runJvmResFast_tableswitch_zero {resolveProg : (String × String × String) → Option (List JvmInstr)}
    {d subFuel f pc pc0 tgt0 : Nat} {prog rest : List JvmInstr}
    {otherTgts : List Nat} {dflt : Nat}
    {stk : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap} :
    Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) (f + 1) prog pc
        (.tableswitch 0 (tgt0 :: otherTgts) dflt :: rest) ⟨pc0, .i32 0 :: stk, locs, jh, hp⟩ =
      Jvm.runJvmResFast (mkRsHooks resolveProg (d + 1) subFuel) f prog tgt0 (prog.drop tgt0)
        ⟨tgt0, stk, locs, jh, hp⟩ := by
  have hts : Jvm.tableswitchTarget 0 0 (tgt0 :: otherTgts) dflt = tgt0 := by
    simp [Jvm.tableswitchTarget]
  rw [Jvm.runJvmResFast_at_branch_cons (hbr := rfl)]
  dsimp only [Jvm.evalResBranchInstrCons, Jvm.dispatchBranch, Jvm.JvmVal.asI32?]
  rw [hts]
  rfl

theorem stepInstr_flow_collect (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal colVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokeinterface "kotlinx/coroutines/flow/Flow" "collect"
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, contVal :: colVal :: flowVal :: stk, locs, jh, hp⟩ =
    match collectRsFlow resolveProg (d + 1) subFuel jh hp flowVal colVal contVal with
    | some (res, jh', hp') => .inl (some ⟨pc + 1, res :: stk, locs, jh', hp'⟩)
    | none => .inr none :=
  rfl

theorem stepInstr_flow_first (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokestatic "kotlinx/coroutines/flow/FlowKt" "first"
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, contVal :: flowVal :: stk, locs, jh, hp⟩ =
    match collectRsFlow resolveProg (d + 1) subFuel jh
        { hp with emitted := [], pendingFailure? := none } flowVal (.ext .sinkCollector) contVal with
    | some (.ext .unit, jh', hp') =>
      match hp'.emitted with
      | firstVal :: _ =>
        .inl (some ⟨pc + 1, firstVal :: stk, locs, jh',
          { hp' with emitted := hp.emitted, pendingFailure? := hp.pendingFailure? }⟩)
      | [] => .inr none
    | _ => .inr none :=
  rfl

theorem stepInstr_collectAsState (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal a0 a1 a2 a3 : JvmVal) (initVal : Model.ResourceState RsVal)
    (stk : List JvmVal) (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokestatic "androidx/compose/runtime/SnapshotStateKt" "collectAsState"
        "(Lkotlinx/coroutines/flow/Flow;Ljava/lang/Object;Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/SnapshotMutationPolicy;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;")
      ⟨pc, a3 :: a2 :: .ext .composer :: a1 :: a0 :: .ext (.res initVal) :: flowVal :: stk, locs, jh, hp⟩ =
    match collectRsFlow resolveProg (d + 1) subFuel jh
        { hp with emitted := [], pendingFailure? := none } flowVal (.ext .sinkCollector) (.ext .continuation) with
    | some (.ext .unit, jh', hp') =>
      match hp'.pendingFailure? with
      | some _ => .inr none
      | none =>
        let restoredHp := { hp' with emitted := hp.emitted, pendingFailure? := hp.pendingFailure? }
        match hp'.emitted.getLast? with
        | none => .inl (some ⟨pc + 1, .ext (.composeState initVal) :: stk, locs, jh', restoredHp⟩)
        | some (.ext (.res lastRes)) => .inl (some ⟨pc + 1, .ext (.composeState lastRes) :: stk, locs, jh', restoredHp⟩)
        | some _ => .inr none
    | _ => .inr none :=
  rfl

theorem stepInstr_invokespecial_transform1 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance transform1Cls [("label", .i32 0)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial transform1Cls "<init>" "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V")
      ⟨pc, contVal :: flowVal :: .allocRef transform1Cls :: .allocRef transform1Cls :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "<init>",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal), (2, contVal)] hp alloc.2) with
      | some (.unit, endSt) => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | _ => .inr none
    | none => .inr none := by
  intro alloc
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial transform1Cls "<init>" "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V")
        ⟨pc, contVal :: flowVal :: .allocRef transform1Cls :: .allocRef transform1Cls :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "<init>",
            "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal), (2, contVal)] hp alloc.2) with
          | some (res, endSt) =>
            some (res, (⟨pc, contVal :: flowVal :: .allocRef transform1Cls :: .allocRef transform1Cls :: stk,
              locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (.unit, st') => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | _ => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "<init>",
      "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal), (2, contVal)] hp alloc.2) with
    | none => rfl
    | some p => cases p with | mk res endSt => cases res <;> rfl

theorem stepInstr_invokespecial_transform11 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (colVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance transform11Cls [("label", .i32 0)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial transform11Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
      ⟨pc, colVal :: .allocRef transform11Cls :: .allocRef transform11Cls :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$successes$$inlined$transform$1$1", "<init>",
        "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
      | some (.unit, endSt) => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | _ => .inr none
    | none => .inr none := by
  intro alloc
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial transform11Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
        ⟨pc, colVal :: .allocRef transform11Cls :: .allocRef transform11Cls :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt$successes$$inlined$transform$1$1", "<init>",
            "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
          | some (res, endSt) =>
            some (res, (⟨pc, colVal :: .allocRef transform11Cls :: .allocRef transform11Cls :: stk,
              locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (.unit, st') => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | _ => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt$successes$$inlined$transform$1$1", "<init>",
      "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
    | none => rfl
    | some p => cases p with | mk res endSt => cases res <;> rfl

theorem stepInstr_invokespecial_map1 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance map1Cls [("label", .i32 0)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial map1Cls "<init>" "(Lkotlinx/coroutines/flow/Flow;)V")
      ⟨pc, flowVal :: .allocRef map1Cls :: .allocRef map1Cls :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "<init>",
        "(Lkotlinx/coroutines/flow/Flow;)V") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal)] hp alloc.2) with
      | some (.unit, endSt) => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | _ => .inr none
    | none => .inr none := by
  intro alloc
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial map1Cls "<init>" "(Lkotlinx/coroutines/flow/Flow;)V")
        ⟨pc, flowVal :: .allocRef map1Cls :: .allocRef map1Cls :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "<init>",
            "(Lkotlinx/coroutines/flow/Flow;)V") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal)] hp alloc.2) with
          | some (res, endSt) =>
            some (res, (⟨pc, flowVal :: .allocRef map1Cls :: .allocRef map1Cls :: stk,
              locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (.unit, st') => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | _ => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "<init>",
      "(Lkotlinx/coroutines/flow/Flow;)V") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef alloc.1), (1, flowVal)] hp alloc.2) with
    | none => rfl
    | some p => cases p with | mk res endSt => cases res <;> rfl

theorem stepInstr_invokespecial_map12 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (colVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance map12Cls [("label", .i32 0)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial map12Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
      ⟨pc, colVal :: .allocRef map12Cls :: .allocRef map12Cls :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1$2", "<init>",
        "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
      | some (.unit, endSt) => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | _ => .inr none
    | none => .inr none := by
  intro alloc
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial map12Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
        ⟨pc, colVal :: .allocRef map12Cls :: .allocRef map12Cls :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1$2", "<init>",
            "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
          | some (res, endSt) =>
            some (res, (⟨pc, colVal :: .allocRef map12Cls :: .allocRef map12Cls :: stk,
              locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (.unit, st') => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | _ => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1$2", "<init>",
      "(Lkotlinx/coroutines/flow/FlowCollector;)V") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef alloc.1), (1, colVal)] hp alloc.2) with
    | none => rfl
    | some p => cases p with | mk res endSt => cases res <;> rfl

theorem stepInstr_invokespecial_catch2 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance catch2Cls [("label", .i32 0)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial catch2Cls "<init>" "(Lkotlin/coroutines/Continuation;)V")
      ⟨pc, contVal :: .allocRef catch2Cls :: .allocRef catch2Cls :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$asResourceState$2", "<init>",
        "(Lkotlin/coroutines/Continuation;)V") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef alloc.1), (1, contVal)] hp alloc.2) with
      | some (.unit, endSt) => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | _ => .inr none
    | none => .inr none := by
  intro alloc
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokespecial catch2Cls "<init>" "(Lkotlin/coroutines/Continuation;)V")
        ⟨pc, contVal :: .allocRef catch2Cls :: .allocRef catch2Cls :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt$asResourceState$2", "<init>",
            "(Lkotlin/coroutines/Continuation;)V") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, .heapRef alloc.1), (1, contVal)] hp alloc.2) with
          | some (res, endSt) =>
            some (res, (⟨pc, contVal :: .allocRef catch2Cls :: .allocRef catch2Cls :: stk,
              locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (.unit, st') => .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | _ => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt$asResourceState$2", "<init>",
      "(Lkotlin/coroutines/Continuation;)V") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef alloc.1), (1, contVal)] hp alloc.2) with
    | none => rfl
    | some p => cases p with | mk res endSt => cases res <;> rfl

set_option maxRecDepth 2048 in
theorem stepInstr_invokespecial_map11 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (selfFlow contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance map11Cls
      [("label", .i32 0), ("result", .ext .unit), ("this$0", selfFlow), ("completion", contVal)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial map11Cls "<init>"
        "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1;Lkotlin/coroutines/Continuation;)V")
      ⟨pc, contVal :: selfFlow :: .allocRef map11Cls :: .allocRef map11Cls :: stk, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, alloc.2, hp⟩) := rfl

set_option maxRecDepth 2048 in
theorem stepInstr_invokespecial_map121 (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (selfCol contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    let alloc := jh.alloc (.instance map121Cls
      [("label", .i32 0), ("result", .ext .unit), ("this$0", selfCol), ("completion", contVal)])
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokespecial map121Cls "<init>"
        "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2;Lkotlin/coroutines/Continuation;)V")
      ⟨pc, contVal :: selfCol :: .allocRef map121Cls :: .allocRef map121Cls :: stk, locs, jh, hp⟩ =
    .inl (some ⟨pc + 1, .heapRef alloc.1 :: stk, locs, alloc.2, hp⟩) := rfl

theorem stepInstr_invokestatic_isSuccess (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (rVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "isSuccess"
        "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z")
      ⟨pc, rVal :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt", "isSuccess",
        "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, rVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "isSuccess"
          "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z")
        ⟨pc, rVal :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt", "isSuccess",
            "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, rVal)] hp jh) with
          | some (res, endSt) =>
            some (res, (⟨pc, rVal :: stk, locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | none => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt", "isSuccess",
      "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog (initRsJvmState [(0, rVal)] hp jh) <;> rfl

theorem stepInstr_invokestatic_successes (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc : Nat) (flowVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "successes"
        "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;")
      ⟨pc, flowVal :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt", "successes",
        "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, flowVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "successes"
          "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;")
        ⟨pc, flowVal :: stk, locs, jh, hp⟩ =
      (match
        (match resolveProg ("ResourceStateKt", "successes",
            "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;") with
        | some prog =>
          match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
              (initRsJvmState [(0, flowVal)] hp jh) with
          | some (res, endSt) =>
            some (res, (⟨pc, flowVal :: stk, locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
          | none => none
        | none => none) with
      | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
      | none => .inr none) := rfl
  rw [hBase]
  cases resolveProg ("ResourceStateKt", "successes",
      "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog (initRsJvmState [(0, flowVal)] hp jh) <;> rfl

theorem stepInstr_invokevirtual_transform1_create (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc selfAddr : Nat) (fields : List (String × JvmVal))
    (colVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields)) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokevirtual transform1Cls "create"
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
      ⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokevirtual transform1Cls "create"
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
        ⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
      (match jh.get? selfAddr with
       | some (.instance objCls _) =>
         if objCls == transform1Cls || rsIsSubtypeOf objCls transform1Cls then
           match
             (match resolveProg (normalizeRsClass objCls, "create",
                 "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;") with
             | some prog =>
               match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                   (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) with
               | some (res, endSt) =>
                 some (res, (⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk,
                   locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
               | none => none
             | none => none) with
           | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
           | none => .inr none
         else .inr none
       | _ => .inr none) := rfl
  rw [hBase, hget]
  dsimp only
  rw [normalize_transform1]
  rw [ite_eq_left (by decide)]
  cases resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "create",
      "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) <;> rfl

theorem stepInstr_invokevirtual_transform1_invokeSuspend (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc selfAddr : Nat) (fields : List (String × JvmVal))
    (argVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields)) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokevirtual transform1Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, argVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokevirtual transform1Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
        ⟨pc, argVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
      (match jh.get? selfAddr with
       | some (.instance objCls _) =>
         if objCls == transform1Cls || rsIsSubtypeOf objCls transform1Cls then
           match
             (match resolveProg (normalizeRsClass objCls, "invokeSuspend",
                 "(Ljava/lang/Object;)Ljava/lang/Object;") with
             | some prog =>
               match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                   (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) with
               | some (res, endSt) =>
                 some (res, (⟨pc, argVal :: .heapRef selfAddr :: stk,
                   locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
               | none => none
             | none => none) with
           | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
           | none => .inr none
         else .inr none
       | _ => .inr none) := rfl
  rw [hBase, hget]
  dsimp only
  rw [normalize_transform1]
  rw [ite_eq_left (by decide)]
  cases resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invokeSuspend",
      "(Ljava/lang/Object;)Ljava/lang/Object;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) <;> rfl

theorem stepInstr_invokevirtual_transform1_invoke (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc selfAddr : Nat) (fields : List (String × JvmVal))
    (colVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields)) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokevirtual transform1Cls "invoke"
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokevirtual transform1Cls "invoke"
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
      (match jh.get? selfAddr with
       | some (.instance objCls _) =>
         if objCls == transform1Cls || rsIsSubtypeOf objCls transform1Cls then
           match
             (match resolveProg (normalizeRsClass objCls, "invoke",
                 "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
             | some prog =>
               match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                   (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) with
               | some (res, endSt) =>
                 some (res, (⟨pc, contVal :: colVal :: .heapRef selfAddr :: stk,
                   locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
               | none => none
             | none => none) with
           | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
           | none => .inr none
         else .inr none
       | _ => .inr none) := rfl
  rw [hBase, hget]
  dsimp only
  rw [normalize_transform1]
  rw [ite_eq_left (by decide)]
  cases resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
      "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) <;> rfl

theorem stepInstr_invokevirtual_catch2_invokeSuspend (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc selfAddr : Nat) (fields : List (String × JvmVal))
    (argVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap)
    (hget : jh.get? selfAddr = some (.instance catch2Cls fields)) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokevirtual catch2Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
      ⟨pc, argVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$asResourceState$2", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokevirtual catch2Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
        ⟨pc, argVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
      (match jh.get? selfAddr with
       | some (.instance objCls _) =>
         if objCls == catch2Cls || rsIsSubtypeOf objCls catch2Cls then
           match
             (match resolveProg (normalizeRsClass objCls, "invokeSuspend",
                 "(Ljava/lang/Object;)Ljava/lang/Object;") with
             | some prog =>
               match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                   (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) with
               | some (res, endSt) =>
                 some (res, (⟨pc, argVal :: .heapRef selfAddr :: stk,
                   locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
               | none => none
             | none => none) with
           | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
           | none => .inr none
         else .inr none
       | _ => .inr none) := rfl
  rw [hBase, hget]
  dsimp only
  rw [normalize_catch2]
  rw [ite_eq_left (by decide)]
  cases resolveProg ("ResourceStateKt$asResourceState$2", "invokeSuspend",
      "(Ljava/lang/Object;)Ljava/lang/Object;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, argVal)] hp jh) <;> rfl

set_option maxRecDepth 2048 in
theorem stepInstr_invokevirtual_catch2_invoke (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel pc selfAddr : Nat) (fields : List (String × JvmVal))
    (colVal errVal contVal : JvmVal) (stk : List JvmVal)
    (locs : Nat → JvmVal) (jh : Jvm.JvmHeap RsExt) (hp : RsHeap)
    (hget : jh.get? selfAddr = some (.instance catch2Cls fields)) :
    Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
      (.invokevirtual catch2Cls "invoke"
        "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
      ⟨pc, contVal :: errVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
    match resolveProg ("ResourceStateKt$asResourceState$2", "invoke",
        "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
    | some prog =>
      match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, errVal), (3, contVal)] hp jh) with
      | some (res, endSt) => .inl (some ⟨pc + 1, res :: stk, locs, endSt.jvmHeap, endSt.heap⟩)
      | none => .inr none
    | none => .inr none := by
  have hBase :
      Jvm.stepInstr (mkRsHooks resolveProg (d + 1) subFuel)
        (.invokevirtual catch2Cls "invoke"
          "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨pc, contVal :: errVal :: colVal :: .heapRef selfAddr :: stk, locs, jh, hp⟩ =
      (match jh.get? selfAddr with
       | some (.instance objCls _) =>
         if objCls == catch2Cls || rsIsSubtypeOf objCls catch2Cls then
           match
             (match resolveProg (normalizeRsClass objCls, "invoke",
                 "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
             | some prog =>
               match Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
                   (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, errVal), (3, contVal)] hp jh) with
               | some (res, endSt) =>
                 some (res, (⟨pc, contVal :: errVal :: colVal :: .heapRef selfAddr :: stk,
                   locs, endSt.jvmHeap, endSt.heap⟩ : JvmState))
               | none => none
             | none => none) with
           | some (res, st') => .inl (some ⟨pc + 1, res :: stk, st'.locals, st'.jvmHeap, st'.heap⟩)
           | none => .inr none
         else .inr none
       | _ => .inr none) := rfl
  rw [hBase, hget]
  dsimp only
  rw [normalize_catch2]
  rw [ite_eq_left (by decide)]
  cases resolveProg ("ResourceStateKt$asResourceState$2", "invoke",
      "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") with
  | none => rfl
  | some prog =>
    dsimp only
    cases Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) subFuel prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, errVal), (3, contVal)] hp jh) <;> rfl

/-! ### Part 1: `ResourceStateKt$successes$$inlined$transform$1` and `$1$1` Bytecode Proofs -/

theorem transform_1_init_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (flowVal contVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal), (2, contVal)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance transform1Cls (("$this_transform", flowVal) :: fields.filter (fun (f, _) => f != "$this_transform"))) ∧
      endSt.jvmHeap.objects.size = jh.objects.size ∧
      endSt.jvmHeap.statics = jh.statics ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hgetList : jh.objects.toList[selfAddr]? = some (.instance transform1Cls fields) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hget
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf transform1Cls "$this_transform" flowVal
      jh.objects.toList selfAddr transform1Cls fields hgetList (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, jh.statics⟩
  have hget1 : jh1.get? selfAddr =
      some (.instance transform1Cls (("$this_transform", flowVal) :: fields.filter (fun (f, _) => f != "$this_transform"))) := by
    simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself1
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 15
          ResourceStateKt_successes__inlined_transform_1_init_prog 0
          ResourceStateKt_successes__inlined_transform_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal), (2, contVal)] hp jh) =
        some (.unit, ⟨7, [], (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal), (2, contVal)] hp jh).locals,
          jh1, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_suspendLambda_init hget1 (by decide)]
    rw [runJvmResFast_vreturn_rs]
    rfl
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hget1, hlen1, rfl, ?_, rfl⟩
  intro a hne
  simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hne

theorem transform_1_1_init_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (colVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance transform11Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance transform11Cls (("$$this$flow", colVal) :: fields.filter (fun (f, _) => f != "$$this$flow"))) ∧
      endSt.jvmHeap.objects.size = jh.objects.size ∧
      endSt.jvmHeap.statics = jh.statics ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hgetList : jh.objects.toList[selfAddr]? = some (.instance transform11Cls fields) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hget
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf transform11Cls "$$this$flow" colVal
      jh.objects.toList selfAddr transform11Cls fields hgetList (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, jh.statics⟩
  have hget1 : jh1.get? selfAddr =
      some (.instance transform11Cls (("$$this$flow", colVal) :: fields.filter (fun (f, _) => f != "$$this$flow"))) := by
    simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself1
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 15
          ResourceStateKt_successes__inlined_transform_1_1_init_prog 0
          ResourceStateKt_successes__inlined_transform_1_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh) =
        some (.unit, ⟨5, [], (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh).locals,
          jh1, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_object_init hget1]
    rw [runJvmResFast_vreturn_rs]
    rfl
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hget1, hlen1, rfl, ?_, rfl⟩
  intro a hne
  simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hne

theorem transform_1_1_emit_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 30 ≤ subFuel) (hf : 80 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (r : Model.ResourceState RsVal) (contVal : JvmVal) (hcont : contVal.isNull = false)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance transform11Cls fields))
    (hcol : (fields.find? (fun x => x.fst == "$$this$flow")).map Prod.snd = some (.ext .sinkCollector)) :
    let emitted' := match r with
      | .success v => hp.emitted ++ [.ext (.res (.success v))]
      | _ => hp.emitted
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_1_emit_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.res r)), (2, contVal)] hp jh) =
        some (.ext .unit, endSt) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = { hp with emitted := emitted' } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hLookup :
      resolveProg ("ResourceStateKt", "isSuccess",
        "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z") =
        some ResourceStateKt_isSuccess_prog :=
    hext _ _ rfl
  obtain ⟨subSt, hSub, hjhSub, hhpSub⟩ :=
    isSuccess_equiv resolveProg (d' + 1) subFuel subFuel (by omega) hsub r hp jh hclean
  have hIsSuccStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "isSuccess"
          "(Lcom/alexvanyo/composelife/resourcestate/ResourceState;)Z")
        ⟨11, [.ext (.res r)], locs, jh, hp⟩ =
      .inl (some ⟨12, [.i32 (if r.isSuccess then 1 else 0)], locs, jh, hp⟩) := by
    intro locs
    rw [stepInstr_invokestatic_isSuccess resolveProg (d' + 1) subFuel 11, hLookup]
    dsimp only
    rw [hSub]
    dsimp only
    rw [hjhSub, hhpSub]
  cases r with
  | loading =>
    have hDone : ∃ endSt,
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 2) subFuel) fuel
            ResourceStateKt_successes__inlined_transform_1_1_emit_prog
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.res .loading)), (2, contVal)] hp jh) =
          some (.ext .unit, endSt) ∧
        endSt.jvmHeap = jh ∧ endSt.heap = hp := by
      apply exists_run_done _ rfl
      apply runJvmResFast_mono _ hf
      rs_step_blk
      rw [runJvmResFast_getfield_rs hget (by decide) hcol]
      rs_step_blk
      rw [runJvmResFast_checkcast_res rfl]
      rs_step_blk
      rw [runJvmResFast_of_step _ rfl (by simp) (hIsSuccStep _) rfl]
      simp only [Model.ResourceState.isSuccess, Bool.false_eq_true, ↓reduceIte]
      rs_branch
      rw [runJvmResFast_getstatic_unit hclean]
      rw [runJvmResFast_areturn_rs]
    obtain ⟨endSt, hRun, hjhEnd, hhpEnd⟩ := hDone
    exact ⟨endSt, hRun, hjhEnd ▸ HeapExtends.refl jh, hhpEnd⟩
  | failure t =>
    have hDone : ∃ endSt,
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 2) subFuel) fuel
            ResourceStateKt_successes__inlined_transform_1_1_emit_prog
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.res (.failure t))), (2, contVal)] hp jh) =
          some (.ext .unit, endSt) ∧
        endSt.jvmHeap = jh ∧ endSt.heap = hp := by
      apply exists_run_done _ rfl
      apply runJvmResFast_mono _ hf
      rs_step_blk
      rw [runJvmResFast_getfield_rs hget (by decide) hcol]
      rs_step_blk
      rw [runJvmResFast_checkcast_res rfl]
      rs_step_blk
      rw [runJvmResFast_of_step _ rfl (by simp) (hIsSuccStep _) rfl]
      simp only [Model.ResourceState.isSuccess, Bool.false_eq_true, ↓reduceIte]
      rs_branch
      rw [runJvmResFast_getstatic_unit hclean]
      rw [runJvmResFast_areturn_rs]
    obtain ⟨endSt, hRun, hjhEnd, hhpEnd⟩ := hDone
    exact ⟨endSt, hRun, hjhEnd ▸ HeapExtends.refl jh, hhpEnd⟩
  | success v =>
    let arrAlloc := jh.alloc (.objArray "java/lang/Object" (Array.replicate (10 : UInt32).toNat .null))
    have hArrAddr : arrAlloc.1 = jh.objects.size := rfl
    have hExt0 : HeapExtends jh arrAlloc.2 := HeapExtends.of_alloc jh _
    have hGet0 : arrAlloc.2.get? arrAlloc.1 =
        some (.objArray "java/lang/Object" (Array.replicate (10 : UInt32).toNat .null)) :=
      Jvm.jvmHeap_get?_alloc_self _ _
    let e0 := (Array.replicate (10 : UInt32).toNat (.null : JvmVal)).set (0 : UInt32).toNat
      (.str "$i$a$-transform-ResourceStateKt$successes$1") (by simp)
    let jh1 := arrAlloc.2.set arrAlloc.1 (.objArray "java/lang/Object" e0)
    have hGet1 : jh1.get? arrAlloc.1 = some (.objArray "java/lang/Object" e0) := Jvm.jvmHeap_get?_set_self hGet0
    let e1 := e0.set (1 : UInt32).toNat (.boxedInt 0) (by simp [e0])
    let jh2 := jh1.set arrAlloc.1 (.objArray "java/lang/Object" e1)
    have hGet2 : jh2.get? arrAlloc.1 = some (.objArray "java/lang/Object" e1) := Jvm.jvmHeap_get?_set_self hGet1
    let e2 := e1.set (2 : UInt32).toNat (.str "$this$successes_u24lambda_u240") (by simp [e1, e0])
    let jh3 := jh2.set arrAlloc.1 (.objArray "java/lang/Object" e2)
    have hGet3 : jh3.get? arrAlloc.1 = some (.objArray "java/lang/Object" e2) := Jvm.jvmHeap_get?_set_self hGet2
    let e3 := e2.set (3 : UInt32).toNat (.ext .sinkCollector) (by simp [e2, e1, e0])
    let jh4 := jh3.set arrAlloc.1 (.objArray "java/lang/Object" e3)
    have hGet4 : jh4.get? arrAlloc.1 = some (.objArray "java/lang/Object" e3) := Jvm.jvmHeap_get?_set_self hGet3
    let e4 := e3.set (4 : UInt32).toNat (.str "resourceState") (by simp [e3, e2, e1, e0])
    let jh5 := jh4.set arrAlloc.1 (.objArray "java/lang/Object" e4)
    have hGet5 : jh5.get? arrAlloc.1 = some (.objArray "java/lang/Object" e4) := Jvm.jvmHeap_get?_set_self hGet4
    let e5 := e4.set (5 : UInt32).toNat (.ext (.res (.success v))) (by simp [e4, e3, e2, e1, e0])
    let jh6 := jh5.set arrAlloc.1 (.objArray "java/lang/Object" e5)
    have hGet6 : jh6.get? arrAlloc.1 = some (.objArray "java/lang/Object" e5) := Jvm.jvmHeap_get?_set_self hGet5
    let e6 := e5.set (6 : UInt32).toNat (.str "this") (by simp [e5, e4, e3, e2, e1, e0])
    let jh7 := jh6.set arrAlloc.1 (.objArray "java/lang/Object" e6)
    have hGet7 : jh7.get? arrAlloc.1 = some (.objArray "java/lang/Object" e6) := Jvm.jvmHeap_get?_set_self hGet6
    have hExt7 : HeapExtends jh jh7 :=
      ((((((hExt0.set_ge (by omega) _).set_ge (by omega) _).set_ge (by omega) _).set_ge (by omega) _).set_ge
        (by omega) _).set_ge (by omega) _).set_ge (by omega) _
    have hSelfCompat : Jvm.isArrayElemCompat (mkRsHooks resolveProg (d' + 2) subFuel) jh7
        "java/lang/Object" (.heapRef selfAddr) = true := by
      simp [Jvm.isArrayElemCompat, hExt7.2.2 selfAddr (get?_some_lt hget), hget]
    let e7 := e6.set (7 : UInt32).toNat (.heapRef selfAddr) (by simp [e6, e5, e4, e3, e2, e1, e0])
    let jh8 := jh7.set arrAlloc.1 (.objArray "java/lang/Object" e7)
    have hGet8 : jh8.get? arrAlloc.1 = some (.objArray "java/lang/Object" e7) := Jvm.jvmHeap_get?_set_self hGet7
    let e8 := e7.set (8 : UInt32).toNat (.str "value") (by simp [e7, e6, e5, e4, e3, e2, e1, e0])
    let jh9 := jh8.set arrAlloc.1 (.objArray "java/lang/Object" e8)
    have hGet9 : jh9.get? arrAlloc.1 = some (.objArray "java/lang/Object" e8) := Jvm.jvmHeap_get?_set_self hGet8
    let e9 := e8.set (9 : UInt32).toNat (.ext (.res (.success v))) (by simp [e8, e7, e6, e5, e4, e3, e2, e1, e0])
    let jh10 := jh9.set arrAlloc.1 (.objArray "java/lang/Object" e9)
    have hExt10 : HeapExtends jh jh10 :=
      ((hExt7.set_ge (by omega) _).set_ge (by omega) _).set_ge (by omega) _
    have hClean10 : HasRsStaticsClean jh10 := hExt10.staticsClean hclean
    have hDone : ∃ endSt,
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 2) subFuel) fuel
            ResourceStateKt_successes__inlined_transform_1_1_emit_prog
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.res (.success v))), (2, contVal)] hp jh) =
          some (.ext .unit, endSt) ∧
        endSt.jvmHeap = jh10 ∧
        endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.success v))] } := by
      apply exists_run_done _ rfl
      apply runJvmResFast_mono _ hf
      rs_step_blk
      rw [runJvmResFast_getfield_rs hget (by decide) hcol]
      rs_step_blk
      rw [runJvmResFast_checkcast_res rfl]
      rs_step_blk
      rw [runJvmResFast_of_step _ rfl (by simp) (hIsSuccStep _) rfl]
      simp only [Model.ResourceState.isSuccess, ↓reduceIte]
      rs_branch
      rs_step_blk
      rw [runJvmResFast_anewarray (by decide)]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet0 rfl (by simp)]
      rs_step_blk
      rw [runJvmResFast_integer_valueOf]
      rw [runJvmResFast_aastore_obj (by decide) hGet1 rfl (by simp [e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet2 rfl (by simp [e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet3 rfl (by simp [e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet4 rfl (by simp [e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet5 rfl (by simp [e4, e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet6 rfl (by simp [e5, e4, e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet7 hSelfCompat (by simp [e6, e5, e4, e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet8 rfl (by simp [e7, e6, e5, e4, e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_aastore_obj (by decide) hGet9 rfl (by simp [e8, e7, e6, e5, e4, e3, e2, e1, e0])]
      rs_step_blk
      rw [runJvmResFast_wrapContinuation hcont]
      rw [runJvmResFast_sinkCollector_emit]
      rs_step_blk
      rw [runJvmResFast_getCoroutineSuspended]
      rw [runJvmResFast_if_acmpne_unit_suspended]
      rs_step_blk
      rw [runJvmResFast_getstatic_unit hClean10]
      rw [runJvmResFast_areturn_rs]
    obtain ⟨endSt, hRun, hjhEnd, hhpEnd⟩ := hDone
    exact ⟨endSt, hRun, hjhEnd ▸ hExt10, hhpEnd⟩

theorem emitAll_transform_1_1_sink (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel : Nat) (hd : 2 ≤ d) (hsub : 80 ≤ subFuel)
    (selfAddr : Nat) (fields : List (String × JvmVal)) (contVal : JvmVal) (hcont : contVal.isNull = false)
    (rs : List (Model.ResourceState RsVal))
    (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance transform11Cls fields))
    (hcol : (fields.find? (fun x => x.fst == "$$this$flow")).map Prod.snd = some (.ext .sinkCollector)) :
    ∃ jh',
      emitAllWith
        (emitOneUnit (mkRsHooks resolveProg d subFuel) resolveProg subFuel (.heapRef selfAddr) contVal)
        (rs.map fun r => (.ext (.res r) : JvmVal)) jh hp =
        some (jh', { hp with emitted := hp.emitted ++
          (Model.successesFlow { emissions := rs }).emissions.map (fun r => (.ext (.res r) : JvmVal)) }) ∧
      HeapExtends jh jh' := by
  have hEmitLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1$1", "emit",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_1_emit_prog :=
    hext _ _ rfl
  induction rs generalizing jh hp with
  | nil => exact ⟨jh, by simp [emitAllWith, Model.successesFlow], HeapExtends.refl jh⟩
  | cons r rs ih =>
    simp only [List.map_cons, emitAllWith]
    obtain ⟨endSt, hRun, hExt1, hhpEnd⟩ :=
      transform_1_1_emit_equiv resolveProg hext d subFuel subFuel hd (by omega) hsub
        selfAddr fields r contVal hcont hp jh hclean hget hcol
    have hstep : emitOneUnit (mkRsHooks resolveProg d subFuel) resolveProg subFuel
        (.heapRef selfAddr) contVal (.ext (.res r)) jh hp =
        some (endSt.jvmHeap, { hp with emitted := match r with
          | .success v => hp.emitted ++ [.ext (.res (.success v))]
          | _ => hp.emitted }) := by
      dsimp only [emitOneUnit, emitRsCollectorWith]
      rw [hget]
      dsimp only
      rw [normalize_transform11]
      rw [hEmitLookup]
      dsimp only
      rw [hRun]
      dsimp only
      cases r <;> simpa using congrArg (fun h => some (endSt.jvmHeap, h)) hhpEnd
    rw [hstep]
    dsimp only
    have hget1 : endSt.jvmHeap.get? selfAddr = some (.instance transform11Cls fields) :=
      (hExt1.2.2 selfAddr (get?_some_lt hget)).trans hget
    obtain ⟨jh2, hRest, hExt2⟩ :=
      ih endSt.jvmHeap { hp with emitted := match r with
        | .success v => hp.emitted ++ [.ext (.res (.success v))]
        | _ => hp.emitted } (hExt1.staticsClean hclean) hget1
    refine ⟨jh2, ?_, hExt1.trans hExt2⟩
    cases r <;> simpa [Model.successesFlow, List.append_assoc] using hRest

theorem transform_1_create_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 15 ≤ subFuel) (hf : 20 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (flowVal colVal contVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields))
    (hflow : (fields.find? (fun x => x.fst == "$this_transform")).map Prod.snd = some flowVal) :
    ∃ freshAddr endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_create_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) =
        some (.heapRef freshAddr, endSt) ∧
      freshAddr = jh.objects.size ∧
      endSt.jvmHeap.get? freshAddr =
        some (.instance transform1Cls
          [("L$0", colVal), ("$this_transform", flowVal), ("label", .i32 0)]) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hInitLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "<init>",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V") =
        some ResourceStateKt_successes__inlined_transform_1_init_prog :=
    hext _ _ rfl
  let alloc := jh.alloc (.instance transform1Cls [("label", .i32 0)])
  have hAllocGet : alloc.2.get? alloc.1 = some (.instance transform1Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hAllocAddr : alloc.1 = jh.objects.size := rfl
  obtain ⟨initSt, hInitRun, hInitGet, hInitSz, hInitStat, hInitNe, hInitHp⟩ :=
    transform_1_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) hsub
      alloc.1 [("label", .i32 0)] flowVal contVal hp alloc.2 hAllocGet
  have hInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial transform1Cls "<init>"
          "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V")
        ⟨5, [contVal, flowVal, .allocRef transform1Cls, .allocRef transform1Cls], locs, jh, hp⟩ =
      .inl (some ⟨6, [.heapRef alloc.1], locs, initSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_transform1 resolveProg (d' + 1) subFuel 5, hInitLookup]
    dsimp only
    rw [hInitRun]
    dsimp only
    rw [hInitHp]
  have hInitGetList : initSt.jvmHeap.objects.toList[alloc.1]? =
      some (.instance transform1Cls [("$this_transform", flowVal), ("label", .i32 0)]) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hInitGet
  obtain ⟨objs2, hu2, hlen2, hself2, hne2⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf transform1Cls "L$0" colVal
      initSt.jvmHeap.objects.toList alloc.1 transform1Cls
      [("$this_transform", flowVal), ("label", .i32 0)] hInitGetList (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, initSt.jvmHeap.statics⟩
  have hGet2 : jh2.get? alloc.1 =
      some (.instance transform1Cls [("L$0", colVal), ("$this_transform", flowVal), ("label", .i32 0)]) := by
    simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself2
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 2) subFuel) 20
          ResourceStateKt_successes__inlined_transform_1_create_prog 0
          ResourceStateKt_successes__inlined_transform_1_create_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh) =
        some (.heapRef alloc.1, ⟨12, [.heapRef alloc.1],
          Jvm.setLocal (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh).locals
            3 (.heapRef alloc.1), jh2, hp⟩) := by
    rs_norm_run_args
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) hflow]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hInitStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_checkcast_heapRef hGet2 (by decide)]
    rw [runJvmResFast_areturn_rs]
    rfl
  refine ⟨alloc.1, _, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hAllocAddr, hGet2, ?_, rfl⟩
  have hExtAlloc := HeapExtends.of_alloc jh (.instance transform1Cls [("label", .i32 0)])
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hsz2 : jh2.objects.size = initSt.jvmHeap.objects.size := hlen2
    have hszInit := hInitSz
    have hszA : alloc.2.objects.size = jh.objects.size + 1 := by simp [alloc, Jvm.JvmHeap.alloc]
    omega
  · rw [show jh2.statics = initSt.jvmHeap.statics from rfl, hInitStat]; rfl
  · intro a ha
    have hne : a ≠ alloc.1 := by omega
    have h1 : jh2.get? a = initSt.jvmHeap.get? a := by
      simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne2 a hne
    rw [h1, hInitNe a hne, hExtAlloc.2.2 a ha]

theorem transform_1_invokeSuspend_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hsub : 80 ≤ subFuel) (hf : 45 ≤ fuel)
    (selfAddr : Nat) (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr =
      some (.instance transform1Cls
        [("L$0", .ext .sinkCollector), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_invokeSuspend_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with
        emitted := hp.emitted ++ (Model.successesFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 4 := ⟨d - 4, by omega⟩
  have hInnerInitLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1$1", "<init>",
        "(Lkotlinx/coroutines/flow/FlowCollector;)V") =
        some ResourceStateKt_successes__inlined_transform_1_1_init_prog :=
    hext _ _ rfl
  let innerAlloc := jh.alloc (.instance transform11Cls [("label", .i32 0)])
  have hInnerAllocGet : innerAlloc.2.get? innerAlloc.1 = some (.instance transform11Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hSelfLt : selfAddr < jh.objects.size := get?_some_lt hget
  have hNeSelfInner : selfAddr ≠ innerAlloc.1 := by
    have : innerAlloc.1 = jh.objects.size := rfl; omega
  obtain ⟨innerSt, hInnerRun, hInnerGet, hInnerSz, hInnerStat, hInnerNe, hInnerHp⟩ :=
    transform_1_1_init_equiv resolveProg (d' + 3) subFuel subFuel (by omega) (by omega)
      innerAlloc.1 [("label", .i32 0)] (.ext .sinkCollector) hp innerAlloc.2 hInnerAllocGet
  have hInnerInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 4) subFuel)
        (.invokespecial transform11Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
        ⟨16, [.ext .sinkCollector, .allocRef transform11Cls, .allocRef transform11Cls, .ext (.resFlow tr)],
          locs, jh, hp⟩ =
      .inl (some ⟨17, [.heapRef innerAlloc.1, .ext (.resFlow tr)], locs, innerSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_transform11 resolveProg (d' + 3) subFuel 16, hInnerInitLookup]
    dsimp only
    rw [hInnerRun]
    dsimp only
    rw [hInnerHp]
  have hSelfAfterInner : innerSt.jvmHeap.get? selfAddr =
      some (.instance transform1Cls
        [("L$0", .ext .sinkCollector), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    rw [hInnerNe selfAddr hNeSelfInner]
    rw [(HeapExtends.of_alloc jh _).2.2 selfAddr hSelfLt]
    exact hget
  have hSelfList1 : innerSt.jvmHeap.objects.toList[selfAddr]? =
      some (.instance transform1Cls
        [("L$0", .ext .sinkCollector), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hSelfAfterInner
  obtain ⟨objs2, hu2, _, hself2, hne2⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf transform1Cls "L$0" .null
      innerSt.jvmHeap.objects.toList selfAddr transform1Cls
      [("L$0", .ext .sinkCollector), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]
      hSelfList1 (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, innerSt.jvmHeap.statics⟩
  have hSelfList2 : jh2.objects.toList[selfAddr]? =
      some (.instance transform1Cls
        [("L$0", .null), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    simpa [jh2] using hself2
  obtain ⟨objs3, hu3, _, _, hne3⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf transform1Cls "label" (.i32 1)
      jh2.objects.toList selfAddr transform1Cls
      [("L$0", .null), ("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]
      hSelfList2 (by decide)
  let jh3 : Jvm.JvmHeap RsExt := ⟨⟨objs3⟩, jh2.statics⟩
  have hClean3 : HasRsStaticsClean jh3 := by
    have hs : jh3.statics = jh.statics := hInnerStat
    simp only [HasRsStaticsClean, Jvm.JvmHeap.getStatic?, hs] at hclean ⊢
    exact hclean
  have hInnerGet3 : jh3.get? innerAlloc.1 =
      some (.instance transform11Cls [("$$this$flow", .ext .sinkCollector), ("label", .i32 0)]) := by
    have h2 : jh2.get? innerAlloc.1 = innerSt.jvmHeap.get? innerAlloc.1 := by
      simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne2 innerAlloc.1 hNeSelfInner.symm
    have h3 : jh3.get? innerAlloc.1 = jh2.get? innerAlloc.1 := by
      simpa [jh3, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne3 innerAlloc.1 hNeSelfInner.symm
    rw [h3, h2, hInnerGet]; rfl
  let hpEnd : RsHeap := {
    hp with
    emitted := hp.emitted ++ (Model.successesFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
    pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure?
  }
  obtain ⟨jhEnd, hEmitAll, hExtEmit⟩ :=
    emitAll_transform_1_1_sink resolveProg hext (d' + 3) subFuel (by omega) hsub
      innerAlloc.1 [("$$this$flow", .ext .sinkCollector), ("label", .i32 0)] (.heapRef selfAddr) rfl
      tr.emissions jh3 hp hClean3 hInnerGet3 rfl
  have hCleanEnd : HasRsStaticsClean jhEnd := hExtEmit.staticsClean hClean3
  have hCollectStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 4) subFuel)
        (.invokeinterface "kotlinx/coroutines/flow/Flow" "collect"
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨27, [.heapRef selfAddr, .heapRef innerAlloc.1, .ext (.resFlow tr)], locs, jh3, hp⟩ =
      .inl (some ⟨28, [.ext .unit], locs, jhEnd, hpEnd⟩) := by
    intro locs
    rw [stepInstr_flow_collect resolveProg (d' + 3) subFuel 27, collectRsFlow_succ]
    dsimp only [collectRsFlowWith]
    rw [hEmitAll]
    dsimp only [hpEnd]
    cases htf : tr.terminalFailure? <;> rfl
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 4) subFuel) 45
          ResourceStateKt_successes__inlined_transform_1_invokeSuspend_prog 0
          ResourceStateKt_successes__inlined_transform_1_invokeSuspend_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh) =
        some (.ext .unit, ⟨36, [.ext .unit],
          Jvm.setLocal (Jvm.setLocal
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh).locals
            2 (.ext .sinkCollector)) 3 (.ext .coroutineSuspended),
          jhEnd, hpEnd⟩) := by
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_getCoroutineSuspended]
    rs_step_blk
    rw [runJvmResFast_throwOnFailure_unit]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_tableswitch_zero]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hInnerInitStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hInnerGet (by decide)]
    rs_step_blk
    rw [runJvmResFast_checkcast_heapRef hSelfAfterInner (by decide)]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu3]
    rw [runJvmResFast_of_step _ rfl (by simp) (hCollectStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_if_acmpne_unit_suspended]
    rs_step_blk
    rw [runJvmResFast_getstatic_unit hCleanEnd]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hExtEmit.2.1.trans hInnerStat, rfl⟩

theorem transform_1_invoke_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 5 ≤ d) (hsub : 80 ≤ subFuel) (hf : 20 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (tr : Model.FlowTrace (Model.ResourceState RsVal)) (contVal : JvmVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields))
    (hflow : (fields.find? (fun x => x.fst == "$this_transform")).map Prod.snd = some (.ext (.resFlow tr))) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_invoke_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, contVal)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with
        emitted := hp.emitted ++ (Model.successesFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 5 := ⟨d - 5, by omega⟩
  have hCreateLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "create",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;") =
        some ResourceStateKt_successes__inlined_transform_1_create_prog :=
    hext _ _ rfl
  have hSuspLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invokeSuspend",
        "(Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_invokeSuspend_prog :=
    hext _ _ rfl
  obtain ⟨freshAddr, createSt, hCreateRun, _, hFreshGet, hExtCreate, hCreateHp⟩ :=
    transform_1_create_equiv resolveProg hext (d' + 4) subFuel subFuel (by omega) (by omega) (by omega)
      selfAddr fields (.ext (.resFlow tr)) (.ext .sinkCollector) contVal hp jh hget hflow
  have hCleanCreate : HasRsStaticsClean createSt.jvmHeap := hExtCreate.staticsClean hclean
  obtain ⟨suspSt, hSuspRun, hSuspStat, hSuspHp⟩ :=
    transform_1_invokeSuspend_equiv resolveProg hext (d' + 4) subFuel subFuel (by omega) (by omega) (by omega)
      freshAddr tr hp createSt.jvmHeap hCleanCreate hFreshGet
  have hCreateStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 5) subFuel)
        (.invokevirtual transform1Cls "create"
          "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Lkotlin/coroutines/Continuation;")
        ⟨3, [contVal, .ext .sinkCollector, .heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨4, [.heapRef freshAddr], locs, createSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokevirtual_transform1_create resolveProg (d' + 4) subFuel 3 selfAddr fields _ _ _ _ _ _ hget,
      hCreateLookup]
    dsimp only
    rw [hCreateRun]
    dsimp only
    rw [hCreateHp]
  have hSuspStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 5) subFuel)
        (.invokevirtual transform1Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
        ⟨6, [.ext .unit, .heapRef freshAddr], locs, createSt.jvmHeap, hp⟩ =
      .inl (some ⟨7, [.ext .unit], locs, suspSt.jvmHeap, suspSt.heap⟩) := by
    intro locs
    rw [stepInstr_invokevirtual_transform1_invokeSuspend resolveProg (d' + 4) subFuel 6 freshAddr _ _ _ _ _ _ hFreshGet,
      hSuspLookup]
    dsimp only
    rw [hSuspRun]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 5) subFuel) 20
          ResourceStateKt_successes__inlined_transform_1_invoke_prog 0
          ResourceStateKt_successes__inlined_transform_1_invoke_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, contVal)] hp jh) =
        some (.ext .unit, ⟨7, [.ext .unit],
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, contVal)] hp jh).locals,
          suspSt.jvmHeap, suspSt.heap⟩) := by
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hCreateStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hFreshGet (by decide)]
    rw [runJvmResFast_getstatic_unit hCleanCreate]
    rw [runJvmResFast_of_step _ rfl (by simp) (hSuspStep _) rfl]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hSuspStat.trans hExtCreate.2.1, hSuspHp⟩

theorem transform_1_invoke_1_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 6 ≤ d) (hsub : 80 ≤ subFuel) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance transform1Cls fields))
    (hflow : (fields.find? (fun x => x.fst == "$this_transform")).map Prod.snd = some (.ext (.resFlow tr))) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_successes__inlined_transform_1_invoke_1_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with
        emitted := hp.emitted ++ (Model.successesFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 6 := ⟨d - 6, by omega⟩
  have hInvLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_invoke_prog :=
    hext _ _ rfl
  obtain ⟨invSt, hInvRun, hInvStat, hInvHp⟩ :=
    transform_1_invoke_equiv resolveProg hext (d' + 5) subFuel subFuel (by omega) hsub (by omega)
      selfAddr fields tr (.ext .continuation) hp jh hclean hget hflow
  have hInvStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 6) subFuel)
        (.invokevirtual transform1Cls "invoke"
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨5, [.ext .continuation, .ext .sinkCollector, .heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨6, [.ext .unit], locs, invSt.jvmHeap, invSt.heap⟩) := by
    intro locs
    rw [stepInstr_invokevirtual_transform1_invoke resolveProg (d' + 5) subFuel 5 selfAddr fields _ _ _ _ _ _ hget,
      hInvLookup]
    dsimp only
    rw [hInvRun]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 6) subFuel) 15
          ResourceStateKt_successes__inlined_transform_1_invoke_1_prog 0
          ResourceStateKt_successes__inlined_transform_1_invoke_1_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh) =
        some (.ext .unit, ⟨6, [.ext .unit],
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh).locals,
          invSt.jvmHeap, invSt.heap⟩) := by
    rs_step_blk
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_checkcast_res rfl]
    rw [runJvmResFast_of_step _ rfl (by simp) (hInvStep _) rfl]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun), hInvStat, hInvHp⟩

/-! ### Part 2: End-to-End `ResourceStateKt.successes` and `ResourceStateKt.firstSuccess` -/

theorem successes_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 15 ≤ subFuel) (hf : 20 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ flowAddr blockAddr endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_successes_prog
          (initRsJvmState [(0, .ext (.resFlow tr))] hp jh) =
        some (.heapRef flowAddr, endSt) ∧
      endSt.jvmHeap.get? flowAddr =
        some (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", .heapRef blockAddr)]) ∧
      endSt.jvmHeap.get? blockAddr =
        some (.instance transform1Cls [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hInitLookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "<init>",
        "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V") =
        some ResourceStateKt_successes__inlined_transform_1_init_prog :=
    hext _ _ rfl
  let blockAlloc := jh.alloc (.instance transform1Cls [("label", .i32 0)])
  have hBlockAllocGet : blockAlloc.2.get? blockAlloc.1 = some (.instance transform1Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  obtain ⟨initSt, hInitRun, hInitGet, hInitSz, hInitStat, hInitNe, hInitHp⟩ :=
    transform_1_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) hsub
      blockAlloc.1 [("label", .i32 0)] (.ext (.resFlow tr)) .null hp blockAlloc.2 hBlockAllocGet
  have hInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial transform1Cls "<init>"
          "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)V")
        ⟨11, [.null, .ext (.resFlow tr), .allocRef transform1Cls, .allocRef transform1Cls], locs, jh, hp⟩ =
      .inl (some ⟨12, [.heapRef blockAlloc.1], locs, initSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_transform1 resolveProg (d' + 1) subFuel 11, hInitLookup]
    dsimp only
    rw [hInitRun]
    dsimp only
    rw [hInitHp]
  let flowAlloc := initSt.jvmHeap.alloc
    (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", .heapRef blockAlloc.1)])
  have hFlowGet : flowAlloc.2.get? flowAlloc.1 =
      some (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", .heapRef blockAlloc.1)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hBlockLt : blockAlloc.1 < initSt.jvmHeap.objects.size := get?_some_lt hInitGet
  have hBlockAfterFlow : flowAlloc.2.get? blockAlloc.1 =
      some (.instance transform1Cls [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    rw [(HeapExtends.of_alloc initSt.jvmHeap _).2.2 blockAlloc.1 hBlockLt, hInitGet]; rfl
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 2) subFuel) 20
          ResourceStateKt_successes_prog 0 ResourceStateKt_successes_prog
          (initRsJvmState [(0, .ext (.resFlow tr))] hp jh) =
        some (.heapRef flowAlloc.1, ⟨15, [.heapRef flowAlloc.1],
          Jvm.setLocal (Jvm.setLocal (initRsJvmState [(0, .ext (.resFlow tr))] hp jh).locals
            1 (.ext (.resFlow tr))) 2 (.i32 0),
          flowAlloc.2, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_checkNotNullParam (by rfl)]
    rs_step_blk
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hInitStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hInitGet (by decide)]
    rw [runJvmResFast_flowkt_flow_generic]
    rs_step_blk
    rw [runJvmResFast_areturn_rs]
    rfl
  have hExtAlloc := HeapExtends.of_alloc jh (.instance transform1Cls [("label", .i32 0)])
  have hExtInit : HeapExtends jh initSt.jvmHeap := by
    refine ⟨?_, hInitStat, fun a ha => ?_⟩
    · have : blockAlloc.2.objects.size = jh.objects.size + 1 := by simp [blockAlloc, Jvm.JvmHeap.alloc]
      omega
    · have hne : a ≠ blockAlloc.1 := by
        have : blockAlloc.1 = jh.objects.size := rfl; omega
      rw [hInitNe a hne, hExtAlloc.2.2 a ha]
  exact ⟨flowAlloc.1, blockAlloc.1, _,
    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hFlowGet, hBlockAfterFlow, hExtInit.trans (HeapExtends.of_alloc initSt.jvmHeap _), rfl⟩

theorem successes_collect_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 7 ≤ d) (hsub : 80 ≤ subFuel) (hf : 20 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    ∃ flowAddr endSt jhCol hpCol,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_successes_prog
          (initRsJvmState [(0, .ext (.resFlow tr))] hp jh) =
        some (.heapRef flowAddr, endSt) ∧
      collectRsFlow resolveProg d subFuel endSt.jvmHeap endSt.heap
          (.heapRef flowAddr) (.ext .sinkCollector) (.ext .continuation) =
        some (.ext .unit, jhCol, hpCol) ∧
      hpCol = { hp with
        emitted := hp.emitted ++ (Model.successesFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 7 := ⟨d - 7, by omega⟩
  obtain ⟨flowAddr, blockAddr, endSt, hSucc, hFlowGet, hBlockGet, hExt, hHp⟩ :=
    successes_equiv resolveProg hext (d' + 7) subFuel fuel (by omega) (by omega) hf tr hp jh
  have hClean1 : HasRsStaticsClean endSt.jvmHeap := hExt.staticsClean hclean
  have hInv1Lookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_invoke_1_prog :=
    hext _ _ rfl
  obtain ⟨colSt, hColRun, _, hColHp⟩ :=
    transform_1_invoke_1_equiv resolveProg hext (d' + 6) subFuel subFuel (by omega) hsub (by omega)
      blockAddr [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]
      tr hp endSt.jvmHeap hClean1 hBlockGet rfl
  refine ⟨flowAddr, endSt, colSt.jvmHeap, colSt.heap, hSucc, ?_, hColHp⟩
  rw [collectRsFlow_safeFlow hFlowGet rfl hBlockGet, normalize_transform1, hInv1Lookup, hHp]
  dsimp only
  rw [hColRun]

theorem firstSuccess_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 7 ≤ d) (hsub : 80 ≤ subFuel) (hf : 25 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (headRes : Model.ResourceState RsVal)
    (hhead : Model.firstSuccessModel tr = some headRes)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_firstSuccess_prog
          (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .continuation)] hp jh) =
        some (.ext (.res headRes), endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 7 := ⟨d - 7, by omega⟩
  have hSuccLookup :
      resolveProg ("ResourceStateKt", "successes", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;") =
        some ResourceStateKt_successes_prog :=
    hext _ _ rfl
  obtain ⟨flowAddr, blockAddr, succSt, hSuccRun, hFlowGet, hBlockGet, hExtSucc, hSuccHp⟩ :=
    successes_equiv resolveProg hext (d' + 6) subFuel subFuel (by omega) (by omega) (by omega) tr hp jh
  have hCleanSucc : HasRsStaticsClean succSt.jvmHeap := hExtSucc.staticsClean hclean
  let arrAlloc := succSt.jvmHeap.alloc (.objArray "java/lang/Object" (Array.replicate (2 : UInt32).toNat .null))
  have hArrAddr : arrAlloc.1 = succSt.jvmHeap.objects.size := rfl
  have hExtArr0 : HeapExtends succSt.jvmHeap arrAlloc.2 := HeapExtends.of_alloc succSt.jvmHeap _
  have hArrGet0 : arrAlloc.2.get? arrAlloc.1 =
      some (.objArray "java/lang/Object" (Array.replicate (2 : UInt32).toNat .null)) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  let e0 := (Array.replicate (2 : UInt32).toNat (.null : JvmVal)).set (0 : UInt32).toNat (.str "$this$firstSuccess") (by simp)
  let jhArr1 := arrAlloc.2.set arrAlloc.1 (.objArray "java/lang/Object" e0)
  have hArrGet1 : jhArr1.get? arrAlloc.1 = some (.objArray "java/lang/Object" e0) :=
    Jvm.jvmHeap_get?_set_self hArrGet0
  let e1 := e0.set (1 : UInt32).toNat (.ext (.resFlow tr)) (by simp [e0])
  let jhArr2 := jhArr1.set arrAlloc.1 (.objArray "java/lang/Object" e1)
  have hExtArr : HeapExtends succSt.jvmHeap jhArr2 :=
    (hExtArr0.set_ge (by omega) _).set_ge (by omega) _
  have hCleanArr : HasRsStaticsClean jhArr2 := hExtArr.staticsClean hCleanSucc
  have hFlowGetArr : jhArr2.get? flowAddr =
      some (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", .heapRef blockAddr)]) := by
    rw [hExtArr.2.2 flowAddr (get?_some_lt hFlowGet), hFlowGet]
  have hBlockGetArr : jhArr2.get? blockAddr =
      some (.instance transform1Cls [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    rw [hExtArr.2.2 blockAddr (get?_some_lt hBlockGet), hBlockGet]
  have hInv1Lookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_invoke_1_prog :=
    hext _ _ rfl
  let freshHp : RsHeap := { hp with emitted := [], pendingFailure? := none }
  obtain ⟨colSt, hColRun, hColStat, hColHp⟩ :=
    transform_1_invoke_1_equiv resolveProg hext (d' + 6) subFuel subFuel (by omega) hsub (by omega)
      blockAddr [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]
      tr freshHp jhArr2 hCleanArr hBlockGetArr rfl
  have hSuccStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 7) subFuel)
        (.invokestatic "com/alexvanyo/composelife/resourcestate/ResourceStateKt" "successes"
          "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;")
        ⟨1, [.ext (.resFlow tr)], locs, jh, hp⟩ =
      .inl (some ⟨2, [.heapRef flowAddr], locs, succSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokestatic_successes resolveProg (d' + 6) subFuel 1, hSuccLookup]
    dsimp only
    rw [hSuccRun]
    dsimp only
    rw [hSuccHp]
  have hEmittedHead : ∃ restEm,
      colSt.heap.emitted = .ext (.res headRes) :: restEm := by
    rw [hColHp]
    cases hs : (Model.successesFlow tr).emissions with
    | nil => simp [Model.firstSuccessModel, hs] at hhead
    | cons r rs =>
      simp only [Model.firstSuccessModel, hs, List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      exact ⟨rs.map (fun x => (.ext (.res x) : JvmVal)), by simp [freshHp]⟩
  obtain ⟨restEm, hEmittedEq⟩ := hEmittedHead
  have hRestoreEq : { colSt.heap with emitted := hp.emitted, pendingFailure? := hp.pendingFailure? } = hp := by
    cases hp; simp [hColHp, freshHp]
  have hColEq : collectRsFlow resolveProg (d' + 7) subFuel jhArr2 freshHp
      (.heapRef flowAddr) (.ext .sinkCollector) (.ext .continuation) =
      some (.ext .unit, colSt.jvmHeap, colSt.heap) := by
    rw [collectRsFlow_safeFlow hFlowGetArr rfl hBlockGetArr, normalize_transform1, hInv1Lookup]
    dsimp only
    rw [hColRun]
  have hFirstStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 7) subFuel)
        (.invokestatic "kotlinx/coroutines/flow/FlowKt" "first"
          "(Lkotlinx/coroutines/flow/Flow;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨18, [.ext .continuation, .heapRef flowAddr], locs, jhArr2, hp⟩ =
      .inl (some ⟨19, [.ext (.res headRes)], locs, colSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_flow_first resolveProg (d' + 6) subFuel 18, hColEq]
    dsimp only
    rw [hEmittedEq, hRestoreEq]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 7) subFuel) 25
          ResourceStateKt_firstSuccess_prog 0 ResourceStateKt_firstSuccess_prog
          (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .continuation)] hp jh) =
        some (.ext (.res headRes), ⟨19, [.ext (.res headRes)],
          (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .continuation)] hp jh).locals,
          colSt.jvmHeap, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hSuccStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_anewarray (by decide)]
    rs_step_blk
    rw [runJvmResFast_aastore_obj (by decide) hArrGet0 rfl (by simp)]
    rs_step_blk
    rw [runJvmResFast_aastore_obj (by decide) hArrGet1 rfl (by simp [e0])]
    rs_step_blk
    rw [runJvmResFast_wrapContinuation rfl]
    rw [runJvmResFast_of_step _ rfl (by simp) (hFirstStep _) rfl]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hColStat.trans (hExtArr.2.1.trans hExtSucc.2.1), rfl⟩

theorem firstSuccess_none_traps (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 7 ≤ d) (hsub : 80 ≤ subFuel) (hf : 25 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hnone : Model.firstSuccessModel tr = none)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_firstSuccess_prog
        (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .continuation)] hp jh) = none := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 7 := ⟨d - 7, by omega⟩
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 20 := ⟨fuel - 20, by omega⟩
  have hSuccLookup :
      resolveProg ("ResourceStateKt", "successes", "(Lkotlinx/coroutines/flow/Flow;)Lkotlinx/coroutines/flow/Flow;") =
        some ResourceStateKt_successes_prog :=
    hext _ _ rfl
  obtain ⟨flowAddr, blockAddr, succSt, hSuccRun, hFlowGet, hBlockGet, hExtSucc, hSuccHp⟩ :=
    successes_equiv resolveProg hext (d' + 6) subFuel subFuel (by omega) (by omega) (by omega) tr hp jh
  have hCleanSucc : HasRsStaticsClean succSt.jvmHeap := hExtSucc.staticsClean hclean
  let arrAlloc := succSt.jvmHeap.alloc (.objArray "java/lang/Object" (Array.replicate (2 : UInt32).toNat .null))
  have hArrAddr : arrAlloc.1 = succSt.jvmHeap.objects.size := rfl
  have hExtArr0 : HeapExtends succSt.jvmHeap arrAlloc.2 := HeapExtends.of_alloc succSt.jvmHeap _
  have hArrGet0 : arrAlloc.2.get? arrAlloc.1 =
      some (.objArray "java/lang/Object" (Array.replicate (2 : UInt32).toNat .null)) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  let e0 := (Array.replicate (2 : UInt32).toNat (.null : JvmVal)).set (0 : UInt32).toNat (.str "$this$firstSuccess") (by simp)
  let jhArr1 := arrAlloc.2.set arrAlloc.1 (.objArray "java/lang/Object" e0)
  have hArrGet1 : jhArr1.get? arrAlloc.1 = some (.objArray "java/lang/Object" e0) :=
    Jvm.jvmHeap_get?_set_self hArrGet0
  let e1 := e0.set (1 : UInt32).toNat (.ext (.resFlow tr)) (by simp [e0])
  let jhArr2 := jhArr1.set arrAlloc.1 (.objArray "java/lang/Object" e1)
  have hExtArr : HeapExtends succSt.jvmHeap jhArr2 :=
    (hExtArr0.set_ge (by omega) _).set_ge (by omega) _
  have hCleanArr : HasRsStaticsClean jhArr2 := hExtArr.staticsClean hCleanSucc
  have hFlowGetArr : jhArr2.get? flowAddr =
      some (.instance "kotlinx/coroutines/flow/SafeFlow" [("block", .heapRef blockAddr)]) := by
    rw [hExtArr.2.2 flowAddr (get?_some_lt hFlowGet), hFlowGet]
  have hBlockGetArr : jhArr2.get? blockAddr =
      some (.instance transform1Cls [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]) := by
    rw [hExtArr.2.2 blockAddr (get?_some_lt hBlockGet), hBlockGet]
  have hInv1Lookup :
      resolveProg ("ResourceStateKt$successes$$inlined$transform$1", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_successes__inlined_transform_1_invoke_1_prog :=
    hext _ _ rfl
  let freshHp : RsHeap := { hp with emitted := [], pendingFailure? := none }
  obtain ⟨colSt, hColRun, _, hColHp⟩ :=
    transform_1_invoke_1_equiv resolveProg hext (d' + 6) subFuel subFuel (by omega) hsub (by omega)
      blockAddr [("$this_transform", .ext (.resFlow tr)), ("label", .i32 0)]
      tr freshHp jhArr2 hCleanArr hBlockGetArr rfl
  have hEmittedNil : colSt.heap.emitted = [] := by
    rw [hColHp]
    cases hs : (Model.successesFlow tr).emissions with
    | nil => simp [freshHp]
    | cons _ _ => simp [Model.firstSuccessModel, hs] at hnone
  let st0 := initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .continuation)] hp jh
  have h0 :
      Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 20) ResourceStateKt_firstSuccess_prog st0 =
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 19) ResourceStateKt_firstSuccess_prog
          ⟨1, [.ext (.resFlow tr)], st0.locals, jh, hp⟩ := rfl
  rw [h0, runJvmRes_step_instr _ (by rfl)]
  rw [stepInstr_invokestatic_successes resolveProg (d' + 6) subFuel 1, hSuccLookup]
  dsimp only
  rw [hSuccRun]
  dsimp only
  rw [hSuccHp]
  let metaStk : List JvmVal :=
    [.i32 119, .str "ResourceState.kt", .str "firstSuccess",
     .str "com.alexvanyo.composelife.resourcestate.ResourceStateKt", .heapRef flowAddr]
  have h2 :
      Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 18) ResourceStateKt_firstSuccess_prog
          ⟨2, [.heapRef flowAddr], st0.locals, succSt.jvmHeap, hp⟩ =
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 13) ResourceStateKt_firstSuccess_prog
          ⟨7, .i32 2 :: metaStk, st0.locals, succSt.jvmHeap, hp⟩ := rfl
  rw [h2, runJvmRes_step_instr _ (by rfl), Jvm.stepInstr_anewarray _ _ (by decide)]
  dsimp only
  change Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 12) ResourceStateKt_firstSuccess_prog
      ⟨8, .heapRef arrAlloc.1 :: metaStk, st0.locals, arrAlloc.2, hp⟩ = none
  have h8 :
      Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 12) ResourceStateKt_firstSuccess_prog
          ⟨8, .heapRef arrAlloc.1 :: metaStk, st0.locals, arrAlloc.2, hp⟩ =
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 9) ResourceStateKt_firstSuccess_prog
          ⟨11, .str "$this$firstSuccess" :: .i32 0 :: .heapRef arrAlloc.1 :: .heapRef arrAlloc.1 :: metaStk,
            st0.locals, arrAlloc.2, hp⟩ := rfl
  rw [h8, runJvmRes_step_instr _ (by rfl), Jvm.stepInstr_aastore _ rfl hArrGet0 (by decide) (by simp)]
  dsimp only
  change Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 8) ResourceStateKt_firstSuccess_prog
      ⟨12, .heapRef arrAlloc.1 :: metaStk, st0.locals, jhArr1, hp⟩ = none
  have h12 :
      Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 8) ResourceStateKt_firstSuccess_prog
          ⟨12, .heapRef arrAlloc.1 :: metaStk, st0.locals, jhArr1, hp⟩ =
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 5) ResourceStateKt_firstSuccess_prog
          ⟨15, .ext (.resFlow tr) :: .i32 1 :: .heapRef arrAlloc.1 :: .heapRef arrAlloc.1 :: metaStk,
            st0.locals, jhArr1, hp⟩ := rfl
  rw [h12, runJvmRes_step_instr _ (by rfl), Jvm.stepInstr_aastore _ rfl hArrGet1 (by decide) (by simp [e0])]
  dsimp only
  change Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 4) ResourceStateKt_firstSuccess_prog
      ⟨16, .heapRef arrAlloc.1 :: metaStk, st0.locals, jhArr2, hp⟩ = none
  have h16 :
      Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 4) ResourceStateKt_firstSuccess_prog
          ⟨16, .heapRef arrAlloc.1 :: metaStk, st0.locals, jhArr2, hp⟩ =
        Jvm.runJvmRes (mkRsHooks resolveProg (d' + 7) subFuel) (f' + 2) ResourceStateKt_firstSuccess_prog
          ⟨18, [.ext .continuation, .heapRef flowAddr], st0.locals, jhArr2, hp⟩ := by
    set_option maxRecDepth 4096 in rfl
  rw [h16, runJvmRes_step_instr _ (by rfl)]
  rw [stepInstr_flow_first resolveProg (d' + 6) subFuel 18]
  have hColEq : collectRsFlow resolveProg (d' + 7) subFuel jhArr2 freshHp
      (.heapRef flowAddr) (.ext .sinkCollector) (.ext .continuation) =
      some (.ext .unit, colSt.jvmHeap, colSt.heap) := by
    rw [collectRsFlow_safeFlow hFlowGetArr rfl hBlockGetArr, normalize_transform1, hInv1Lookup]
    dsimp only
    rw [hColRun]
  rw [hColEq]
  dsimp only
  rw [hEmittedNil]

/-! ### Part 3: `ResourceStateKt$asResourceState$$inlined$map$1`, `$1$2`, and `$asResourceState$2` Bytecode Proofs -/

theorem map_1_init_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (flowVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance map1Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState__inlined_map_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance map1Cls
          (("$this_unsafeTransform$inlined", flowVal) ::
            fields.filter (fun (f, _) => f != "$this_unsafeTransform$inlined"))) ∧
      endSt.jvmHeap.objects.size = jh.objects.size ∧
      endSt.jvmHeap.statics = jh.statics ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hgetList : jh.objects.toList[selfAddr]? = some (.instance map1Cls fields) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hget
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map1Cls "$this_unsafeTransform$inlined" flowVal
      jh.objects.toList selfAddr map1Cls fields hgetList (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, jh.statics⟩
  have hget1 : jh1.get? selfAddr =
      some (.instance map1Cls
        (("$this_unsafeTransform$inlined", flowVal) ::
          fields.filter (fun (f, _) => f != "$this_unsafeTransform$inlined"))) := by
    simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself1
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 15
          ResourceStateKt_asResourceState__inlined_map_1_init_prog 0
          ResourceStateKt_asResourceState__inlined_map_1_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal)] hp jh) =
        some (.unit, ⟨5, [], (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal)] hp jh).locals,
          jh1, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_object_init hget1]
    rw [runJvmResFast_vreturn_rs]
    rfl
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hget1, hlen1, rfl, ?_, rfl⟩
  intro a hne
  simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hne

theorem map_1_2_init_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (colVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance map12Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState__inlined_map_1_2_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr =
        some (.instance map12Cls
          (("$this_unsafeFlow", colVal) :: fields.filter (fun (f, _) => f != "$this_unsafeFlow"))) ∧
      endSt.jvmHeap.objects.size = jh.objects.size ∧
      endSt.jvmHeap.statics = jh.statics ∧
      (∀ a, a ≠ selfAddr → endSt.jvmHeap.get? a = jh.get? a) ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hgetList : jh.objects.toList[selfAddr]? = some (.instance map12Cls fields) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hget
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map12Cls "$this_unsafeFlow" colVal
      jh.objects.toList selfAddr map12Cls fields hgetList (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, jh.statics⟩
  have hget1 : jh1.get? selfAddr =
      some (.instance map12Cls
        (("$this_unsafeFlow", colVal) :: fields.filter (fun (f, _) => f != "$this_unsafeFlow"))) := by
    simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself1
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 15
          ResourceStateKt_asResourceState__inlined_map_1_2_init_prog 0
          ResourceStateKt_asResourceState__inlined_map_1_2_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh) =
        some (.unit, ⟨5, [], (initRsJvmState [(0, .heapRef selfAddr), (1, colVal)] hp jh).locals,
          jh1, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_object_init hget1]
    rw [runJvmResFast_vreturn_rs]
    rfl
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hget1, hlen1, rfl, ?_, rfl⟩
  intro a hne
  simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hne

theorem map_1_2_emit_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 90 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (v : RsVal) (contVal : JvmVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance map12Cls fields))
    (hcol : (fields.find? (fun x => x.fst == "$this_unsafeFlow")).map Prod.snd = some (.ext .sinkCollector))
    (hnotCont : Jvm.evalInstanceOf? (mkRsHooks resolveProg d subFuel) jh map121Cls contVal = some false) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState__inlined_map_1_2_emit_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, v.toJvmVal), (2, contVal)] hp jh) =
        some (.ext .unit, endSt) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.success v))] } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hSelfLt : selfAddr < jh.objects.size := get?_some_lt hget
  let cFields0 : List (String × JvmVal) :=
    [("label", .i32 0), ("result", .ext .unit), ("this$0", .heapRef selfAddr), ("completion", contVal)]
  let contAlloc := jh.alloc (.instance map121Cls cFields0)
  have hContGet0 : contAlloc.2.get? contAlloc.1 = some (.instance map121Cls cFields0) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hContAddr : contAlloc.1 = jh.objects.size := rfl
  have hSelfAfterCont : contAlloc.2.get? selfAddr = some (.instance map12Cls fields) := by
    rw [(HeapExtends.of_alloc jh _).2.2 selfAddr hSelfLt, hget]
  have hContInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 1) subFuel)
        (.invokespecial map121Cls "<init>"
          "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2;Lkotlin/coroutines/Continuation;)V")
        ⟨22, [contVal, .heapRef selfAddr, .allocRef map121Cls, .allocRef map121Cls], locs, jh, hp⟩ =
      .inl (some ⟨23, [.heapRef contAlloc.1], locs, contAlloc.2, hp⟩) :=
    fun locs => stepInstr_invokespecial_map121 resolveProg d' subFuel 22 (.heapRef selfAddr) contVal [] locs jh hp
  have hList0 : contAlloc.2.objects.toList[contAlloc.1]? = some (.instance map121Cls cFields0) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hContGet0
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map121Cls "L$0" .null
      contAlloc.2.objects.toList contAlloc.1 map121Cls cFields0 hList0 (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, contAlloc.2.statics⟩
  let cFields1 := ("L$0", .null) :: cFields0.filter (fun (f, _) => f != "L$0")
  obtain ⟨objs2, hu2, hlen2, hself2, hne2⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map121Cls "L$1" .null
      jh1.objects.toList contAlloc.1 map121Cls cFields1 (by simpa [jh1] using hself1) (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, jh1.statics⟩
  let cFields2 := ("L$1", .null) :: cFields1.filter (fun (f, _) => f != "L$1")
  obtain ⟨objs3, hu3, hlen3, hself3, hne3⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map121Cls "L$2" .null
      jh2.objects.toList contAlloc.1 map121Cls cFields2 (by simpa [jh2] using hself2) (by decide)
  let jh3 : Jvm.JvmHeap RsExt := ⟨⟨objs3⟩, jh2.statics⟩
  let cFields3 := ("L$2", .null) :: cFields2.filter (fun (f, _) => f != "L$2")
  obtain ⟨objs4, hu4, hlen4, hself4, hne4⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map121Cls "L$3" .null
      jh3.objects.toList contAlloc.1 map121Cls cFields3 (by simpa [jh3] using hself3) (by decide)
  let jh4 : Jvm.JvmHeap RsExt := ⟨⟨objs4⟩, jh3.statics⟩
  let cFields4 := ("L$3", .null) :: cFields3.filter (fun (f, _) => f != "L$3")
  obtain ⟨objs5, hu5, hlen5, _, hne5⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map121Cls "label" (.i32 1)
      jh4.objects.toList contAlloc.1 map121Cls cFields4 (by simpa [jh4] using hself4) (by decide)
  let jh5 : Jvm.JvmHeap RsExt := ⟨⟨objs5⟩, jh4.statics⟩
  have hClean5 : HasRsStaticsClean jh5 := hclean
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 90
          ResourceStateKt_asResourceState__inlined_map_1_2_emit_prog 0
          ResourceStateKt_asResourceState__inlined_map_1_2_emit_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, v.toJvmVal), (2, contVal)] hp jh) =
        some (.ext .unit, ⟨105, [.ext .unit],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
              (initRsJvmState [(0, .heapRef selfAddr), (1, v.toJvmVal), (2, contVal)] hp jh).locals
              3 (.heapRef contAlloc.1)) 4 (.ext .unit)) 5 (.ext .coroutineSuspended))
            6 (.heapRef contAlloc.1)) 7 v.toJvmVal) 8 (.ext .sinkCollector)) 9 (.i32 0))
            10 (.ext .sinkCollector)) 11 (.heapRef contAlloc.1)) 12 v.toJvmVal) 13 (.i32 0),
          jh5, { hp with emitted := hp.emitted ++ [.ext (.res (.success v))] }⟩) := by
    rs_step_blk
    rw [runJvmResFast_instanceof_false hnotCont]
    rs_branch
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hContInitStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hContGet0 (by decide) rfl]
    rs_step_blk
    rw [runJvmResFast_getCoroutineSuspended]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hContGet0 (by decide) rfl]
    rw [runJvmResFast_tableswitch_zero]
    rs_step_blk
    rw [runJvmResFast_throwOnFailure_unit]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hSelfAfterCont (by decide) hcol]
    rs_step_blk
    rw [runJvmResFast_checkcast_heapRef hContGet0 (by decide)]
    rs_step_blk
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_success_init]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu3]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu4]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu5]
    rw [runJvmResFast_sinkCollector_emit]
    rs_step_blk
    rw [runJvmResFast_if_acmpne_unit_suspended]
    rs_step_blk
    rw [runJvmResFast_getstatic_unit hClean5]
    rw [runJvmResFast_areturn_rs]
    rfl
  refine ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun), ?_, rfl⟩
  have hExtAlloc := HeapExtends.of_alloc jh (.instance map121Cls cFields0)
  have hsz5 : jh5.objects.size = contAlloc.2.objects.size := by
    change objs5.length = contAlloc.2.objects.toList.length
    rw [hlen5, hlen4, hlen3, hlen2, hlen1]
  refine ⟨?_, rfl, ?_⟩
  · dsimp only
    have : contAlloc.2.objects.size = jh.objects.size + 1 := by simp [contAlloc, Jvm.JvmHeap.alloc]
    omega
  · intro a ha
    have hne : a ≠ contAlloc.1 := by omega
    have h5 : jh5.get? a = jh4.get? a := by simpa [jh5, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne5 a hne
    have h4 : jh4.get? a = jh3.get? a := by simpa [jh4, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne4 a hne
    have h3 : jh3.get? a = jh2.get? a := by simpa [jh3, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne3 a hne
    have h2 : jh2.get? a = jh1.get? a := by simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne2 a hne
    have h1 : jh1.get? a = contAlloc.2.get? a := by simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hne
    rw [h5, h4, h3, h2, h1, hExtAlloc.2.2 a ha]

theorem map_1_2_emit_cont_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 90 ≤ fuel)
    (selfAddr contAddr : Nat) (fields contFields : List (String × JvmVal))
    (v : RsVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance map12Cls fields))
    (hcol : (fields.find? (fun x => x.fst == "$this_unsafeFlow")).map Prod.snd = some (.ext .sinkCollector))
    (hcont : jh.get? contAddr = some (.instance map11Cls contFields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState__inlined_map_1_2_emit_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, v.toJvmVal), (2, .heapRef contAddr)] hp jh) =
        some (.ext .unit, endSt) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.success v))] } := by
  have hnotCont : Jvm.evalInstanceOf? (mkRsHooks resolveProg d subFuel) jh map121Cls (.heapRef contAddr) = some false := by
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have his : (mkRsHooks resolveProg (d' + 1) subFuel).isSubtypeOf = rsIsSubtypeOf := rfl
    unfold Jvm.evalInstanceOf?
    dsimp only
    rw [hcont]
    simp only [Option.map, Jvm.HeapObj.matchesType, his]
    decide
  exact map_1_2_emit_equiv resolveProg d subFuel fuel hd hf selfAddr fields v (.heapRef contAddr)
    hp jh hclean hget hcol hnotCont

theorem emitAll_map_1_2_sink (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel : Nat) (hd : 1 ≤ d) (hsub : 90 ≤ subFuel)
    (selfAddr contAddr : Nat) (fields contFields : List (String × JvmVal))
    (vs : List RsVal)
    (jh : Jvm.JvmHeap RsExt) (hp : RsHeap) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance map12Cls fields))
    (hcol : (fields.find? (fun x => x.fst == "$this_unsafeFlow")).map Prod.snd = some (.ext .sinkCollector))
    (hcont : jh.get? contAddr = some (.instance map11Cls contFields)) :
    ∃ jh',
      emitAllWith
        (emitOneUnit (mkRsHooks resolveProg d subFuel) resolveProg subFuel (.heapRef selfAddr) (.heapRef contAddr))
        (vs.map RsVal.toJvmVal) jh hp =
        some (jh', { hp with emitted := hp.emitted ++ vs.map (fun v => (.ext (.res (.success v)) : JvmVal)) }) ∧
      HeapExtends jh jh' := by
  have hEmitLookup :
      resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1$2", "emit",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
        some ResourceStateKt_asResourceState__inlined_map_1_2_emit_prog :=
    hext _ _ rfl
  induction vs generalizing jh hp with
  | nil => exact ⟨jh, by simp [emitAllWith], HeapExtends.refl jh⟩
  | cons v vs ih =>
    have hnotCont : Jvm.evalInstanceOf? (mkRsHooks resolveProg d subFuel) jh map121Cls (.heapRef contAddr) = some false := by
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      have his : (mkRsHooks resolveProg (d' + 1) subFuel).isSubtypeOf = rsIsSubtypeOf := rfl
      unfold Jvm.evalInstanceOf?
      dsimp only
      rw [hcont]
      simp only [Option.map, Jvm.HeapObj.matchesType, his]
      decide
    obtain ⟨endSt, hRun, hExt1, hHp1⟩ :=
      map_1_2_emit_equiv resolveProg d subFuel subFuel hd hsub
        selfAddr fields v (.heapRef contAddr) hp jh hclean hget hcol hnotCont
    have hSelfLt : selfAddr < jh.objects.size := get?_some_lt hget
    have hContLt : contAddr < jh.objects.size := get?_some_lt hcont
    have hget1 : endSt.jvmHeap.get? selfAddr = some (.instance map12Cls fields) := by
      rw [hExt1.2.2 selfAddr hSelfLt, hget]
    have hcont1 : endSt.jvmHeap.get? contAddr = some (.instance map11Cls contFields) := by
      rw [hExt1.2.2 contAddr hContLt, hcont]
    have hclean1 : HasRsStaticsClean endSt.jvmHeap := hExt1.staticsClean hclean
    obtain ⟨jh2, hRest, hExt2⟩ := ih endSt.jvmHeap endSt.heap hclean1 hget1 hcont1
    refine ⟨jh2, ?_, hExt1.trans hExt2⟩
    simp only [List.map_cons, emitAllWith]
    have hstep : emitOneUnit (mkRsHooks resolveProg d subFuel) resolveProg subFuel
        (.heapRef selfAddr) (.heapRef contAddr) v.toJvmVal jh hp =
        some (endSt.jvmHeap, endSt.heap) := by
      dsimp only [emitOneUnit, emitRsCollectorWith]
      rw [hget]
      dsimp only
      rw [normalize_map12]
      rw [hEmitLookup]
      dsimp only
      rw [hRun]
    rw [hstep]
    dsimp only
    rw [hRest, hHp1]
    simp [List.append_assoc]

theorem map_1_collect_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 90 ≤ subFuel) (hf : 90 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (tr : Model.FlowTrace RsVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance map1Cls fields))
    (hflow : (fields.find? (fun x => x.fst == "$this_unsafeTransform$inlined")).map Prod.snd = some (.ext (.flow tr))) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState__inlined_map_1_collect_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh) =
        some (.ext .unit, endSt) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = { hp with
        emitted := hp.emitted ++ tr.emissions.map (fun v => (.ext (.res (.success v)) : JvmVal))
        pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hSelfLt : selfAddr < jh.objects.size := get?_some_lt hget
  have hMap12InitLookup :
      resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1$2", "<init>",
        "(Lkotlinx/coroutines/flow/FlowCollector;)V") =
        some ResourceStateKt_asResourceState__inlined_map_1_2_init_prog :=
    hext _ _ rfl
  let cFields0 : List (String × JvmVal) :=
    [("label", .i32 0), ("result", .ext .unit), ("this$0", .heapRef selfAddr), ("completion", .ext .continuation)]
  let contAlloc := jh.alloc (.instance map11Cls cFields0)
  have hContGet0 : contAlloc.2.get? contAlloc.1 = some (.instance map11Cls cFields0) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hContLt0 : contAlloc.1 < contAlloc.2.objects.size := get?_some_lt hContGet0
  have hSelfAfterCont : contAlloc.2.get? selfAddr = some (.instance map1Cls fields) := by
    rw [(HeapExtends.of_alloc jh _).2.2 selfAddr hSelfLt, hget]
  let colAlloc := contAlloc.2.alloc (.instance map12Cls [("label", .i32 0)])
  have hColAllocGet : colAlloc.2.get? colAlloc.1 = some (.instance map12Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  obtain ⟨colSt, hColRun, hColGet, hColSz, hColStat, hColNe, hColHp⟩ :=
    map_1_2_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) (by omega)
      colAlloc.1 [("label", .i32 0)] (.ext .sinkCollector) hp colAlloc.2 hColAllocGet
  have hColNeCont : contAlloc.1 ≠ colAlloc.1 := by
    have : colAlloc.1 = contAlloc.2.objects.size := rfl; omega
  have hContAfterCol : colSt.jvmHeap.get? contAlloc.1 = some (.instance map11Cls cFields0) := by
    rw [hColNe contAlloc.1 hColNeCont, (HeapExtends.of_alloc contAlloc.2 _).2.2 contAlloc.1 hContLt0, hContGet0]
  have hColInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial map12Cls "<init>" "(Lkotlinx/coroutines/flow/FlowCollector;)V")
        ⟨45, [.ext .sinkCollector, .allocRef map12Cls, .allocRef map12Cls, .ext (.flow tr)], locs, contAlloc.2, hp⟩ =
      .inl (some ⟨46, [.heapRef colAlloc.1, .ext (.flow tr)], locs, colSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_map12 resolveProg (d' + 1) subFuel 45, hMap12InitLookup]
    dsimp only
    rw [hColRun]
    dsimp only
    rw [hColHp]
  have hList0 : colSt.jvmHeap.objects.toList[contAlloc.1]? = some (.instance map11Cls cFields0) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hContAfterCol
  obtain ⟨objs1, hu1, hlen1, hself1, hne1⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map11Cls "L$0" .null
      colSt.jvmHeap.objects.toList contAlloc.1 map11Cls cFields0 hList0 (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, colSt.jvmHeap.statics⟩
  let cFields1 := ("L$0", .null) :: cFields0.filter (fun (f, _) => f != "L$0")
  obtain ⟨objs2, hu2, hlen2, hself2, hne2⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map11Cls "L$1" .null
      jh1.objects.toList contAlloc.1 map11Cls cFields1 (by simpa [jh1] using hself1) (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, jh1.statics⟩
  let cFields2 := ("L$1", .null) :: cFields1.filter (fun (f, _) => f != "L$1")
  obtain ⟨objs3, hu3, hlen3, hself3, hne3⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map11Cls "L$2" .null
      jh2.objects.toList contAlloc.1 map11Cls cFields2 (by simpa [jh2] using hself2) (by decide)
  let jh3 : Jvm.JvmHeap RsExt := ⟨⟨objs3⟩, jh2.statics⟩
  let cFields3 := ("L$2", .null) :: cFields2.filter (fun (f, _) => f != "L$2")
  obtain ⟨objs4, hu4, hlen4, hself4, hne4⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf map11Cls "label" (.i32 1)
      jh3.objects.toList contAlloc.1 map11Cls cFields3 (by simpa [jh3] using hself3) (by decide)
  let jh4 : Jvm.JvmHeap RsExt := ⟨⟨objs4⟩, jh3.statics⟩
  let cFields4 := ("label", .i32 1) :: cFields3.filter (fun (f, _) => f != "label")
  have hContGet4 : jh4.get? contAlloc.1 = some (.instance map11Cls cFields4) := by
    simpa [jh4, cFields4, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself4
  have hColGet4 : jh4.get? colAlloc.1 =
      some (.instance map12Cls [("$this_unsafeFlow", .ext .sinkCollector), ("label", .i32 0)]) := by
    have h4 : jh4.get? colAlloc.1 = jh3.get? colAlloc.1 := by simpa [jh4, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne4 colAlloc.1 hColNeCont.symm
    have h3 : jh3.get? colAlloc.1 = jh2.get? colAlloc.1 := by simpa [jh3, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne3 colAlloc.1 hColNeCont.symm
    have h2 : jh2.get? colAlloc.1 = jh1.get? colAlloc.1 := by simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne2 colAlloc.1 hColNeCont.symm
    have h1 : jh1.get? colAlloc.1 = colSt.jvmHeap.get? colAlloc.1 := by simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 colAlloc.1 hColNeCont.symm
    rw [h4, h3, h2, h1, hColGet]; rfl
  have hExt4 : HeapExtends jh jh4 := by
    have hExtA := HeapExtends.of_alloc jh (.instance map11Cls cFields0)
    have hExtB := HeapExtends.of_alloc contAlloc.2 (.instance map12Cls [("label", .i32 0)])
    refine ⟨?_, ?_, ?_⟩
    · have hsz : jh4.objects.size = colSt.jvmHeap.objects.size := by
        change objs4.length = colSt.jvmHeap.objects.toList.length
        rw [hlen4, hlen3, hlen2, hlen1]
      have hColSz' := hColSz
      have h1 : colAlloc.2.objects.size = contAlloc.2.objects.size + 1 := by simp [colAlloc, Jvm.JvmHeap.alloc]
      have h2 : contAlloc.2.objects.size = jh.objects.size + 1 := by simp [contAlloc, Jvm.JvmHeap.alloc]
      omega
    · rw [show jh4.statics = colSt.jvmHeap.statics from rfl, hColStat]; rfl
    · intro a ha
      have hneC : a ≠ contAlloc.1 := by
        have : contAlloc.1 = jh.objects.size := rfl; omega
      have hneCol : a ≠ colAlloc.1 := by
        have : colAlloc.1 = contAlloc.2.objects.size := rfl
        have : contAlloc.2.objects.size = jh.objects.size + 1 := by simp [contAlloc, Jvm.JvmHeap.alloc]
        omega
      have h4 : jh4.get? a = jh3.get? a := by simpa [jh4, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne4 a hneC
      have h3 : jh3.get? a = jh2.get? a := by simpa [jh3, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne3 a hneC
      have h2 : jh2.get? a = jh1.get? a := by simpa [jh2, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne2 a hneC
      have h1 : jh1.get? a = colSt.jvmHeap.get? a := by simpa [jh1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hne1 a hneC
      rw [h4, h3, h2, h1, hColNe a hneCol, hExtB.2.2 a (Nat.lt_of_lt_of_le ha hExtA.1), hExtA.2.2 a ha]
  have hClean4 : HasRsStaticsClean jh4 := hExt4.staticsClean hclean
  obtain ⟨jh5, hEmitAll, hExt5⟩ :=
    emitAll_map_1_2_sink resolveProg hext (d' + 1) subFuel (by omega) hsub
      colAlloc.1 contAlloc.1 [("$this_unsafeFlow", .ext .sinkCollector), ("label", .i32 0)] cFields4
      tr.emissions jh4 hp hClean4 hColGet4 rfl hContGet4
  have hClean5 : HasRsStaticsClean jh5 := hExt5.staticsClean hClean4
  let hpEnd : RsHeap := {
    hp with
    emitted := hp.emitted ++ tr.emissions.map (fun v => (.ext (.res (.success v)) : JvmVal))
    pendingFailure? := match tr.terminalFailure? with | some t => some t | none => hp.pendingFailure?
  }
  have hCollectStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokeinterface "kotlinx/coroutines/flow/Flow" "collect"
          "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨63, [.heapRef contAlloc.1, .heapRef colAlloc.1, .ext (.flow tr)], locs, jh4, hp⟩ =
      .inl (some ⟨64, [.ext .unit], locs, jh5, hpEnd⟩) := by
    intro locs
    rw [stepInstr_flow_collect resolveProg (d' + 1) subFuel 63, collectRsFlow_succ]
    dsimp only [collectRsFlowWith]
    rw [hEmitAll]
    dsimp only [hpEnd]
    cases htf : tr.terminalFailure? <;> rfl
  have hContInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial map11Cls "<init>"
          "(Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1;Lkotlin/coroutines/Continuation;)V")
        ⟨22, [.ext .continuation, .heapRef selfAddr, .allocRef map11Cls, .allocRef map11Cls], locs, jh, hp⟩ =
      .inl (some ⟨23, [.heapRef contAlloc.1], locs, contAlloc.2, hp⟩) :=
    fun locs => stepInstr_invokespecial_map11 resolveProg (d' + 1) subFuel 22 (.heapRef selfAddr) (.ext .continuation) [] locs jh hp
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 2) subFuel) 90
          ResourceStateKt_asResourceState__inlined_map_1_collect_prog 0
          ResourceStateKt_asResourceState__inlined_map_1_collect_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh) =
        some (.ext .unit, ⟨88, [.ext .unit],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector), (2, .ext .continuation)] hp jh).locals
            3 (.heapRef contAlloc.1)) 4 (.ext .unit)) 5 (.ext .coroutineSuspended))
            6 (.heapRef contAlloc.1)) 7 (.ext .sinkCollector)) 8 (.i32 0),
          jh5, hpEnd⟩) := by
    rs_step_blk
    rw [runJvmResFast_instanceof_false rfl]
    rs_branch
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hContInitStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hContGet0 (by decide) rfl]
    rs_step_blk
    rw [runJvmResFast_getCoroutineSuspended]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hContGet0 (by decide) rfl]
    rw [runJvmResFast_tableswitch_zero]
    rs_step_blk
    rw [runJvmResFast_throwOnFailure_unit]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hSelfAfterCont (by decide) hflow]
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hColInitStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hColGet (by decide)]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu3]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu4]
    rw [runJvmResFast_of_step _ rfl (by simp) (hCollectStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_if_acmpne_unit_suspended]
    rs_step_blk
    rw [runJvmResFast_getstatic_unit hClean5]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hExt4.trans hExt5, rfl⟩

theorem asResourceState_2_init_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 10 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal))
    (contVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance catch2Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState_2_init_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, contVal)] hp jh) =
        some (.unit, endSt) ∧
      endSt.jvmHeap = jh ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  apply exists_run_done _ rfl
  apply runJvmResFast_mono _ hf
  rs_step_blk
  rw [runJvmResFast_suspendLambda_init hget (by decide)]
  rw [runJvmResFast_vreturn_rs]

theorem asResourceState_2_invokeSuspend_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 50 ≤ fuel)
    (selfAddr : Nat) (t : ThrowableModel)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr =
      some (.instance catch2Cls
        [("L$1", .ext (.throwable t)), ("L$0", .ext .sinkCollector), ("label", .i32 0)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState_2_invokeSuspend_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.failure t))] } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  let f0 : List (String × JvmVal) :=
    [("L$1", .ext (.throwable t)), ("L$0", .ext .sinkCollector), ("label", .i32 0)]
  have hList0 : jh.objects.toList[selfAddr]? = some (.instance catch2Cls f0) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hget
  obtain ⟨objs1, hu1, _, hself1, _⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf catch2Cls "L$0" .null
      jh.objects.toList selfAddr catch2Cls f0 hList0 (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, jh.statics⟩
  let f1 := ("L$0", .null) :: f0.filter (fun (f, _) => f != "L$0")
  obtain ⟨objs2, hu2, _, hself2, _⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf catch2Cls "L$1" .null
      jh1.objects.toList selfAddr catch2Cls f1 (by simpa [jh1] using hself1) (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, jh1.statics⟩
  let f2 := ("L$1", .null) :: f1.filter (fun (f, _) => f != "L$1")
  obtain ⟨objs3, hu3, _, _, _⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf catch2Cls "label" (.i32 1)
      jh2.objects.toList selfAddr catch2Cls f2 (by simpa [jh2] using hself2) (by decide)
  let jh3 : Jvm.JvmHeap RsExt := ⟨⟨objs3⟩, jh2.statics⟩
  have hClean3 : HasRsStaticsClean jh3 := hclean
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 1) subFuel) 50
          ResourceStateKt_asResourceState_2_invokeSuspend_prog 0
          ResourceStateKt_asResourceState_2_invokeSuspend_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh) =
        some (.ext .unit, ⟨42, [.ext .unit],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .unit)] hp jh).locals
            2 (.ext .sinkCollector)) 3 (.ext (.throwable t))) 4 (.ext .coroutineSuspended),
          jh3, { hp with emitted := hp.emitted ++ [.ext (.res (.failure t))] }⟩) := by
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_getCoroutineSuspended]
    rs_step_blk
    rw [runJvmResFast_throwOnFailure_unit]
    rs_step_blk
    rw [runJvmResFast_getfield_rs hget (by decide) rfl]
    rw [runJvmResFast_tableswitch_zero]
    rs_step_blk
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_failure_init]
    rs_step_blk
    rw [runJvmResFast_checkcast_heapRef hget (by decide)]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_nullOutSpilled]
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu3]
    rw [runJvmResFast_sinkCollector_emit]
    rs_step_blk
    rw [runJvmResFast_if_acmpne_unit_suspended]
    rs_step_blk
    rw [runJvmResFast_getstatic_unit hClean3]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun), rfl, rfl⟩

theorem asResourceState_2_invoke_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 50 ≤ subFuel) (hf : 20 ≤ fuel)
    (selfAddr : Nat) (t : ThrowableModel) (contVal : JvmVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState_2_invoke_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, contVal)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.failure t))] } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hInitLookup :
      resolveProg ("ResourceStateKt$asResourceState$2", "<init>", "(Lkotlin/coroutines/Continuation;)V") =
        some ResourceStateKt_asResourceState_2_init_prog :=
    hext _ _ rfl
  have hSuspLookup :
      resolveProg ("ResourceStateKt$asResourceState$2", "invokeSuspend", "(Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_asResourceState_2_invokeSuspend_prog :=
    hext _ _ rfl
  let alloc := jh.alloc (.instance catch2Cls [("label", .i32 0)])
  have hAllocGet : alloc.2.get? alloc.1 = some (.instance catch2Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  obtain ⟨initSt, hInitRun, hInitJh, hInitHp⟩ :=
    asResourceState_2_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) (by omega)
      alloc.1 [("label", .i32 0)] contVal hp alloc.2 hAllocGet
  have hInitStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial catch2Cls "<init>" "(Lkotlin/coroutines/Continuation;)V")
        ⟨3, [contVal, .allocRef catch2Cls, .allocRef catch2Cls], locs, jh, hp⟩ =
      .inl (some ⟨4, [.heapRef alloc.1], locs, alloc.2, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_catch2 resolveProg (d' + 1) subFuel 3, hInitLookup]
    dsimp only
    rw [hInitRun]
    dsimp only
    rw [hInitJh, hInitHp]
  have hList0 : alloc.2.objects.toList[alloc.1]? = some (.instance catch2Cls [("label", .i32 0)]) := by
    simpa [Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hAllocGet
  obtain ⟨objs1, hu1, _, hself1, _⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf catch2Cls "L$0" (.ext .sinkCollector)
      alloc.2.objects.toList alloc.1 catch2Cls [("label", .i32 0)] hList0 (by decide)
  let jh1 : Jvm.JvmHeap RsExt := ⟨⟨objs1⟩, alloc.2.statics⟩
  let f1 : List (String × JvmVal) := [("L$0", .ext .sinkCollector), ("label", .i32 0)]
  obtain ⟨objs2, hu2, _, hself2, _⟩ :=
    updateInstanceFieldInList_at_eq rsIsSubtypeOf catch2Cls "L$1" (.ext (.throwable t))
      jh1.objects.toList alloc.1 catch2Cls f1 (by simpa [jh1, f1] using hself1) (by decide)
  let jh2 : Jvm.JvmHeap RsExt := ⟨⟨objs2⟩, jh1.statics⟩
  have hGet2 : jh2.get? alloc.1 =
      some (.instance catch2Cls [("L$1", .ext (.throwable t)), ("L$0", .ext .sinkCollector), ("label", .i32 0)]) := by
    simpa [jh2, f1, Jvm.JvmHeap.get?, jvmHeap_get?_eq_toList] using hself2
  have hClean2 : HasRsStaticsClean jh2 := hclean
  obtain ⟨suspSt, hSuspRun, hSuspStat, hSuspHp⟩ :=
    asResourceState_2_invokeSuspend_equiv resolveProg (d' + 1) subFuel subFuel (by omega) hsub
      alloc.1 t hp jh2 hClean2 hGet2
  have hSuspStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokevirtual catch2Cls "invokeSuspend" "(Ljava/lang/Object;)Ljava/lang/Object;")
        ⟨13, [.ext .unit, .heapRef alloc.1], locs, jh2, hp⟩ =
      .inl (some ⟨14, [.ext .unit], locs, suspSt.jvmHeap, suspSt.heap⟩) := by
    intro locs
    rw [stepInstr_invokevirtual_catch2_invokeSuspend resolveProg (d' + 1) subFuel 13 alloc.1 _ _ _ _ _ _ hGet2,
      hSuspLookup]
    dsimp only
    rw [hSuspRun]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 2) subFuel) 20
          ResourceStateKt_asResourceState_2_invoke_prog 0
          ResourceStateKt_asResourceState_2_invoke_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, contVal)] hp jh) =
        some (.ext .unit, ⟨14, [.ext .unit],
          Jvm.setLocal (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, contVal)] hp jh).locals 4 (.heapRef alloc.1),
          suspSt.jvmHeap, suspSt.heap⟩) := by
    rs_norm_run_args
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hInitStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu1]
    rs_step_blk
    rw [runJvmResFast_putfield_rs hu2]
    rs_step_blk
    rw [runJvmResFast_getstatic_unit hClean2]
    rw [runJvmResFast_of_step _ rfl (by simp) (hSuspStep _) rfl]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun), hSuspStat, hSuspHp⟩

theorem asResourceState_2_invoke_1_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 3 ≤ d) (hsub : 50 ≤ subFuel) (hf : 15 ≤ fuel)
    (selfAddr : Nat) (fields : List (String × JvmVal)) (t : ThrowableModel)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hget : jh.get? selfAddr = some (.instance catch2Cls fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel
          ResourceStateKt_asResourceState_2_invoke_1_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, .ext .continuation)] hp jh) =
        some (.ext .unit, endSt) ∧
      endSt.jvmHeap.statics = jh.statics ∧
      endSt.heap = { hp with emitted := hp.emitted ++ [.ext (.res (.failure t))] } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 3 := ⟨d - 3, by omega⟩
  have hInvLookup :
      resolveProg ("ResourceStateKt$asResourceState$2", "invoke",
        "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
        some ResourceStateKt_asResourceState_2_invoke_prog :=
    hext _ _ rfl
  obtain ⟨invSt, hInvRun, hInvStat, hInvHp⟩ :=
    asResourceState_2_invoke_equiv resolveProg hext (d' + 2) subFuel subFuel (by omega) hsub (by omega)
      selfAddr t (.ext .continuation) hp jh hclean
  have hInvStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 3) subFuel)
        (.invokevirtual catch2Cls "invoke"
          "(Lkotlinx/coroutines/flow/FlowCollector;Ljava/lang/Throwable;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;")
        ⟨7, [.ext .continuation, .ext (.throwable t), .ext .sinkCollector, .heapRef selfAddr], locs, jh, hp⟩ =
      .inl (some ⟨8, [.ext .unit], locs, invSt.jvmHeap, invSt.heap⟩) := by
    intro locs
    rw [stepInstr_invokevirtual_catch2_invoke resolveProg (d' + 2) subFuel 7 selfAddr fields _ _ _ _ _ _ _ hget,
      hInvLookup]
    dsimp only
    rw [hInvRun]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 3) subFuel) 15
          ResourceStateKt_asResourceState_2_invoke_1_prog 0
          ResourceStateKt_asResourceState_2_invoke_1_prog
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, .ext .continuation)] hp jh) =
        some (.ext .unit, ⟨8, [.ext .unit],
          (initRsJvmState [(0, .heapRef selfAddr), (1, .ext .sinkCollector),
            (2, .ext (.throwable t)), (3, .ext .continuation)] hp jh).locals,
          invSt.jvmHeap, invSt.heap⟩) := by
    rs_step_blk
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_checkcast_res rfl]
    rs_step_blk
    rw [runJvmResFast_checkcast_res rfl]
    rw [runJvmResFast_of_step _ rfl (by simp) (hInvStep _) rfl]
    rw [runJvmResFast_areturn_rs]
    rfl
  exact ⟨_, Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun), hInvStat, hInvHp⟩

/-! ### Part 4: End-to-End `ResourceStateKt.asResourceState` and `ResourceStateKt.collectAsState` -/

theorem asResourceState_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 2 ≤ d) (hsub : 15 ≤ subFuel) (hf : 30 ≤ fuel)
    (tr : Model.FlowTrace RsVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ flowAddr mapAddr catchAddr endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_asResourceState_prog
          (initRsJvmState [(0, .ext (.flow tr))] hp jh) =
        some (.heapRef flowAddr, endSt) ∧
      endSt.jvmHeap.get? flowAddr =
        some (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
          [("upstream", .heapRef mapAddr), ("action", .heapRef catchAddr)]) ∧
      endSt.jvmHeap.get? mapAddr =
        some (.instance map1Cls [("$this_unsafeTransform$inlined", .ext (.flow tr)), ("label", .i32 0)]) ∧
      endSt.jvmHeap.get? catchAddr =
        some (.instance catch2Cls [("label", .i32 0)]) ∧
      HeapExtends jh endSt.jvmHeap ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
  have hMapInitLookup :
      resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "<init>", "(Lkotlinx/coroutines/flow/Flow;)V") =
        some ResourceStateKt_asResourceState__inlined_map_1_init_prog :=
    hext _ _ rfl
  have hCatchInitLookup :
      resolveProg ("ResourceStateKt$asResourceState$2", "<init>", "(Lkotlin/coroutines/Continuation;)V") =
        some ResourceStateKt_asResourceState_2_init_prog :=
    hext _ _ rfl
  let mapAlloc := jh.alloc (.instance map1Cls [("label", .i32 0)])
  have hMapAllocGet : mapAlloc.2.get? mapAlloc.1 = some (.instance map1Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  obtain ⟨mapSt, hMapRun, hMapGet, hMapSz, hMapStat, hMapNe, hMapHp⟩ :=
    map_1_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) hsub
      mapAlloc.1 [("label", .i32 0)] (.ext (.flow tr)) hp mapAlloc.2 hMapAllocGet
  have hMapStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial map1Cls "<init>" "(Lkotlinx/coroutines/flow/Flow;)V")
        ⟨16, [.ext (.flow tr), .allocRef map1Cls, .allocRef map1Cls], locs, jh, hp⟩ =
      .inl (some ⟨17, [.heapRef mapAlloc.1], locs, mapSt.jvmHeap, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_map1 resolveProg (d' + 1) subFuel 16, hMapInitLookup]
    dsimp only
    rw [hMapRun]
    dsimp only
    rw [hMapHp]
  let catchAlloc := mapSt.jvmHeap.alloc (.instance catch2Cls [("label", .i32 0)])
  have hCatchAllocGet : catchAlloc.2.get? catchAlloc.1 = some (.instance catch2Cls [("label", .i32 0)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  obtain ⟨catchSt, hCatchRun, hCatchJh, hCatchHp⟩ :=
    asResourceState_2_init_equiv resolveProg (d' + 1) subFuel subFuel (by omega) (by omega)
      catchAlloc.1 [("label", .i32 0)] .null hp catchAlloc.2 hCatchAllocGet
  have hCatchStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 2) subFuel)
        (.invokespecial catch2Cls "<init>" "(Lkotlin/coroutines/Continuation;)V")
        ⟨23, [.null, .allocRef catch2Cls, .allocRef catch2Cls, .heapRef mapAlloc.1], locs, mapSt.jvmHeap, hp⟩ =
      .inl (some ⟨24, [.heapRef catchAlloc.1, .heapRef mapAlloc.1], locs, catchAlloc.2, hp⟩) := by
    intro locs
    rw [stepInstr_invokespecial_catch2 resolveProg (d' + 1) subFuel 23, hCatchInitLookup]
    dsimp only
    rw [hCatchRun]
    dsimp only
    rw [hCatchJh, hCatchHp]
  let flowAlloc := catchAlloc.2.alloc
    (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
      [("upstream", .heapRef mapAlloc.1), ("action", .heapRef catchAlloc.1)])
  have hFlowGet : flowAlloc.2.get? flowAlloc.1 =
      some (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
        [("upstream", .heapRef mapAlloc.1), ("action", .heapRef catchAlloc.1)]) :=
    Jvm.jvmHeap_get?_alloc_self _ _
  have hMapLt : mapAlloc.1 < mapSt.jvmHeap.objects.size := get?_some_lt hMapGet
  have hCatchLt : catchAlloc.1 < catchAlloc.2.objects.size := get?_some_lt hCatchAllocGet
  have hExtCatch := HeapExtends.of_alloc mapSt.jvmHeap (.instance catch2Cls [("label", .i32 0)])
  have hExtFlow := HeapExtends.of_alloc catchAlloc.2
    (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
      [("upstream", .heapRef mapAlloc.1), ("action", .heapRef catchAlloc.1)])
  have hMapAfterFlow : flowAlloc.2.get? mapAlloc.1 =
      some (.instance map1Cls [("$this_unsafeTransform$inlined", .ext (.flow tr)), ("label", .i32 0)]) := by
    rw [(hExtCatch.trans hExtFlow).2.2 mapAlloc.1 hMapLt, hMapGet]; rfl
  have hCatchAfterFlow : flowAlloc.2.get? catchAlloc.1 = some (.instance catch2Cls [("label", .i32 0)]) := by
    rw [hExtFlow.2.2 catchAlloc.1 hCatchLt, hCatchAllocGet]
  have hRun :
      Jvm.runJvmResFast (mkRsHooks resolveProg (d' + 2) subFuel) 30
          ResourceStateKt_asResourceState_prog 0 ResourceStateKt_asResourceState_prog
          (initRsJvmState [(0, .ext (.flow tr))] hp jh) =
        some (.heapRef flowAlloc.1, ⟨26, [.heapRef flowAlloc.1],
          Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal (Jvm.setLocal
            (initRsJvmState [(0, .ext (.flow tr))] hp jh).locals
            1 (.ext (.flow tr))) 2 (.i32 0)) 3 (.ext (.flow tr))) 4 (.i32 0)) 5 (.i32 0),
          flowAlloc.2, hp⟩) := by
    rs_step_blk
    rw [runJvmResFast_checkNotNullParam (by rfl)]
    rs_step_blk
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hMapStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hMapGet (by decide)]
    rs_step_blk
    rw [runJvmResFast_newClass_rs (by decide)]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hCatchStep _) rfl]
    rw [runJvmResFast_checkcast_heapRef hCatchAllocGet (by decide)]
    rw [runJvmResFast_flowkt_catch_generic]
    rw [runJvmResFast_areturn_rs]
    rfl
  have hExtAlloc := HeapExtends.of_alloc jh (.instance map1Cls [("label", .i32 0)])
  have hExtMap : HeapExtends jh mapSt.jvmHeap := by
    refine ⟨?_, hMapStat, fun a ha => ?_⟩
    · have : mapAlloc.2.objects.size = jh.objects.size + 1 := by simp [mapAlloc, Jvm.JvmHeap.alloc]
      omega
    · have hne : a ≠ mapAlloc.1 := by
        have : mapAlloc.1 = jh.objects.size := rfl; omega
      rw [hMapNe a hne, hExtAlloc.2.2 a ha]
  exact ⟨flowAlloc.1, mapAlloc.1, catchAlloc.1, _,
    Jvm.runJvmRes_of_runJvmResFast0 _ _ _ _ _ rfl (runJvmResFast_mono _ hf hRun),
    hFlowGet, hMapAfterFlow, hCatchAfterFlow, hExtMap.trans (hExtCatch.trans hExtFlow), rfl⟩

theorem collect_asResourceState_flow (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel : Nat) (hd : 4 ≤ d) (hsub : 90 ≤ subFuel)
    (flowAddr mapAddr catchAddr : Nat)
    (tr : Model.FlowTrace RsVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh)
    (hFlowGet : jh.get? flowAddr =
      some (.instance "kotlinx/coroutines/flow/FlowKt__ErrorsKt$catch$$inlined$unsafeFlow$1"
        [("upstream", .heapRef mapAddr), ("action", .heapRef catchAddr)]))
    (hMapGet : jh.get? mapAddr =
      some (.instance map1Cls [("$this_unsafeTransform$inlined", .ext (.flow tr)), ("label", .i32 0)]))
    (hCatchGet : jh.get? catchAddr = some (.instance catch2Cls [("label", .i32 0)])) :
    ∃ jhCol hpCol,
      collectRsFlow resolveProg d subFuel jh hp
          (.heapRef flowAddr) (.ext .sinkCollector) (.ext .continuation) =
        some (.ext .unit, jhCol, hpCol) ∧
      jhCol.statics = jh.statics ∧
      hpCol = { hp with
        emitted := hp.emitted ++ (Model.asResourceStateFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := hp.pendingFailure? } := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 4 := ⟨d - 4, by omega⟩
  have hMapColLookup :
      resolveProg ("ResourceStateKt$asResourceState$$inlined$map$1", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;") =
        some ResourceStateKt_asResourceState__inlined_map_1_collect_prog :=
    hext _ _ rfl
  have hCatchInv1Lookup :
      resolveProg ("ResourceStateKt$asResourceState$2", "invoke",
        "(Ljava/lang/Object;Ljava/lang/Object;Ljava/lang/Object;)Ljava/lang/Object;") =
        some ResourceStateKt_asResourceState_2_invoke_1_prog :=
    hext _ _ rfl
  obtain ⟨mapColSt, hMapColRun, hExtMapCol, hMapColHp⟩ :=
    map_1_collect_equiv resolveProg hext (d' + 2) subFuel subFuel (by omega) hsub hsub
      mapAddr [("$this_unsafeTransform$inlined", .ext (.flow tr)), ("label", .i32 0)]
      tr { hp with pendingFailure? := none } jh hclean hMapGet rfl
  have hSubColEq :
      collectRsFlow resolveProg (d' + 3) subFuel jh { hp with pendingFailure? := none }
        (.heapRef mapAddr) (.ext .sinkCollector) (.ext .continuation) =
      some (.ext .unit, mapColSt.jvmHeap, mapColSt.heap) := by
    rw [collectRsFlow_map1 hMapGet, hMapColLookup]
    dsimp only
    rw [hMapColRun]
  cases htf : tr.terminalFailure? with
  | none =>
    refine ⟨mapColSt.jvmHeap, { mapColSt.heap with pendingFailure? := hp.pendingFailure? }, ?_, hExtMapCol.2.1, ?_⟩
    · rw [collectRsFlow_catch hFlowGet rfl rfl, hSubColEq]
      dsimp only
      rw [hMapColHp, htf]
    · rw [hMapColHp]
      simp [Model.asResourceStateFlow, htf, List.map_map]
  | some t =>
    have hCatchLt : catchAddr < jh.objects.size := get?_some_lt hCatchGet
    have hCatchAfterMap : mapColSt.jvmHeap.get? catchAddr = some (.instance catch2Cls [("label", .i32 0)]) := by
      rw [hExtMapCol.2.2 catchAddr hCatchLt, hCatchGet]
    have hClean2 : HasRsStaticsClean mapColSt.jvmHeap := hExtMapCol.staticsClean hclean
    obtain ⟨catchEndSt, hCatchEndRun, hCatchEndStat, hCatchEndHp⟩ :=
      asResourceState_2_invoke_1_equiv resolveProg hext (d' + 3) subFuel subFuel (by omega) (by omega) (by omega)
        catchAddr [("label", .i32 0)] t { mapColSt.heap with pendingFailure? := none }
        mapColSt.jvmHeap hClean2 hCatchAfterMap
    refine ⟨catchEndSt.jvmHeap, { catchEndSt.heap with pendingFailure? := hp.pendingFailure? },
      ?_, hCatchEndStat.trans hExtMapCol.2.1, ?_⟩
    · rw [collectRsFlow_catch hFlowGet rfl rfl, hSubColEq]
      dsimp only
      have hpf : mapColSt.heap.pendingFailure? = some t := by rw [hMapColHp, htf]
      rw [hpf, hCatchAfterMap]
      dsimp only
      rw [normalize_catch2]
      rw [hCatchInv1Lookup]
      dsimp only
      rw [hCatchEndRun]
    · rw [hCatchEndHp, hMapColHp]
      simp [Model.asResourceStateFlow, htf, List.map_append, List.map_map, List.append_assoc]

theorem asResourceState_collect_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel fuel : Nat) (hd : 4 ≤ d) (hsub : 90 ≤ subFuel) (hf : 30 ≤ fuel)
    (tr : Model.FlowTrace RsVal)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    ∃ flowAddr endSt jhCol hpCol,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_asResourceState_prog
          (initRsJvmState [(0, .ext (.flow tr))] hp jh) =
        some (.heapRef flowAddr, endSt) ∧
      collectRsFlow resolveProg d subFuel endSt.jvmHeap endSt.heap
          (.heapRef flowAddr) (.ext .sinkCollector) (.ext .continuation) =
        some (.ext .unit, jhCol, hpCol) ∧
      jhCol.statics = jh.statics ∧
      hpCol = { hp with
        emitted := hp.emitted ++ (Model.asResourceStateFlow tr).emissions.map (fun r => (.ext (.res r) : JvmVal))
        pendingFailure? := hp.pendingFailure? } := by
  obtain ⟨flowAddr, mapAddr, catchAddr, endSt, hAsRes, hFlowGet, hMapGet, hCatchGet, hExt, hHp⟩ :=
    asResourceState_equiv resolveProg hext d subFuel fuel (by omega) (by omega) hf tr hp jh
  have hClean1 : HasRsStaticsClean endSt.jvmHeap := hExt.staticsClean hclean
  obtain ⟨jhCol, hpCol, hCol, hColStat, hHpCol⟩ :=
    collect_asResourceState_flow resolveProg hext d subFuel hd hsub
      flowAddr mapAddr catchAddr tr hp endSt.jvmHeap hClean1 hFlowGet hMapGet hCatchGet
  rw [← hHp] at hCol
  exact ⟨flowAddr, endSt, jhCol, hpCol, hAsRes, hCol, hColStat.trans hExt.2.1, hHpCol⟩

theorem collectAsState_general_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 40 ≤ fuel)
    (flowVal : JvmVal) (hnn : flowVal.isNull = false)
    (rs : List (Model.ResourceState RsVal))
    (changed : UInt32) (hp : RsHeap) (jh jhCol : Jvm.JvmHeap RsExt) (hpCol : RsHeap)
    (hclean : HasRsStaticsClean jh)
    (hCol : collectRsFlow resolveProg d subFuel jh { hp with emitted := [], pendingFailure? := none }
      flowVal (.ext .sinkCollector) (.ext .continuation) = some (.ext .unit, jhCol, hpCol))
    (hColEm : hpCol.emitted = rs.map (fun r => (.ext (.res r) : JvmVal)))
    (hColPf : hpCol.pendingFailure? = none)
    (hColClos : hpCol.closures = hp.closures)
    (hColTrace : hpCol.traceEnabled = hp.traceEnabled) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_collectAsState_prog
          (initRsJvmState [(0, flowVal), (1, .ext .composer), (2, .i32 changed)] hp jh) =
        some (.ext (.composeState (rs.getLast?.getD .loading)), endSt) ∧
      endSt.jvmHeap = jhCol ∧
      endSt.heap = hp := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hRestore : { hpCol with emitted := hp.emitted, pendingFailure? := hp.pendingFailure? } = hp := by
    cases hpCol; cases hp; simp at hColClos hColTrace; simp [hColClos, hColTrace]
  have hCallStep : ∀ (locs : Nat → JvmVal),
      Jvm.stepInstr (mkRsHooks resolveProg (d' + 1) subFuel)
        (.invokestatic "androidx/compose/runtime/SnapshotStateKt" "collectAsState"
          "(Lkotlinx/coroutines/flow/Flow;Ljava/lang/Object;Lkotlin/coroutines/CoroutineContext;Landroidx/compose/runtime/SnapshotMutationPolicy;Landroidx/compose/runtime/Composer;II)Landroidx/compose/runtime/State;")
        ⟨25, [.i32 6, .i32 (48 ||| (14 &&& changed)), .ext .composer, .null, .null,
          .ext (.res .loading), flowVal], locs, jh, hp⟩ =
      .inl (some ⟨26, [.ext (.composeState (rs.getLast?.getD .loading))], locs, jhCol, hp⟩) := by
    intro locs
    rw [stepInstr_collectAsState resolveProg d' subFuel 25, hCol]
    dsimp only
    rw [hColPf, hColEm, hRestore]
    cases hgl : rs.getLast? with
    | none =>
      have hnil : rs = [] := List.getLast?_eq_none_iff.mp hgl
      subst hnil; rfl
    | some lastRes =>
      have hmapLast : (rs.map (fun r => (.ext (.res r) : JvmVal))).getLast? = some (.ext (.res lastRes)) := by
        rw [List.getLast?_map, hgl]; rfl
      rw [hmapLast]; rfl
  cases htr : hp.traceEnabled with
  | false =>
    apply exists_run_done _ rfl
    apply runJvmResFast_mono _ hf
    rs_step_blk
    rw [runJvmResFast_checkNotNullParam hnn]
    rs_step_blk
    rw [runJvmResFast_composer_markerStart]
    rs_step_blk
    rw [runJvmResFast_composer_isTrace, htr]
    rs_branch
    rs_step_blk
    rw [runJvmResFast_getstatic_loading hclean]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hCallStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_composer_isTrace, htr]
    rs_branch
    rs_step_blk
    rw [runJvmResFast_composer_markerEnd]
    rs_step_blk
    rw [runJvmResFast_areturn_rs]
    all_goals try rfl
  | true =>
    apply exists_run_done _ rfl
    apply runJvmResFast_mono _ hf
    rs_step_blk
    rw [runJvmResFast_checkNotNullParam hnn]
    rs_step_blk
    rw [runJvmResFast_composer_markerStart]
    rs_step_blk
    rw [runJvmResFast_composer_isTrace, htr]
    rs_branch
    rs_step_blk
    rw [runJvmResFast_composer_traceStart]
    rs_step_blk
    rw [runJvmResFast_getstatic_loading hclean]
    rs_step_blk
    rw [runJvmResFast_of_step _ rfl (by simp) (hCallStep _) rfl]
    rs_step_blk
    rw [runJvmResFast_composer_isTrace, htr]
    rs_branch
    rs_step_blk
    rw [runJvmResFast_composer_traceEnd]
    rs_step_blk
    rw [runJvmResFast_composer_markerEnd]
    rs_step_blk
    rw [runJvmResFast_areturn_rs]
    all_goals try rfl

theorem collectAsState_equiv (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 40 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (hNoFail : tr.terminalFailure? = none)
    (changed : UInt32) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hclean : HasRsStaticsClean jh) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_collectAsState_prog
          (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .composer), (2, .i32 changed)] hp jh) =
        some (.ext (.composeState (Model.collectAsStateModel tr)), endSt) ∧
      endSt.jvmHeap = jh ∧ endSt.heap = hp := by
  have hCol := collectRsFlow_resFlow_sinkCollector resolveProg d subFuel tr jh
    { hp with emitted := [], pendingFailure? := none } (.ext .continuation)
  rw [hNoFail] at hCol
  exact collectAsState_general_equiv resolveProg d subFuel fuel hd hf (.ext (.resFlow tr)) rfl
    tr.emissions changed hp jh jh _ hclean hCol rfl rfl rfl rfl

theorem collectAsState_terminalFailure_traps (resolveProg : (String × String × String) → Option (List JvmInstr))
    (d subFuel fuel : Nat) (hd : 1 ≤ d) (hf : 40 ≤ fuel)
    (tr : Model.FlowTrace (Model.ResourceState RsVal))
    (err : Model.ThrowableModel) (hFail : tr.terminalFailure? = some err)
    (changed : UInt32) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hclean : HasRsStaticsClean jh) :
    Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) fuel ResourceStateKt_collectAsState_prog
        (initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .composer), (2, .i32 changed)] hp jh) = none := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 40 := ⟨fuel - 40, by omega⟩
  have hCol := collectRsFlow_resFlow_sinkCollector resolveProg (d' + 1) subFuel tr jh
    { hp with emitted := [], pendingFailure? := none } (.ext .continuation)
  rw [hFail] at hCol
  cases hp with
  | mk closures te em pf =>
    cases te with
    | false =>
      let st0 := initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .composer), (2, .i32 changed)]
        ⟨closures, false, em, pf⟩ jh
      have hStep1 :
          Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 40) ResourceStateKt_collectAsState_prog st0 =
            Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 30) ResourceStateKt_collectAsState_prog
              ⟨15, [.ext (.resFlow tr)], st0.locals, jh, ⟨closures, false, em, pf⟩⟩ := rfl
      rw [hStep1, runJvmRes_step_instr _ (by rfl)]
      have hGS :
          Jvm.stepInstr (mkRsHooks resolveProg (d' + 1) subFuel)
            (.getstatic "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" "INSTANCE"
              "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;")
            ⟨15, [.ext (.resFlow tr)], st0.locals, jh, ⟨closures, false, em, pf⟩⟩ =
          .inl (some ⟨16, [.ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh,
            ⟨closures, false, em, pf⟩⟩) := by
        dsimp only [Jvm.stepInstr]
        rw [hclean.1]; rfl
      rw [hGS]
      dsimp only
      have hStep2 :
          Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 29) ResourceStateKt_collectAsState_prog
              ⟨16, [.ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh, ⟨closures, false, em, pf⟩⟩ =
            Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 20) ResourceStateKt_collectAsState_prog
              ⟨25, [.i32 6, .i32 (48 ||| (14 &&& changed)), .ext .composer, .null, .null,
                .ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh, ⟨closures, false, em, pf⟩⟩ := rfl
      rw [hStep2, runJvmRes_step_instr _ (by rfl)]
      rw [stepInstr_collectAsState resolveProg d' subFuel 25, hCol]
    | true =>
      let st0 := initRsJvmState [(0, .ext (.resFlow tr)), (1, .ext .composer), (2, .i32 changed)]
        ⟨closures, true, em, pf⟩ jh
      have hStep1 :
          Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 40) ResourceStateKt_collectAsState_prog st0 =
            Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 25) ResourceStateKt_collectAsState_prog
              ⟨15, [.ext (.resFlow tr)], st0.locals, jh, ⟨closures, true, em, pf⟩⟩ := rfl
      rw [hStep1, runJvmRes_step_instr _ (by rfl)]
      have hGS :
          Jvm.stepInstr (mkRsHooks resolveProg (d' + 1) subFuel)
            (.getstatic "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" "INSTANCE"
              "Lcom/alexvanyo/composelife/resourcestate/ResourceState$Loading;")
            ⟨15, [.ext (.resFlow tr)], st0.locals, jh, ⟨closures, true, em, pf⟩⟩ =
          .inl (some ⟨16, [.ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh,
            ⟨closures, true, em, pf⟩⟩) := by
        dsimp only [Jvm.stepInstr]
        rw [hclean.1]; rfl
      rw [hGS]
      dsimp only
      have hStep2 :
          Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 24) ResourceStateKt_collectAsState_prog
              ⟨16, [.ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh, ⟨closures, true, em, pf⟩⟩ =
            Jvm.runJvmRes (mkRsHooks resolveProg (d' + 1) subFuel) (f' + 15) ResourceStateKt_collectAsState_prog
              ⟨25, [.i32 6, .i32 (48 ||| (14 &&& changed)), .ext .composer, .null, .null,
                .ext (.res .loading), .ext (.resFlow tr)], st0.locals, jh, ⟨closures, true, em, pf⟩⟩ := rfl
      rw [hStep2, runJvmRes_step_instr _ (by rfl)]
      rw [stepInstr_collectAsState resolveProg d' subFuel 25, hCol]

theorem asResourceState_then_collectAsState_equiv
    (resolveProg : (String × String × String) → Option (List JvmInstr))
    (hext : ExtendsRsProgs resolveProg)
    (d subFuel : Nat) (hd : 4 ≤ d) (hsub : 90 ≤ subFuel)
    (tr : Model.FlowTrace RsVal) (changed : UInt32)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) (hclean : HasRsStaticsClean jh) :
    ∃ flowAddr e1 e2,
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) 30 ResourceStateKt_asResourceState_prog
          (initRsJvmState [(0, .ext (.flow tr))] hp jh) =
        some (.heapRef flowAddr, e1) ∧
      Jvm.runJvmRes (mkRsHooks resolveProg d subFuel) 40 ResourceStateKt_collectAsState_prog
          (initRsJvmState [(0, .heapRef flowAddr), (1, .ext .composer), (2, .i32 changed)]
            e1.heap e1.jvmHeap) =
        some (.ext (.composeState (Model.collectAsStateModel (Model.asResourceStateFlow tr))), e2) := by
  obtain ⟨flowAddr, mapAddr, catchAddr, e1, hAsRes, hFlowGet, hMapGet, hCatchGet, hExt1, hHp1⟩ :=
    asResourceState_equiv resolveProg hext d subFuel 30 (by omega) (by omega) (Nat.le_refl _) tr hp jh
  have hClean1 : HasRsStaticsClean e1.jvmHeap := hExt1.staticsClean hclean
  obtain ⟨jhC, hpC, hColC, _, hHpC⟩ :=
    collect_asResourceState_flow resolveProg hext d subFuel hd hsub
      flowAddr mapAddr catchAddr tr { hp with emitted := [], pendingFailure? := none }
      e1.jvmHeap hClean1 hFlowGet hMapGet hCatchGet
  obtain ⟨e2, h2, -, -⟩ := collectAsState_general_equiv resolveProg d subFuel 40 (by omega) (Nat.le_refl _)
    (.heapRef flowAddr) rfl (Model.asResourceStateFlow tr).emissions changed hp e1.jvmHeap jhC hpC
    hClean1 hColC (by rw [hHpC]; rfl) (by rw [hHpC]) (by rw [hHpC]) (by rw [hHpC])
  rw [← hHp1] at h2
  exact ⟨flowAddr, e1, e2, hAsRes, h2⟩

end ResourceState.KotlinJvmVerification

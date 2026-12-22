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
import ComposeLife.ResourceState.Contract
import KotlinJvmBytecode

namespace ResourceState.KotlinJvmVerification
open ResourceState.JvmVerification
open ResourceState.KotlinJvmBytecode
open ResourceState.Model

private def clsLoading : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Loading"
private def clsSuccess : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Success"
private def clsFailure : String := "com/alexvanyo/composelife/resourcestate/ResourceState$Failure"
private def clsMap1Cont : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$1"
private def clsMap12Cont : String :=
  "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2$1"

/-- Self-contained hooks for `ResourceState$Loading`, `ResourceState$Success`,
`ResourceState$Failure`, and the two `asResourceState$$inlined$map$1` `ContinuationImpl` classes. -/
def mkRsTypesHooks
    (hashObj : JvmVal → UInt32 := fun _ => 0)
    (fmtThrowable : ThrowableModel → String := fun _ => "Throwable")
    (collectResult : JvmVal := .ext .unit)
    (emitResult : JvmVal := .ext .unit) : Jvm.JvmHooks RsExt RsHeap where
  beqExt := beqRsExt
  beqRefExt := beqRefRsExt
  isSubtypeOf := rsIsSubtypeOf
  checkInstanceOf := checkRsInstanceOf
  checkCast := checkRsCast
  resolveStatic := resolveRsStatic
  formatConcatArgExt := fun _ _ v =>
    match v with
    | .ext (.throwable t) => some (fmtThrowable t)
    | .ext .unit => some "kotlin.Unit"
    | .ext (.res .loading) => some "Loading"
    | _ => none
  stepNewClass st cls :=
    let (addr, h') := st.jvmHeap.alloc (.instance cls [])
    .inl (some { st with pc := st.pc + 1, stack := .heapRef addr :: st.stack, jvmHeap := h' })
  stepInvokeSpecial st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "<init>", "()V", .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance _ _) => .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "kotlin/coroutines/jvm/internal/ContinuationImpl", "<init>", "(Lkotlin/coroutines/Continuation;)V",
        _cont :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance objCls _) =>
        if rsIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" then
          .inl (some { st with pc := st.pc + 1, stack := rest })
        else .inr none
      | _ => .inr none
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Loading", "<init>", "()V",
        .heapRef addr :: rest =>
      match st.jvmHeap.get? addr with
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" _) =>
        .inl (some { st with pc := st.pc + 1, stack := rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "<init>", "(Ljava/lang/Object;)V",
        val :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, val with
      | _, .null => .inr none
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" _), _ =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance clsSuccess [("value", val)])
        })
      | _, _ => .inr none
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure", "<init>", "(Ljava/lang/Throwable;)V",
        val :: .heapRef addr :: rest =>
      match st.jvmHeap.get? addr, val with
      | _, .null => .inr none
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _), _ =>
        .inl (some {
          st with
          pc := st.pc + 1
          stack := rest
          jvmHeap := st.jvmHeap.set addr (.instance clsFailure [("throwable", val)])
        })
      | _, _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeVirtual st cls method desc :=
    match cls, method, desc, st.stack with
    | "java/lang/Object", "hashCode", "()I", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (hashObj v) :: rest })
    | "java/lang/Throwable", "hashCode", "()I", v :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .i32 (hashObj v) :: rest })
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Success", "copy",
        "(Ljava/lang/Object;)Lcom/alexvanyo/composelife/resourcestate/ResourceState$Success;",
        val :: .heapRef _selfAddr :: rest =>
      match val with
      | .null => .inr none
      | _ =>
        let (newAddr, jh') := st.jvmHeap.alloc (.instance clsSuccess [("value", val)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/resourcestate/ResourceState$Failure", "copy",
        "(Ljava/lang/Throwable;)Lcom/alexvanyo/composelife/resourcestate/ResourceState$Failure;",
        val :: .heapRef _selfAddr :: rest =>
      match val with
      | .null => .inr none
      | _ =>
        let (newAddr, jh') := st.jvmHeap.alloc (.instance clsFailure [("throwable", val)])
        .inl (some { st with pc := st.pc + 1, stack := .heapRef newAddr :: rest, jvmHeap := jh' })
    | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1", "collect",
        "(Lkotlinx/coroutines/flow/FlowCollector;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _col :: .heapRef flowAddr :: rest =>
      match st.jvmHeap.get? flowAddr with
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1" _) =>
        .inl (some { st with pc := st.pc + 1, stack := collectResult :: rest })
      | _ => .inr none
    | "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2", "emit",
        "(Ljava/lang/Object;Lkotlin/coroutines/Continuation;)Ljava/lang/Object;",
        _cont :: _val :: .heapRef colAddr :: rest =>
      match st.jvmHeap.get? colAddr with
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2" _) =>
        .inl (some { st with pc := st.pc + 1, stack := emitResult :: rest })
      | _ => .inr none
    | _, _, _, _ => .inr none
  stepInvokeStatic st cls method desc :=
    match cls, method, desc, st.stack with
    | "kotlin/jvm/internal/Intrinsics", "areEqual", "(Ljava/lang/Object;Ljava/lang/Object;)Z",
        .ext (.throwable t2) :: .ext (.throwable t1) :: rest =>
      .inl (some { st with pc := st.pc + 1, stack := .bool (t1 == t2) :: rest })
    | _, _, _, _ => .inr none

private theorem step_object_init_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {cls : String} {fields : List (String × JvmVal)}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.invokespecial "java/lang/Object" "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (match jh.get? addr with
    | some (.instance _ _) => Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : JvmState))
    | _ => Sum.inr none) = _
  rw [hget]

private theorem step_loading_init_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {fields : List (String × JvmVal)}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance clsLoading fields)) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.invokespecial clsLoading "<init>" "()V")
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (match jh.get? addr with
    | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Loading" _) =>
      Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : JvmState))
    | _ => Sum.inr none) = _
  rw [hget]; rfl

local instance (hashObj : JvmVal → UInt32) (fmtThrowable : ThrowableModel → String)
    (collectResult emitResult : JvmVal) :
    Jvm.HasDefaultIsZero (mkRsTypesHooks hashObj fmtThrowable collectResult emitResult) := ⟨rfl⟩

private theorem evalResBranchInstrCons_if_acmpne_heapRef {Ext Heap : Type}
    (hooks : Jvm.JvmHooks Ext Heap) (f1 : Nat) (prog : List JvmInstr) (pc target : Nat)
    (rest : List JvmInstr) (pc0 a b : Nat) (stk : List (Jvm.JvmVal Ext))
    (locs : Nat → Jvm.JvmVal Ext) (jh : Jvm.JvmHeap Ext) (hp : Heap) :
    Jvm.evalResBranchInstrCons hooks f1 prog pc (.if_acmpne target) rest
        ⟨pc0, .heapRef b :: .heapRef a :: stk, locs, jh, hp⟩ =
      if a != b then
        Jvm.runJvmResFast hooks f1 prog target (prog.drop target) ⟨target, stk, locs, jh, hp⟩
      else
        Jvm.runJvmResFast hooks f1 prog (pc + 1) rest ⟨pc + 1, stk, locs, jh, hp⟩ := by
  simp [Jvm.evalResBranchInstrCons, Jvm.isBranchInstr, Jvm.dispatchBranch, Jvm.JvmVal.refEq?]

private theorem step_getfield_gen {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {pc addr : Nat} {cls field desc : String} {fields : List (String × Jvm.JvmVal Ext)}
    {v : Jvm.JvmVal Ext} {rest : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext}
    {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  dsimp only
  rw [hget]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, hfind]

private theorem step_getfield_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {cls field desc : String} {fields : List (String × JvmVal)} {v : JvmVal}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.getfield cls field desc)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) :=
  step_getfield_gen _ hget hfind

private theorem step_instanceof_gen {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {pc addr : Nat} {objCls cls : String} {fields : List (String × Jvm.JvmVal Ext)}
    {rest : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext}
    {jh : Jvm.JvmHeap Ext} {hp : Heap} {b : Bool}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = b) :
    Jvm.stepInstr hooks (.instanceof cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 (if b then 1 else 0) :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  dsimp only
  rw [hget]
  dsimp only [Option.map, Jvm.HeapObj.matchesType]
  rw [hsub]

private theorem step_instanceof_same_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {cls : String} {fields : List (String × JvmVal)}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.instanceof cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .i32 1 :: rest, locs, jh, hp⟩) :=
  step_instanceof_gen _ hget (by rw [beq_self_eq_true, Bool.true_or, Bool.true_or])

private theorem step_checkcast_gen {Ext Heap : Type} (hooks : Jvm.JvmHooks Ext Heap)
    {pc addr : Nat} {cls : String} {fields : List (String × Jvm.JvmVal Ext)}
    {rest : List (Jvm.JvmVal Ext)} {locs : Nat → Jvm.JvmVal Ext}
    {jh : Jvm.JvmHeap Ext} {hp : Heap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr hooks (.checkcast cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  dsimp only
  rw [hget]
  dsimp only [Jvm.HeapObj.matchesType]
  simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]

private theorem step_checkcast_same_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {cls : String} {fields : List (String × JvmVal)}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.checkcast cls)
      ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) :=
  step_checkcast_gen _ hget

private theorem step_cont_super_init_rs {hashObj fmtT collectRes emitRes}
    {pc addr : Nat} {objCls : String} {fields : List (String × JvmVal)} {contVal : JvmVal}
    {rest : List JvmVal} {locs : Nat → JvmVal} {jh : Jvm.JvmHeap RsExt} {hp : RsHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : rsIsSubtypeOf objCls "kotlin/coroutines/jvm/internal/ContinuationImpl" = true) :
    Jvm.stepInstr (mkRsTypesHooks hashObj fmtT collectRes emitRes)
      (.invokespecial "kotlin/coroutines/jvm/internal/ContinuationImpl" "<init>"
        "(Lkotlin/coroutines/Continuation;)V")
      ⟨pc, contVal :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (match jh.get? addr with
    | some (.instance c _) =>
      if rsIsSubtypeOf c "kotlin/coroutines/jvm/internal/ContinuationImpl" then
        Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : JvmState))
      else Sum.inr none
    | _ => Sum.inr none) = _
  rw [hget]
  simp only [hsub, ↓reduceIte]

private theorem jvmHeap_getStatic_setStatic_same_rs (h : Jvm.JvmHeap RsExt) (c f : String) (v : JvmVal) :
    (h.setStatic c f v).getStatic? c f = some v := by
  simp [Jvm.JvmHeap.getStatic?, Jvm.JvmHeap.setStatic]

/-! ### `ResourceState$Loading` (5 methods) -/

theorem resourceState_loading_init_equiv
    (selfAddr : Nat) (fields : List (String × JvmVal)) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsLoading fields)) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Loading_init_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_object_init_rs hget) rfl]
  jvm_auto_step

theorem resourceState_loading_toString_equiv (selfVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Loading_toString_prog
        (initRsJvmState [(0, selfVal)] hp jh) = some (.str "Loading", endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem resourceState_loading_hashCode_equiv (selfVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Loading_hashCode_prog
        (initRsJvmState [(0, selfVal)] hp jh) = some (.i32 2352812646, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step

theorem resourceState_loading_equals_same_equiv
    (selfAddr : Nat) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Loading_equals_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef selfAddr)] hp jh) =
        some (.i32 1, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
  rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
    evalResBranchInstrCons_if_acmpne_heapRef]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  jvm_auto_step

theorem resourceState_loading_equals_other_equiv
    (selfAddr otherAddr : Nat) (hne : selfAddr ≠ otherAddr) (otherCls : String)
    (otherFields : List (String × JvmVal)) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hother : jh.get? otherAddr = some (.instance otherCls otherFields))
    (hnotLoading : otherCls ≠ clsLoading)
    (hsub : rsIsSubtypeOf otherCls clsLoading = false) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Loading_equals_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh) =
        some (.i32 0, endSt) := by
  have hbneAddr : (selfAddr != otherAddr) = true := bne_iff_ne.mpr hne
  have hbeqCls : (clsLoading == otherCls) = false := beq_false_of_ne (Ne.symm hnotLoading)
  have hinst :
      Jvm.stepInstr mkRsTypesHooks (.instanceof clsLoading)
        ⟨6, [.heapRef otherAddr], (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals,
          jh, hp⟩ =
        .inl (some ⟨7, [.i32 0], (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh).locals,
          jh, hp⟩) :=
    step_instanceof_gen mkRsTypesHooks hother (by
      show (clsLoading == otherCls || clsLoading == "java/lang/Object" || rsIsSubtypeOf otherCls clsLoading) = false
      rw [hbeqCls, hsub]; rfl)
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
  rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
    evalResBranchInstrCons_if_acmpne_heapRef]
  simp only [hbneAddr, ↓reduceIte]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hinst rfl]
  jvm_auto_step

theorem resourceState_loading_clinit_equiv (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Loading_clinit_prog
        (initRsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsLoading "INSTANCE" = some (.heapRef jh.objects.size) := by
  have hget := Jvm.jvmHeap_get?_alloc_self jh (.instance clsLoading [])
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_loading_init_rs hget) rfl]
    jvm_auto_step
  · exact jvmHeap_getStatic_setStatic_same_rs _ _ _ _

/-! ### `ResourceState$Success` (9 methods) -/

theorem resourceState_success_init_equiv
    (v : String) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsSuccess [])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Success_init_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .str v)] hp jh0) = some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsSuccess [("value", .str v)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsSuccess [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsSuccess []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsSuccess [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := mkRsTypesHooks)
    (pc := 7) (cls := clsSuccess) (field := "value") (desc := "Ljava/lang/Object;")
    (v := .str v) (rest := [])
    (locs := (initRsJvmState [(0, .heapRef selfAddr), (1, .str v)] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 4; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_object_init_rs hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hput rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem resourceState_success_getValue_equiv
    (selfAddr : Nat) (v : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsSuccess [("value", v)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Success_getValue_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (v, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_success_component1_equiv
    (selfAddr : Nat) (v : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsSuccess [("value", v)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Success_component1_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (v, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_success_copy_equiv
    (selfVal : JvmVal) (v : String) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Success_copy_prog
        (initRsJvmState [(0, selfVal), (1, .str v)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsSuccess [("value", .str v)]) := by
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsSuccess [])
  have hinit :
      Jvm.stepInstr mkRsTypesHooks (.invokespecial clsSuccess "<init>" "(Ljava/lang/Object;)V")
        ⟨6, [.str v, .heapRef jh.objects.size, .heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .str v)] hp jh).locals,
          (jh.alloc (.instance clsSuccess [])).2, hp⟩ =
        .inl (some ⟨7, [.heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .str v)] hp jh).locals,
          (jh.alloc (.instance clsSuccess [])).2.set jh.objects.size (.instance clsSuccess [("value", .str v)]),
          hp⟩) := by
    change (match (jh.alloc (.instance clsSuccess [])).2.get? jh.objects.size, (Jvm.JvmVal.str v : JvmVal) with
      | _, .null => Sum.inr none
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Success" _), _ =>
        Sum.inl (some (⟨7, [.heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .str v)] hp jh).locals,
          (jh.alloc (.instance clsSuccess [])).2.set jh.objects.size (.instance clsSuccess [("value", .str v)]),
          hp⟩ : JvmState))
      | _, _ => Sum.inr none) = _
    rw [hget0]; rfl
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hinit rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem resourceState_success_copy_default_equiv
    (selfAddr : Nat) (origVal newVal : String) (mask : UInt32)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsSuccess [("value", .str origVal)])) :
    let expected := if (mask &&& 1) == 0 then newVal else origVal
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Success_copy_default_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .str newVal), (2, .i32 mask)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size = some (.instance clsSuccess [("value", .str expected)]) := by
  dsimp only
  by_cases hm : ((mask &&& 1) == 0) = true
  · simp only [hm, ↓reduceIte]
    jvm_to_fast
    · dsimp only [initRsJvmState, Jvm.initJvmState]
      jvm_auto_step 3; dsimp only
      rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
        Jvm.evalResBranchInstrCons_ifeq]
      simp only [hm, ↓reduceIte]
      jvm_auto_step
    · exact Jvm.jvmHeap_get?_alloc_self jh _
  · have hmf : ((mask &&& 1) == 0) = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [initRsJvmState, Jvm.initJvmState]
      jvm_auto_step 3; dsimp only
      rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
        Jvm.evalResBranchInstrCons_ifeq]
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
      jvm_auto_step
    · exact Jvm.jvmHeap_get?_alloc_self jh _

theorem resourceState_success_toString_equiv
    (selfAddr : Nat) (s : String) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsSuccess [("value", .str s)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Success_toString_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.str ("Success(value=" ++ s ++ ")"), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_success_hashCode_equiv
    (hashObj : JvmVal → UInt32) (selfAddr : Nat) (v : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsSuccess [("value", v)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks hashObj) 10 ResourceState_Success_hashCode_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.i32 (hashObj v), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkRsTypesHooks hashObj) rfl (by simp)
    (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_success_equals_equiv
    (selfAddr otherAddr : Nat) (hne : selfAddr ≠ otherAddr) (s1 s2 : String)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (h1 : jh.get? selfAddr = some (.instance clsSuccess [("value", .str s1)]))
    (h2 : jh.get? otherAddr = some (.instance clsSuccess [("value", .str s2)])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 30 ResourceState_Success_equals_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh) =
        some (.i32 (if s1 == s2 then 1 else 0), endSt) := by
  have hbneAddr : (selfAddr != otherAddr) = true := bne_iff_ne.mpr hne
  by_cases hseq : (s1 == s2) = true
  · simp only [hseq, ↓reduceIte]
    jvm_to_fast
    dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
      evalResBranchInstrCons_if_acmpne_heapRef]
    simp only [hbneAddr, ↓reduceIte]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_instanceof_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_checkcast_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h1 rfl) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h2 rfl) rfl]
    jvm_auto_step 1; dsimp only [Jvm.JvmVal.beqVal]
    simp only [hseq]
    jvm_auto_step
  · have hsf : (s1 == s2) = false := Bool.eq_false_iff.mpr hseq
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
      evalResBranchInstrCons_if_acmpne_heapRef]
    simp only [hbneAddr, ↓reduceIte]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_instanceof_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_checkcast_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h1 rfl) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h2 rfl) rfl]
    jvm_auto_step 1; dsimp only [Jvm.JvmVal.beqVal]
    simp only [hsf]
    jvm_auto_step

theorem resourceState_success_clinit_equiv (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 5 ResourceState_Success_clinit_prog
        (initRsJvmState [] hp jh) = some (.unit, endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step

/-! ### `ResourceState$Failure` (9 methods) -/

theorem resourceState_failure_init_equiv
    (t : ThrowableModel) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsFailure [])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Failure_init_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.throwable t))] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t))]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsFailure [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsFailure []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsFailure [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := mkRsTypesHooks)
    (pc := 7) (cls := clsFailure) (field := "throwable") (desc := "Ljava/lang/Throwable;")
    (v := .ext (.throwable t)) (rest := [])
    (locs := (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.throwable t))] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 4; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_object_init_rs hget0) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hput rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem resourceState_failure_getThrowable_equiv
    (selfAddr : Nat) (t : ThrowableModel) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t))])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Failure_getThrowable_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.ext (.throwable t), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_failure_component1_equiv
    (selfAddr : Nat) (t : ThrowableModel) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t))])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Failure_component1_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) = some (.ext (.throwable t), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_failure_copy_equiv
    (selfVal : JvmVal) (t : ThrowableModel) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Failure_copy_prog
        (initRsJvmState [(0, selfVal), (1, .ext (.throwable t))] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsFailure [("throwable", .ext (.throwable t))]) := by
  have hget0 := Jvm.jvmHeap_get?_alloc_self jh (.instance clsFailure [])
  have hinit :
      Jvm.stepInstr mkRsTypesHooks (.invokespecial clsFailure "<init>" "(Ljava/lang/Throwable;)V")
        ⟨6, [.ext (.throwable t), .heapRef jh.objects.size, .heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .ext (.throwable t))] hp jh).locals,
          (jh.alloc (.instance clsFailure [])).2, hp⟩ =
        .inl (some ⟨7, [.heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .ext (.throwable t))] hp jh).locals,
          (jh.alloc (.instance clsFailure [])).2.set jh.objects.size
            (.instance clsFailure [("throwable", .ext (.throwable t))]),
          hp⟩) := by
    change (match (jh.alloc (.instance clsFailure [])).2.get? jh.objects.size,
        (Jvm.JvmVal.ext (.throwable t) : JvmVal) with
      | _, .null => Sum.inr none
      | some (.instance "com/alexvanyo/composelife/resourcestate/ResourceState$Failure" _), _ =>
        Sum.inl (some (⟨7, [.heapRef jh.objects.size],
          (initRsJvmState [(0, selfVal), (1, .ext (.throwable t))] hp jh).locals,
          (jh.alloc (.instance clsFailure [])).2.set jh.objects.size
            (.instance clsFailure [("throwable", .ext (.throwable t))]),
          hp⟩ : JvmState))
      | _, _ => Sum.inr none) = _
    rw [hget0]; rfl
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 6; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hinit rfl]
    jvm_auto_step
  · exact Jvm.jvmHeap_get?_set_self hget0

theorem resourceState_failure_copy_default_equiv
    (selfAddr : Nat) (origT newT : ThrowableModel) (mask : UInt32)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable origT))])) :
    let expected := if (mask &&& 1) == 0 then newT else origT
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 20 ResourceState_Failure_copy_default_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .ext (.throwable newT)), (2, .i32 mask)] hp jh) =
        some (.heapRef jh.objects.size, endSt) ∧
      endSt.jvmHeap.get? jh.objects.size =
        some (.instance clsFailure [("throwable", .ext (.throwable expected))]) := by
  dsimp only
  by_cases hm : ((mask &&& 1) == 0) = true
  · simp only [hm, ↓reduceIte]
    jvm_to_fast
    · dsimp only [initRsJvmState, Jvm.initJvmState]
      jvm_auto_step 3; dsimp only
      rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
        Jvm.evalResBranchInstrCons_ifeq]
      simp only [hm, ↓reduceIte]
      jvm_auto_step
    · exact Jvm.jvmHeap_get?_alloc_self jh _
  · have hmf : ((mask &&& 1) == 0) = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    · dsimp only [initRsJvmState, Jvm.initJvmState]
      jvm_auto_step 3; dsimp only
      rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
        Jvm.evalResBranchInstrCons_ifeq]
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      jvm_auto_step 1; dsimp only
      rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs hget rfl) rfl]
      jvm_auto_step
    · exact Jvm.jvmHeap_get?_alloc_self jh _

theorem resourceState_failure_toString_equiv
    (fmtT : ThrowableModel → String) (selfAddr : Nat) (t : ThrowableModel)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t))])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks (fmtThrowable := fmtT)) 10 ResourceState_Failure_toString_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.str ("Failure(throwable=" ++ fmtT t ++ ")"), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkRsTypesHooks (fmtThrowable := fmtT)) rfl (by simp)
    (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_failure_hashCode_equiv
    (hashObj : JvmVal → UInt32) (selfAddr : Nat) (t : ThrowableModel)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (hget : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t))])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks hashObj) 10 ResourceState_Failure_hashCode_prog
        (initRsJvmState [(0, .heapRef selfAddr)] hp jh) =
        some (.i32 (hashObj (.ext (.throwable t))), endSt) := by
  jvm_to_fast
  dsimp only [initRsJvmState, Jvm.initJvmState]
  jvm_auto_step 1; dsimp only
  rw [Jvm.runJvmResFast_step_of_stepInstr (mkRsTypesHooks hashObj) rfl (by simp)
    (step_getfield_rs hget rfl) rfl]
  jvm_auto_step

theorem resourceState_failure_equals_equiv
    (selfAddr otherAddr : Nat) (hne : selfAddr ≠ otherAddr) (t1 t2 : ThrowableModel)
    (hp : RsHeap) (jh : Jvm.JvmHeap RsExt)
    (h1 : jh.get? selfAddr = some (.instance clsFailure [("throwable", .ext (.throwable t1))]))
    (h2 : jh.get? otherAddr = some (.instance clsFailure [("throwable", .ext (.throwable t2))])) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 30 ResourceState_Failure_equals_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, .heapRef otherAddr)] hp jh) =
        some (.i32 (if t1 == t2 then 1 else 0), endSt) := by
  have hbneAddr : (selfAddr != otherAddr) = true := bne_iff_ne.mpr hne
  by_cases hteq : (t1 == t2) = true
  · simp only [hteq, ↓reduceIte]
    jvm_to_fast
    dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
      evalResBranchInstrCons_if_acmpne_heapRef]
    simp only [hbneAddr, ↓reduceIte]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_instanceof_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_checkcast_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h1 rfl) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [hteq]
    jvm_auto_step
  · have htf : (t1 == t2) = false := Bool.eq_false_iff.mpr hteq
    simp only [htf, Bool.false_eq_true, ↓reduceIte]
    jvm_to_fast
    dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only [List.foldl, setLocal]; simp only [Nat.zero_ne_one, ↓reduceIte]
    rw [Jvm.runJvmResFast_at_branch_cons mkRsTypesHooks _ _ _ _ _ _ rfl,
      evalResBranchInstrCons_if_acmpne_heapRef]
    simp only [hbneAddr, ↓reduceIte]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_instanceof_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_checkcast_same_rs h2) rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h1 rfl) rfl]
    jvm_auto_step 1; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) (step_getfield_rs h2 rfl) rfl]
    jvm_auto_step 1; dsimp only
    simp only [htf]
    jvm_auto_step

theorem resourceState_failure_clinit_equiv (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Failure_clinit_prog
        (initRsJvmState [] hp jh) = some (.unit, endSt) ∧
      endSt.jvmHeap.getStatic? clsFailure "$stable" = some (.i32 8) := by
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step
  · exact jvmHeap_getStatic_setStatic_same_rs _ _ _ _

/-! ### `ResourceStateKt$asResourceState$$inlined$map$1$1` & `$1$2$1` (4 methods) -/

theorem asResourceState_map1_cont_init_equiv
    (flowVal contVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsMap1Cont [])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceStateKt_asResourceState__inlined_map_1_1_init_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsMap1Cont [("this$0", flowVal)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsMap1Cont [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsMap1Cont []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsMap1Cont [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := mkRsTypesHooks)
    (pc := 2) (cls := clsMap1Cont) (field := "this$0")
    (desc := "Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1;")
    (v := flowVal) (rest := [])
    (locs := (initRsJvmState [(0, .heapRef selfAddr), (1, flowVal), (2, contVal)] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  have hget1 : (jh0.set selfAddr (.instance clsMap1Cont [("this$0", flowVal)])).get? selfAddr =
      some (.instance clsMap1Cont [("this$0", flowVal)]) := Jvm.jvmHeap_get?_set_self hget0
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hput rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp)
      (step_cont_super_init_rs hget1 (by decide)) rfl]
    jvm_auto_step
  · exact hget1

theorem asResourceState_map1_cont_invokeSuspend_equiv
    (collectRes resVal : JvmVal) (lbl : UInt32) (hp : RsHeap) :
    let jh0 := (({} : Jvm.JvmHeap RsExt).alloc
      (.instance "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1" [])).2
    let jh1 := (jh0.alloc (.instance clsMap1Cont
      [("label", .i32 lbl), ("result", .ext .unit), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks (collectResult := collectRes)) 25
        ResourceStateKt_asResourceState__inlined_map_1_1_invokeSuspend_prog
        (initRsJvmState [(0, .heapRef 1), (1, resVal)] hp jh1) =
        some (collectRes, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsMap1Cont
        [("label", .i32 (lbl ||| 2147483648)), ("result", resVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

theorem asResourceState_map12_cont_init_equiv
    (colVal contVal : JvmVal) (hp : RsHeap) (jh : Jvm.JvmHeap RsExt) :
    let selfAddr := jh.objects.size
    let jh0 := (jh.alloc (.instance clsMap12Cont [])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceStateKt_asResourceState__inlined_map_1_2_1_init_prog
        (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh0) =
        some (.unit, endSt) ∧
      endSt.jvmHeap.get? selfAddr = some (.instance clsMap12Cont [("this$0", colVal)]) := by
  dsimp only
  let selfAddr := jh.objects.size
  let jh0 := (jh.alloc (.instance clsMap12Cont [])).2
  have hget0 : jh0.get? selfAddr = some (.instance clsMap12Cont []) :=
    Jvm.jvmHeap_get?_alloc_self jh (.instance clsMap12Cont [])
  have hput := Jvm.stepInstr_putfield_instance (hooks := mkRsTypesHooks)
    (pc := 2) (cls := clsMap12Cont) (field := "this$0")
    (desc := "Lcom/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2;")
    (v := colVal) (rest := [])
    (locs := (initRsJvmState [(0, .heapRef selfAddr), (1, colVal), (2, contVal)] hp jh0).locals)
    (hp := hp) hget0 (by decide)
  have hget1 : (jh0.set selfAddr (.instance clsMap12Cont [("this$0", colVal)])).get? selfAddr =
      some (.instance clsMap12Cont [("this$0", colVal)]) := Jvm.jvmHeap_get?_set_self hget0
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp) hput rfl]
    jvm_auto_step 2; dsimp only
    rw [Jvm.runJvmResFast_step_of_stepInstr mkRsTypesHooks rfl (by simp)
      (step_cont_super_init_rs hget1 (by decide)) rfl]
    jvm_auto_step
  · exact hget1

theorem asResourceState_map12_cont_invokeSuspend_equiv
    (emitRes resVal : JvmVal) (lbl : UInt32) (hp : RsHeap) :
    let jh0 := (({} : Jvm.JvmHeap RsExt).alloc
      (.instance "com/alexvanyo/composelife/resourcestate/ResourceStateKt$asResourceState$$inlined$map$1$2" [])).2
    let jh1 := (jh0.alloc (.instance clsMap12Cont
      [("label", .i32 lbl), ("result", .ext .unit), ("this$0", .heapRef 0)])).2
    ∃ endSt,
      Jvm.runJvmRes (mkRsTypesHooks (emitResult := emitRes)) 25
        ResourceStateKt_asResourceState__inlined_map_1_2_1_invokeSuspend_prog
        (initRsJvmState [(0, .heapRef 1), (1, resVal)] hp jh1) =
        some (emitRes, endSt) ∧
      endSt.jvmHeap.get? 1 = some (.instance clsMap12Cont
        [("label", .i32 (lbl ||| 2147483648)), ("result", resVal), ("this$0", .heapRef 0)]) := by
  dsimp only
  jvm_to_fast
  · dsimp only [initRsJvmState, Jvm.initJvmState]; jvm_auto_step
  · rfl

/-- Cross-module contract discharge for `ResourceState.{Loading, Success, Failure}` dispatch. -/
theorem resourceState_satisfies_contract :
    ComposeLife.ResourceState.Contract.ResourceStateCalleeContract
      (fun t => (.ext (.throwable t) : JvmVal))
      (fun jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Loading_clinit_prog
          (initRsJvmState [] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfVal jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Loading_toString_prog
          (initRsJvmState [(0, selfVal)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfAddr jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Success_getValue_prog
          (initRsJvmState [(0, .heapRef selfAddr)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfVal v jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Success_copy_prog
          (initRsJvmState [(0, selfVal), (1, .str v)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfAddr jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 10 ResourceState_Failure_getThrowable_prog
          (initRsJvmState [(0, .heapRef selfAddr)] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap))
      (fun selfVal t jh hp =>
        (Jvm.runJvmRes (mkRsTypesHooks) 15 ResourceState_Failure_copy_prog
          (initRsJvmState [(0, selfVal), (1, .ext (.throwable t))] hp jh)).map fun (v, st') => (v, st'.jvmHeap, st'.heap)) where
  loadingClinit := by
    intro jh hp
    rcases resourceState_loading_clinit_equiv hp jh with ⟨endSt, hrun, hstat⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun], hstat⟩
  loadingToString := by
    intro selfVal jh hp
    rcases resourceState_loading_toString_equiv selfVal hp jh with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩
  successGetValue := by
    intro selfAddr v jh hp hget
    rcases resourceState_success_getValue_equiv selfAddr v hp jh hget with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩
  successCopy := by
    intro selfVal v jh hp
    rcases resourceState_success_copy_equiv selfVal v hp jh with ⟨endSt, hrun, hget⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun], hget⟩
  failureGetThrowable := by
    intro selfAddr t jh hp hget
    rcases resourceState_failure_getThrowable_equiv selfAddr t hp jh hget with ⟨endSt, hrun⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun]⟩
  failureCopy := by
    intro selfVal t jh hp
    rcases resourceState_failure_copy_equiv selfVal t hp jh with ⟨endSt, hrun, hget⟩
    exact ⟨endSt.jvmHeap, endSt.heap, by simp [hrun], hget⟩

end ResourceState.KotlinJvmVerification

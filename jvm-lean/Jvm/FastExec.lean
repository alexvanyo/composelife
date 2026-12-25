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

import Jvm.Semantics

namespace Jvm

theorem signExtend_and_mask (x : UInt32) :
    ({ toBitVec := BitVec.signExtend 64 x.toBitVec } : UInt64) &&& 4294967295 = x.toUInt64 := by
  apply UInt64.toBitVec_inj.mp
  change (BitVec.signExtend 64 x.toBitVec &&& 4294967295#64) = BitVec.setWidth 64 x.toBitVec
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  by_cases hi : i < 64
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    by_cases h : i < 32
    · have ht : (4294967295 % 2 ^ 64).testBit i = true := by
        have : 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h
      simp [hi, h, ht]
    · have ht : (4294967295 % 2 ^ 64).testBit i = false := by
        have : 4294967295 % 2 ^ 64 = 2 ^ 32 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false h
      have hx : x.toBitVec.getLsbD i = false := by
        simp only [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toBitVec.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hi, h, ht, hx]
  · simp [hi]

theorem coerceInI32_of_le (v lo hi : UInt32) (h1 : lo.toNat ≤ v.toNat) (h2 : v.toNat ≤ hi.toNat)
    (h3 : hi.toNat < 2 ^ 31) : coerceInI32 v lo hi = v := by
  dsimp [coerceInI32]
  have hlt1 : v.toBitVec.slt lo.toBitVec = false := by
    rw [BitVec.slt_eq_ult]
    have hm1 : v.toBitVec.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
    have hm2 : lo.toBitVec.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
    simp [hm1, hm2, BitVec.ult]; omega
  have hlt2 : hi.toBitVec.slt v.toBitVec = false := by
    rw [BitVec.slt_eq_ult]
    have hm1 : v.toBitVec.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
    have hm2 : hi.toBitVec.msb = false := by rw [BitVec.msb_eq_toNat]; simp; omega
    simp [hm1, hm2, BitVec.ult]; omega
  simp [hlt1, hlt2]

@[simp] theorem compareUnsigned_slt' (a b : UInt32) :
    (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.slt 0#32 = decide (a < b) := by
  by_cases h1 : a == b <;> by_cases h2 : a < b <;> simp [h1, h2]
  have hab : a = b := LawfulBEq.eq_of_beq h1; subst hab; exact Nat.lt_irrefl _ h2

@[simp] theorem compareUnsigned_sle' (a b : UInt32) :
    (if a == b then (0 : UInt32) else if a < b then 4294967295 else 1).toBitVec.sle 0#32 = decide (a ≤ b) := by
  by_cases h1 : a == b <;> by_cases h2 : a < b <;> simp [h1, h2]
  · have hab : a = b := LawfulBEq.eq_of_beq h1; subst hab; exact Nat.le_refl _
  · have hab : a = b := LawfulBEq.eq_of_beq h1; subst hab; exact Nat.le_refl _
  · exact Nat.le_of_lt h2
  · have hne : a ≠ b := fun h => h1 (beq_iff_eq.mpr h)
    have hne' : a.toBitVec.toNat ≠ b.toBitVec.toNat :=
      fun h => hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    change ¬ (a.toBitVec.toNat < b.toBitVec.toNat) at h2
    change b.toBitVec.toNat < a.toBitVec.toNat
    omega

def isBranchInstr : JvmInstr → Bool
  | .ifeq _ | .ifne _ | .iflt _ | .ifle _ | .ifgt _ | .ifge _
  | .ifnull _ | .ifnonnull _ | .if_icmpeq _ | .if_icmpne _ | .if_icmplt _
  | .if_icmpge _ | .if_icmpgt _ | .if_icmple _ | .if_acmpeq _ | .if_acmpne _
  | .tableswitch _ _ _ | .lookupswitch _ _ | .goto _ => true
  | _ => false

/-- Dispatches a branch instruction at `pc` on `stack` directly to `onTaken` or `onFallthrough`
so symbolic conditions stay outside `Option` and reduce definitionally (`rfl`). -/
@[inline] def dispatchBranch {Ext Heap α : Type} (hooks : JvmHooks Ext Heap) (_pc : Nat)
    (instr : JvmInstr) (stack : List (JvmVal Ext))
    (onTaken : Nat → List (JvmVal Ext) → Option α)
    (onFallthrough : List (JvmVal Ext) → Option α) : Option α :=
  match instr with
  | .goto target => onTaken target stack
  | .ifeq target =>
    match stack with
    | v :: s =>
      match hooks.isZero? v with
      | some c => if c then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .ifne target =>
    match stack with
    | v :: s =>
      match hooks.isZero? v with
      | some c => if c then onFallthrough s else onTaken target s
      | none => none
    | _ => none
  | .iflt target =>
    match stack with
    | v :: s =>
      match v.asI32? with
      | some iv => if iv.toBitVec.slt 0#32 then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .ifle target =>
    match stack with
    | v :: s =>
      match v.asI32? with
      | some iv => if iv.toBitVec.sle 0#32 then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .ifgt target =>
    match stack with
    | v :: s =>
      match v.asI32? with
      | some iv => if (0#32).slt iv.toBitVec then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .ifge target =>
    match stack with
    | v :: s =>
      match v.asI32? with
      | some iv => if (0#32).sle iv.toBitVec then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .ifnull target =>
    match stack with
    | v :: s => if v.isNull then onTaken target s else onFallthrough s
    | _ => none
  | .ifnonnull target =>
    match stack with
    | v :: s => if !v.isNull then onTaken target s else onFallthrough s
    | _ => none
  | .if_icmpeq target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if av == bv then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_icmpne target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if !(av == bv) then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_icmplt target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if av.toBitVec.slt bv.toBitVec then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_icmpge target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if bv.toBitVec.sle av.toBitVec then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_icmpgt target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if bv.toBitVec.slt av.toBitVec then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_icmple target =>
    match stack with
    | b :: a :: s =>
      match a.asI32?, b.asI32? with
      | some av, some bv => if av.toBitVec.sle bv.toBitVec then onTaken target s else onFallthrough s
      | _, _ => none
    | _ => none
  | .if_acmpeq target =>
    match stack with
    | b :: a :: s =>
      match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
      | some c => if c then onTaken target s else onFallthrough s
      | none => none
    | _ => none
  | .if_acmpne target =>
    match stack with
    | b :: a :: s =>
      match JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
      | some c => if c then onFallthrough s else onTaken target s
      | none => none
    | _ => none
  | .tableswitch low targets defaultTarget =>
    match stack with
    | key :: s =>
      match key.asI32? with
      | some kv => onTaken (tableswitchTarget kv low targets defaultTarget) s
      | none => none
    | _ => none
  | .lookupswitch cases defaultTarget =>
    match stack with
    | key :: s =>
      match key.asI32? with
      | some kv => onTaken (lookupswitchTarget kv cases defaultTarget) s
      | none => none
    | _ => none
  | _ => none

/-- Evaluates a branch instruction at `pc` on `stack`, returning `some (taken, nextPc, nextStack)`. -/
def evalBranchTarget {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (pc : Nat)
    (instr : JvmInstr) (stack : List (JvmVal Ext)) : Option (Bool × Nat × List (JvmVal Ext)) :=
  dispatchBranch hooks pc instr stack
    (fun target s => some (true, target, s))
    (fun s => some (false, pc + 1, s))

private theorem dispatchBranch_eq_evalBranchTarget {Ext Heap α : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (instr : JvmInstr) (stack : List (JvmVal Ext))
    (onTaken : Nat → List (JvmVal Ext) → Option α)
    (onFallthrough : List (JvmVal Ext) → Option α) :
    dispatchBranch hooks pc instr stack onTaken onFallthrough =
      match evalBranchTarget hooks pc instr stack with
      | some (true, target, s) => onTaken target s
      | some (false, _, s) => onFallthrough s
      | none => none := by
  cases instr <;> simp [dispatchBranch, evalBranchTarget] <;>
    rcases stack with _ | ⟨v0, s0⟩ <;> try rfl
  all_goals first
  | ((split <;> rfl); done)
  | ((cases h0 : hooks.isZero? v0 <;> simp [h0] <;> try (split <;> rfl)); done)
  | ((cases h0 : v0.asI32? <;> simp [h0] <;> try (split <;> rfl)); done)
  | (rcases s0 with _ | ⟨v1, s⟩ <;> try dsimp <;> first
    | rfl
    | ((cases h1 : v1.asI32? with
        | none => simp
        | some _ => cases h0 : v0.asI32? with
          | none => simp
          | some _ => simp; split <;> rfl); done)
    | ((cases h1 : JvmVal.refEq? hooks.beqRefExt v1 v0 hooks.extDisjointFromHeap <;> simp <;> try (split <;> rfl)); done))

private theorem dispatchBranch_map {Ext Heap α β : Type} (hooks : JvmHooks Ext Heap) (pc : Nat)
    (instr : JvmInstr) (stack : List (JvmVal Ext)) (f : α → β)
    (onTaken : Nat → List (JvmVal Ext) → Option α)
    (onFallthrough : List (JvmVal Ext) → Option α) :
    (dispatchBranch hooks pc instr stack onTaken onFallthrough).map f =
      dispatchBranch hooks pc instr stack (fun t s => (onTaken t s).map f) (fun s => (onFallthrough s).map f) := by
  rw [dispatchBranch_eq_evalBranchTarget, dispatchBranch_eq_evalBranchTarget]
  cases evalBranchTarget hooks pc instr stack with
  | none => rfl
  | some x =>
    rcases x with ⟨b, t, s⟩
    cases b <;> rfl

private theorem evalBranchTarget_false_pc {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {pc : Nat} {instr : JvmInstr} {stack : List (JvmVal Ext)} {nextPc : Nat} {s' : List (JvmVal Ext)}
    (hev : evalBranchTarget hooks pc instr stack = some (false, nextPc, s')) :
    nextPc = pc + 1 := by
  cases instr <;> simp [evalBranchTarget, dispatchBranch] at hev
  all_goals
    rcases stack with _ | ⟨v0, _ | ⟨v1, s⟩⟩ <;> simp at hev
    all_goals
      try (cases h0 : hooks.isZero? v0 <;> simp [h0] at hev)
      try (cases h0 : v0.asI32? <;> simp [h0] at hev)
      try (cases h1 : v1.asI32? <;> simp [h1] at hev)
      try (cases h1 : JvmVal.refEq? hooks.beqRefExt v1 v0 hooks.extDisjointFromHeap <;> simp [h1] at hev)
      all_goals (try split at hev) <;> simp_all

private theorem runJvmRes_branch_of_evalBranchTarget {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {fuel : Nat} {prog : List JvmInstr} {st : JvmState Ext Heap} {instr : JvmInstr}
    (hget : prog[st.pc]? = some instr) (hbr : isBranchInstr instr = true) :
    runJvmRes hooks (fuel + 1) prog st =
      match evalBranchTarget hooks st.pc instr st.stack with
      | some (_, nextPc, s') => runJvmRes hooks fuel prog { st with pc := nextPc, stack := s' }
      | none => none := by
  cases instr <;> simp [isBranchInstr] at hbr <;>
    simp [runJvmRes, hget, evalBranchTarget, dispatchBranch]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hev : hooks.isZero? v with | none => simp [hev] | some b => cases b <;> simp [hev]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hev : hooks.isZero? v with | none => simp [hev] | some b => cases b <;> simp [hev]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hv : v.asI32? with | none => simp [hv] | some iv => by_cases h : iv.toBitVec.slt 0#32 <;> simp [hv, h]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hv : v.asI32? with | none => simp [hv] | some iv => by_cases h : iv.toBitVec.sle 0#32 <;> simp [hv, h]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hv : v.asI32? with | none => simp [hv] | some iv => by_cases h : (0#32).slt iv.toBitVec <;> simp [hv, h]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · cases hv : v.asI32? with | none => simp [hv] | some iv => by_cases h : (0#32).sle iv.toBitVec <;> simp [hv, h]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · by_cases h : v.isNull <;> simp [h]
  · rcases st.stack with _ | ⟨v, s⟩
    · rfl
    · by_cases h : v.isNull <;> simp [h]
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb]
    split <;> rfl
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases hc : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with | none => simp [hc] | some c => cases c <;> simp [hc]
  · rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
    cases hc : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with | none => simp [hc] | some c => cases c <;> simp [hc]
  · unfold stepInstr; rfl
  · rcases st.stack with _ | ⟨k, s⟩
    · rfl
    · cases hk : k.asI32? <;> simp [hk]
  · rcases st.stack with _ | ⟨k, s⟩
    · rfl
    · cases hk : k.asI32? <;> simp [hk]

theorem runJvm_nonbranch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (instr : JvmInstr)
    (hget : prog[st.pc]? = some instr) (hnbr : isBranchInstr instr = false) :
    runJvm hooks (fuel + 1) prog st =
      match stepInstr hooks instr st with
      | .inl (some st') => runJvm hooks fuel prog st'
      | .inl none => none
      | .inr res => res := by
  cases instr <;> simp [isBranchInstr] at hnbr <;> simp [runJvm, hget] <;> rfl

def stepListAt {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) : Option (JvmVal Ext) :=
  match instrs with
  | [] => none
  | instr :: rest =>
    if isBranchInstr instr then none
    else match stepInstr hooks instr { st with pc := pc } with
    | .inl (some st') => if st'.pc = pc + 1 then stepListAt hooks (pc + 1) rest st' else none
    | .inl none => none
    | .inr res => res

theorem runJvm_of_stepListAt {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (prog instrs : List JvmInstr)
    (fuel : Nat) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hdrop : prog.drop st.pc = instrs) (hfuel : instrs.length ≤ fuel)
    (hstep : stepListAt hooks st.pc instrs st = some v) :
    runJvm hooks fuel prog st = some v := by
  induction instrs generalizing fuel st with
  | nil => simp [stepListAt] at hstep
  | cons instr rest ih =>
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hget : prog[st.pc]? = some instr := by
        have h0 : (prog.drop st.pc)[0]? = prog[st.pc]? := by simp [List.getElem?_drop]
        rw [hdrop] at h0; simpa using h0.symm
      simp only [stepListAt] at hstep
      split at hstep
      · simp at hstep
      · next hnbr =>
        have hbr : isBranchInstr instr = false := Bool.eq_false_iff.mpr hnbr
        rw [runJvm_nonbranch hooks fuel' prog st instr hget hbr]
        have hst : { st with pc := st.pc } = st := rfl
        rw [hst] at hstep
        cases hs : stepInstr hooks instr st with
        | inl opt =>
          cases opt with
          | none => simp [hs] at hstep
          | some st' =>
            simp only [hs] at hstep
            split at hstep
            · next hpc =>
              apply ih fuel' st'
              · rw [hpc, List.drop_add_one_eq_tail_drop, hdrop]; rfl
              · simp at hfuel; omega
              · rw [hpc]; exact hstep
            · simp at hstep
        | inr res => simpa [hs] using hstep

def stepListAtClean {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) : Option (JvmVal Ext) :=
  match instrs with
  | .i2l :: .lconst 4294967295 :: .land :: rest =>
    match st.stack with
    | v :: s =>
      match v.asI32? with
      | some x => stepListAtClean hooks (pc + 3) rest { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
      | none => none
    | [] => none
  | [] => none
  | instr :: rest =>
    if isBranchInstr instr then none
    else match stepInstr hooks instr { st with pc := pc } with
    | .inl (some st') => if st'.pc = pc + 1 then stepListAtClean hooks (pc + 1) rest st' else none
    | .inl none => none
    | .inr res => res

theorem stepListAt_of_clean {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (h : stepListAtClean hooks pc instrs st = some v) :
    stepListAt hooks pc instrs st = some v := by
  induction pc, instrs, st using stepListAtClean.induct (hooks := hooks) with
  | case1 pc st rest hd s hstk x has ih =>
    simp [stepListAtClean, hstk, has] at h
    rw [stepListAt]; simp only [isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    unfold stepInstr; simp only [hstk, has]
    rw [stepListAt]; simp only [isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    unfold stepInstr; simp only []
    rw [stepListAt]; simp only [isBranchInstr, Bool.false_eq_true, ↓reduceIte]
    unfold stepInstr; simp only [JvmVal.asI64?_i64, signExtend_and_mask]
    exact ih h
  | case2 pc st rest hd s hstk has =>
    simp [stepListAtClean, hstk, has] at h
  | case3 pc st rest hstk =>
    simp [stepListAtClean, hstk] at h
  | case4 pc st => simp [stepListAtClean] at h
  | case5 pc st instr rest hno hbr =>
    simp [stepListAtClean, hbr] at h
  | case6 pc st instr rest hno hbr st' hstep hpc ih =>
    simp [stepListAtClean, hbr, hstep, hpc] at h
    simp [stepListAt, hbr, hstep, hpc]
    exact ih h
  | case7 pc st instr rest hno hbr st' hstep hpc =>
    simp [stepListAtClean, hbr, hstep, hpc] at h
  | case8 pc st instr rest hno hbr hstep =>
    simp [stepListAtClean, hbr, hstep] at h
  | case9 pc st instr rest hno hbr res hstep =>
    simp [stepListAtClean, hbr, hstep] at h
    simp [stepListAt, hbr, hstep, h]

theorem runJvm_of_stepListAtClean {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (prog instrs : List JvmInstr)
    (fuel : Nat) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hdrop : prog.drop st.pc = instrs) (hfuel : instrs.length ≤ fuel)
    (hstep : stepListAtClean hooks st.pc instrs st = some v) :
    runJvm hooks fuel prog st = some v :=
  runJvm_of_stepListAt hooks prog instrs fuel st v hdrop hfuel
    (stepListAt_of_clean hooks st.pc instrs st v hstep)

theorem runJvmRes_nonbranch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (instr : JvmInstr)
    (hget : prog[st.pc]? = some instr) (hnbr : isBranchInstr instr = false) :
    runJvmRes hooks (fuel + 1) prog st =
      match stepInstr hooks instr st with
      | .inl (some st') => runJvmRes hooks fuel prog st'
      | .inl none => none
      | .inr (some res) => some (res, st)
      | .inr none => none := by
  cases instr <;> simp [isBranchInstr] at hnbr <;> simp [runJvmRes, hget] <;> rfl

def runJvmResFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap → Option (JvmVal Ext × JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | f1 + 1, prog, pc, instrs, st =>
    match instrs with
    | [] => none
    | instr :: rest =>
      match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => none
          | f2 + 1 =>
            match f2 with
            | 0 => none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  runJvmResFast hooks f3 prog (pc + 3) rest' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => none
              | [] => none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st'
            else runJvmResFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
          | .inl none => none
          | .inr (some v) => some (v, { st with pc := pc })
          | .inr none => none
      | _ =>
        if isBranchInstr instr then
          dispatchBranch hooks pc instr st.stack
            (fun target s =>
              runJvmResFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s })
            (fun s =>
              runJvmResFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s })
        else
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then
              runJvmResFast hooks f1 prog (pc + 1) rest st'
            else
              runJvmResFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
          | .inl none => none
          | .inr (some v) => some (v, { st with pc := pc })
          | .inr none => none

def runJvmFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    Option (JvmVal Ext) :=
  (runJvmResFast hooks fuel prog pc instrs st).map Prod.fst

theorem runJvm_eq_runJvmRes {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) :
    runJvm hooks fuel prog st = (runJvmRes hooks fuel prog st).map Prod.fst := by
  induction fuel generalizing st with
  | zero => rfl
  | succ f ih =>
    cases h : prog[st.pc]? with
    | none => simp [runJvm, runJvmRes, h]
    | some instr =>
      cases hbr : isBranchInstr instr with
      | false =>
        rw [runJvm_nonbranch hooks _ _ _ instr h hbr, runJvmRes_nonbranch hooks _ _ _ instr h hbr]
        cases stepInstr hooks instr st with
        | inl opt => cases opt with | none => rfl | some st' => simp only [ih]
        | inr r => cases r <;> rfl
      | true =>
        cases instr with
        | goto target =>
          simp only [runJvm, runJvmRes, h]
          cases stepInstr hooks (.goto target) st with
          | inl opt => cases opt with | none => rfl | some st' => simp only [ih]
          | inr r => cases r <;> rfl
        | ifeq _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨v, s⟩
          · rfl
          · simp only [hiteZ, ih]
            cases hooks.isZero? v with | none => simp | some b => cases b <;> simp
        | ifne _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨v, s⟩
          · rfl
          · simp only [hiteNZ, ih]
            cases hooks.isZero? v with | none => simp | some b => cases b <;> simp
        | iflt _ | ifle _ | ifgt _ | ifge _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨v, s⟩
          · rfl
          · cases hv : v.asI32? with
            | none => simp [hv]
            | some _ => simp only [hv, ih]; split <;> rfl
        | ifnull _ | ifnonnull _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨v, s⟩
          · rfl
          · simp only [ih]; split <;> rfl
        | if_icmpeq _ | if_icmpne _ | if_icmplt _ | if_icmpge _ | if_icmpgt _ | if_icmple _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
          cases ha : a.asI32? <;> cases hb : b.asI32? <;> simp [ha, hb, ih]
          split <;> rfl
        | if_acmpeq _ | if_acmpne _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨b, _ | ⟨a, s⟩⟩ <;> try rfl
          cases hc : JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap with
          | none => simp [hc]
          | some c => cases c <;> simp [hc, ih]
        | tableswitch _ _ _ | lookupswitch _ _ =>
          simp only [runJvm, runJvmRes, h]
          rcases st.stack with _ | ⟨key, s⟩
          · rfl
          · cases hk : key.asI32? with
            | none => simp [hk]
            | some _ => simp [hk, ih]
        | _ => simp [isBranchInstr] at hbr

theorem runJvmRes_of_runJvmResFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (res : JvmVal Ext × JvmState Ext Heap)
    (hpc : st.pc = pc) (hdrop : prog.drop pc = instrs)
    (hfast : runJvmResFast hooks fuel prog pc instrs st = some res) :
    runJvmRes hooks fuel prog st = some res := by
  refine Nat.strongRecOn (motive := fun f => ∀ pc instrs st,
      st.pc = pc → prog.drop pc = instrs → runJvmResFast hooks f prog pc instrs st = some res →
      runJvmRes hooks f prog st = some res) fuel (fun fuel ih pc instrs st hpc hdrop hfast => ?_) pc instrs st hpc hdrop hfast
  · cases fuel with
    | zero => simp [runJvmResFast] at hfast
    | succ f1 =>
      have hg0 : ∀ i rest', instrs = i :: rest' → prog[st.pc]? = some i := by
        intro i rest' heq
        have hg : (prog.drop pc)[0]? = prog[pc]? := by simp [List.getElem?_drop]
        rw [hpc, ← hg, hdrop, heq]; rfl
      have hg1 : ∀ i0 i1 rest', instrs = i0 :: i1 :: rest' → prog[st.pc + 1]? = some i1 := by
        intro i0 i1 rest' heq
        have hg : (prog.drop pc)[1]? = prog[pc + 1]? := by simp [List.getElem?_drop]
        rw [hpc, ← hg, hdrop, heq]; rfl
      have hg2 : ∀ i0 i1 i2 rest', instrs = i0 :: i1 :: i2 :: rest' → prog[st.pc + 2]? = some i2 := by
        intro i0 i1 i2 rest' heq
        have hg : (prog.drop pc)[2]? = prog[pc + 2]? := by simp [List.getElem?_drop]
        rw [hpc, ← hg, hdrop, heq]; rfl
      rcases instrs with _ | ⟨instr, rest⟩
      · simp [runJvmResFast] at hfast
      · have step_catchall (hnbr : isBranchInstr instr = false)
            (hf : (match stepInstr hooks instr { st with pc := pc } with
              | .inl (some st') =>
                if st'.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st'
                else runJvmResFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
              | .inl none => none
              | .inr (some v) => some (v, { st with pc := pc })
              | .inr none => none) = some res) :
            runJvmRes hooks (f1 + 1) prog st = some res := by
          have h0 := hg0 instr rest rfl
          have hst : { st with pc := pc } = st := by cases st; cases hpc; rfl
          rw [runJvmRes_nonbranch hooks f1 prog st instr h0 hnbr]
          rw [hst] at hf
          cases hs : stepInstr hooks instr st with
          | inl opt =>
            cases opt with
            | none => simp [hs] at hf
            | some st' =>
              simp only [hs] at hf ⊢
              split at hf
              · next hpc' => exact ih f1 (Nat.lt_succ_self f1) (pc + 1) rest st' hpc' (by rw [← List.drop_drop, hdrop]; rfl) hf
              · exact ih f1 (Nat.lt_succ_self f1) st'.pc (prog.drop st'.pc) st' rfl rfl hf
          | inr r =>
            cases r with
            | none => simp [hs] at hf
            | some v =>
              simp only [hs] at hf ⊢
              exact hf
        by_cases hi2l : instr = .i2l
        · subst hi2l
          rcases rest with _ | ⟨i1, rest1⟩
          · exact step_catchall rfl (by simpa [runJvmResFast] using hfast)
          · cases i1 with
            | lconst v =>
              by_cases hv : v = 4294967295
              · subst hv
                rcases rest1 with _ | ⟨i2, rest2⟩
                · exact step_catchall rfl (by simpa [runJvmResFast] using hfast)
                · cases i2 with
                  | land =>
                    cases f1 with
                    | zero => simp [runJvmResFast] at hfast
                    | succ f2 =>
                      cases f2 with
                      | zero => simp [runJvmResFast] at hfast
                      | succ f3 =>
                        rcases hstk : st.stack with _ | ⟨hd, s⟩
                        · simp [runJvmResFast, hstk] at hfast
                        · cases has : hd.asI32? with
                          | some x =>
                            have h0 := hg0 .i2l _ rfl
                            have h1 := hg1 .i2l (.lconst 4294967295) _ rfl
                            have h2 := hg2 .i2l (.lconst 4294967295) .land _ rfl
                            rw [runJvmRes_nonbranch hooks _ prog st .i2l h0 rfl]
                            unfold stepInstr
                            simp only [hstk, has]
                            rw [runJvmRes_nonbranch hooks _ prog _ (.lconst 4294967295) (by simpa [Nat.add_assoc] using h1) rfl]
                            unfold stepInstr
                            simp only []
                            rw [runJvmRes_nonbranch hooks _ prog _ .land (by simpa [Nat.add_assoc] using h2) rfl]
                            unfold stepInstr
                            simp only [JvmVal.asI64?_i64, signExtend_and_mask, hpc]
                            rw [runJvmResFast] at hfast
                            simp only [hstk, has] at hfast
                            exact ih f3 (by omega) (pc + 3) rest2 { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } rfl
                              (by rw [← List.drop_drop, hdrop]; rfl) hfast
                          | none => simp [runJvmResFast, hstk, has] at hfast
                  | _ => exact step_catchall rfl (by simpa [runJvmResFast] using hfast)
              · exact step_catchall rfl (by
                  cases rest1 <;> simp [runJvmResFast, hv] at hfast ⊢ <;> exact hfast)
            | _ => exact step_catchall rfl (by simpa [runJvmResFast] using hfast)
        · by_cases hbr : isBranchInstr instr
          · have h0 := hg0 instr rest rfl
            rw [runJvmRes_branch_of_evalBranchTarget hooks h0 hbr, hpc]
            have hfastBr :
                (match evalBranchTarget hooks pc instr st.stack with
                | some (true, target, s) =>
                  runJvmResFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s }
                | some (false, _, s) =>
                  runJvmResFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                | none => none) = some res := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simpa [runJvmResFast, isBranchInstr] using hfast
            cases hev : evalBranchTarget hooks pc instr st.stack with
            | none => simp [hev] at hfastBr
            | some x =>
              rcases x with ⟨taken, nextPc, s'⟩
              simp only [hev] at hfastBr ⊢
              cases taken
              · simp only [] at hfastBr ⊢
                have hpc' : nextPc = pc + 1 := evalBranchTarget_false_pc hooks hev
                subst hpc'
                exact ih f1 (Nat.lt_succ_self f1) (pc + 1) rest { st with pc := pc + 1, stack := s' } rfl
                  (by rw [← List.drop_drop, hdrop]; rfl) hfastBr
              · simp only [] at hfastBr ⊢
                exact ih f1 (Nat.lt_succ_self f1) nextPc (prog.drop nextPc)
                  { st with pc := nextPc, stack := s' } rfl rfl hfastBr
          · have hbrF : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            refine step_catchall hbrF ?_
            cases instr with
            | i2l => contradiction
            | _ =>
              all_goals
                simp [isBranchInstr] at hbrF
                try simpa [runJvmResFast, isBranchInstr] using hfast

theorem runJvm_of_runJvmFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hfast : runJvmFast hooks fuel prog st.pc (prog.drop st.pc) st = some v) :
    runJvm hooks fuel prog st = some v := by
  simp only [runJvmFast, Option.map_eq_some_iff] at hfast
  rcases hfast with ⟨⟨res, st'⟩, hres, rfl⟩
  rw [runJvm_eq_runJvmRes hooks hiteZ hiteNZ,
    runJvmRes_of_runJvmResFast hooks fuel prog st.pc (prog.drop st.pc) st (res, st') rfl rfl hres]
  rfl

def runJvmValFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap → Option (JvmVal Ext)
  | 0, _, _, _, _ => none
  | f1 + 1, prog, pc, instrs, st =>
    match instrs with
    | [] => none
    | instr :: rest =>
      match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => none
          | f2 + 1 =>
            match f2 with
            | 0 => none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  runJvmValFast hooks f3 prog (pc + 3) rest' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => none
              | [] => none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then runJvmValFast hooks f1 prog (pc + 1) rest st'
            else runJvmValFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
          | .inl none => none
          | .inr (some v) => some v
          | .inr none => none
      | _ =>
        if isBranchInstr instr then
          dispatchBranch hooks pc instr st.stack
            (fun target s =>
              runJvmValFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s })
            (fun s =>
              runJvmValFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s })
        else
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then runJvmValFast hooks f1 prog (pc + 1) rest st'
            else runJvmValFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
          | .inl none => none
          | .inr (some v) => some v
          | .inr none => none

private theorem runJvmFast_eq_runJvmValFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) :
    runJvmFast hooks fuel prog pc instrs st = runJvmValFast hooks fuel prog pc instrs st := by
  induction fuel, prog, pc, instrs, st using runJvmValFast.induct (hooks := hooks) with
  | case1 => rfl
  | _ =>
    all_goals simp_all [runJvmFast, runJvmResFast, runJvmValFast, dispatchBranch_map]
    all_goals first | assumption | (split <;> simp_all)

theorem runJvm_of_runJvmValFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hfast : runJvmValFast hooks fuel prog st.pc (prog.drop st.pc) st = some v) :
    runJvm hooks fuel prog st = some v :=
  runJvm_of_runJvmFast hooks hiteZ hiteNZ fuel prog st v
    (by rw [runJvmFast_eq_runJvmValFast]; exact hfast)

theorem runJvm_of_runJvmValFast0 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hpc : st.pc = 0)
    (hfast : runJvmValFast hooks fuel prog 0 prog st = some v) :
    runJvm hooks fuel prog st = some v := by
  apply runJvm_of_runJvmValFast hooks hiteZ hiteNZ
  rwa [hpc, List.drop_zero]

theorem runJvmRes_of_runJvmResFast0 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (res : JvmVal Ext × JvmState Ext Heap) (hpc : st.pc = 0)
    (hfast : runJvmResFast hooks fuel prog 0 prog st = some res) :
    runJvmRes hooks fuel prog st = some res := by
  apply runJvmRes_of_runJvmResFast hooks fuel prog st.pc (prog.drop st.pc) st res rfl rfl
  rwa [hpc, List.drop_zero]

theorem runJvmRes_map_of_runJvmResFast0 {Ext Heap α : Type} (hooks : JvmHooks Ext Heap)
    (f : JvmVal Ext × JvmState Ext Heap → α)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (y : α)
    (hpc : st.pc = 0)
    (hfast : (runJvmResFast hooks fuel prog 0 prog st).map f = some y) :
    (runJvmRes hooks fuel prog st).map f = some y := by
  cases h : runJvmResFast hooks fuel prog 0 prog st with
  | none => simp [h] at hfast
  | some p =>
    simp only [h, Option.map_some, Option.some.injEq] at hfast
    have h1 := runJvmRes_of_runJvmResFast0 hooks fuel prog st p hpc h
    simp [h1, hfast]

def stepBlock {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → List JvmInstr → JvmState Ext Heap → Sum (Nat × JvmState Ext Heap) (Option (JvmVal Ext))
  | pc, .i2l :: .lconst 4294967295 :: .land :: rest, st =>
    match st.stack with
    | v :: s =>
      match v.asI32? with
      | some x =>
        match stepBlock hooks (pc + 3) rest { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } with
        | .inl (c, st') => .inl (c + 3, st')
        | .inr res => .inr res
      | none => .inr none
    | [] => .inr none
  | _, [], _ => .inr none
  | pc, instr :: rest, st =>
    if isBranchInstr instr then .inl (0, { st with pc := pc })
    else match stepInstr hooks instr { st with pc := pc } with
    | .inl (some st') =>
      if st'.pc = pc + 1 then
        match stepBlock hooks (pc + 1) rest st' with
        | .inl (c, st'') => .inl (c + 1, st'')
        | .inr res => .inr res
      else .inl (1, st')
    | .inl none => .inr none
    | .inr res => .inr res

private theorem runJvmValFast_eq_drop_pc {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instr : JvmInstr)
    (rest : List JvmInstr) (st : JvmState Ext Heap) (hbr : isBranchInstr instr = true) :
    runJvmValFast hooks fuel prog pc (instr :: rest) { st with pc := pc } =
      runJvmValFast hooks fuel prog pc (instr :: rest) st := by
  cases fuel with
  | zero => rfl
  | succ f1 =>
    cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmValFast, isBranchInstr]

theorem runJvmValFast_step_nonbranch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (f1 : Nat) (prog : List JvmInstr) (pc : Nat) (instr : JvmInstr)
    (rest : List JvmInstr) (st : JvmState Ext Heap) (hbr : isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ rest', rest = .lconst 4294967295 :: .land :: rest')) :
    runJvmValFast hooks (f1 + 1) prog pc (instr :: rest) st =
      match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then runJvmValFast hooks f1 prog (pc + 1) rest st'
        else runJvmValFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
      | .inl none => none
      | .inr (some v) => some v
      | .inr none => none := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨rfl, r2, rfl⟩
        · simp [runJvmValFast, hv]
  | _ => simp_all [runJvmValFast, isBranchInstr]

private theorem stepBlock_cons_ne {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (instr : JvmInstr) (rest : List JvmInstr) (st : JvmState Ext Heap)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r')) :
    stepBlock hooks pc (instr :: rest) st =
      if isBranchInstr instr then .inl (0, { st with pc := pc })
      else match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then
          match stepBlock hooks (pc + 1) rest st' with
          | .inl (c, st'') => .inl (c + 1, st'')
          | .inr res => .inr res
        else .inl (1, st')
      | .inl none => .inr none
      | .inr res => .inr res := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨rfl, r2, rfl⟩
        · simp [stepBlock, hv]
  | _ => rfl

private theorem runJvmValFast_stepBlock_aux {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (n : Nat) (fuel : Nat) (prog : List JvmInstr) (pc : Nat)
    (instrs : List JvmInstr) (st : JvmState Ext Heap) (hlen : instrs.length ≤ n)
    (hdrop : prog.drop pc = instrs) (hfuel : instrs.length ≤ fuel) :
    runJvmValFast hooks fuel prog pc instrs st =
      match stepBlock hooks pc instrs st with
      | .inl (c', st') => runJvmValFast hooks (fuel - c') prog st'.pc (prog.drop st'.pc) st'
      | .inr res => res := by
  induction n generalizing fuel pc instrs st with
  | zero =>
    have hnil : instrs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hnil; cases fuel <;> simp [runJvmValFast, stepBlock]
  | succ n ih =>
    cases instrs with
    | nil => cases fuel <;> simp [runJvmValFast, stepBlock]
    | cons instr rest =>
      by_cases hpat : ∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r'
      · rcases hpat with ⟨r', rfl, rfl⟩
        have ⟨f3, hf3⟩ : ∃ f3, fuel = f3 + 3 :=
          ⟨fuel - 3, (Nat.sub_add_cancel (by simp at hfuel; omega)).symm⟩
        subst hf3
        simp only [stepBlock]
        cases hstk : st.stack with
        | nil => simp [runJvmValFast, hstk]
        | cons v s =>
          cases has : v.asI32? with
          | some x =>
            have hstep : runJvmValFast hooks (f3 + 3) prog pc
                (.i2l :: .lconst 4294967295 :: .land :: r') st =
                runJvmValFast hooks f3 prog (pc + 3) r'
                  { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } := by
              simp [runJvmValFast, hstk, has]
            rw [hstep]
            have hih := ih f3 (pc + 3) r' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
              (by simp at hlen; omega) (by rw [← List.drop_drop, hdrop]; rfl) (by simp at hfuel; omega)
            rw [hih]
            cases hsb : stepBlock hooks (pc + 3) r' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } with
            | inl p => rcases p with ⟨c, st'⟩; simp [has, hsb, Nat.add_sub_add_right]
            | inr res => simp [has, hsb]
          | none => simp [runJvmValFast, hstk, has]
      · have hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') := by
          rintro ⟨rfl, r', rfl⟩; exact hpat ⟨r', rfl, rfl⟩
        rw [stepBlock_cons_ne hooks pc instr rest st hno]
        by_cases hbr : isBranchInstr instr = true
        · simp only [hbr, ite_true, Nat.sub_zero, hdrop]
          exact (runJvmValFast_eq_drop_pc hooks fuel prog pc instr rest st hbr).symm
        · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
          have ⟨f1, hf1⟩ : ∃ f1, fuel = f1 + 1 :=
            ⟨fuel - 1, (Nat.sub_add_cancel (by simp at hfuel; omega)).symm⟩
          subst hf1
          simp only [hbrf, Bool.false_eq_true, ite_false]
          rw [runJvmValFast_step_nonbranch hooks f1 prog pc instr rest st hbrf hno]
          cases hst : stepInstr hooks instr { st with pc := pc } with
          | inl o =>
            cases o with
            | none => rfl
            | some st' =>
              by_cases hpc : st'.pc = pc + 1
              · simp only [hpc, ite_true]
                have hih := ih f1 (pc + 1) rest st' (by simp at hlen; omega)
                  (by rw [← List.drop_drop, hdrop]; rfl) (by simp at hfuel; omega)
                rw [hih]
                cases stepBlock hooks (pc + 1) rest st' with
                | inl p => rcases p with ⟨c, st''⟩; simp [Nat.add_sub_add_right]
                | inr res => rfl
              · simp [hpc]
          | inr res =>
            cases res <;> rfl

def afterBlock {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (step : Sum (Nat × JvmState Ext Heap) (Option (JvmVal Ext))) (fuel : Nat) (prog : List JvmInstr) :
    Option (JvmVal Ext) :=
  match step with
  | .inl (c', st') => runJvmValFast hooks (fuel - c') prog st'.pc (prog.drop st'.pc) st'
  | .inr res => res

theorem runJvmValFast_stepBlock {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (hdrop : prog.drop pc = instrs) (hfuel : instrs.length ≤ fuel) :
    runJvmValFast hooks fuel prog pc instrs st =
      match stepBlock hooks pc instrs st with
      | .inl (c', st') => runJvmValFast hooks (fuel - c') prog st'.pc (prog.drop st'.pc) st'
      | .inr res => res :=
  runJvmValFast_stepBlock_aux hooks instrs.length fuel prog pc instrs st (Nat.le_refl _) hdrop hfuel

theorem runJvmValFast_stepBlock0 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (hfuel : prog.length ≤ fuel) :
    runJvmValFast hooks fuel prog 0 prog st =
      match stepBlock hooks 0 prog st with
      | .inl (c', st') => runJvmValFast hooks (fuel - c') prog st'.pc (prog.drop st'.pc) st'
      | .inr res => res :=
  runJvmValFast_stepBlock hooks fuel prog 0 prog st (by simp) hfuel

theorem runJvmValFast_stepBlock_after {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (hdrop : prog.drop pc = instrs) (hfuel : instrs.length ≤ fuel) :
    runJvmValFast hooks fuel prog pc instrs st = afterBlock hooks (stepBlock hooks pc instrs st) fuel prog := by
  rw [runJvmValFast_stepBlock hooks fuel prog pc instrs st hdrop hfuel]; rfl

theorem runJvmValFast_stepBlock0_after {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (hfuel : prog.length ≤ fuel) :
    runJvmValFast hooks fuel prog 0 prog st = afterBlock hooks (stepBlock hooks 0 prog st) fuel prog :=
  runJvmValFast_stepBlock_after hooks fuel prog 0 prog st (by simp) hfuel

def evalBranchInstr {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel1 : Nat) (prog : List JvmInstr) (pc : Nat) (instr : JvmInstr)
    (st : JvmState Ext Heap) : Option (JvmVal Ext) :=
  if isBranchInstr instr then
    dispatchBranch hooks pc instr st.stack
      (fun target s =>
        runJvmValFast hooks fuel1 prog target (prog.drop target) { st with pc := target, stack := s })
      (fun s =>
        runJvmValFast hooks fuel1 prog (pc + 1) (prog.drop (pc + 1)) { st with pc := pc + 1, stack := s })
  else none

theorem runJvmValFast_at_branch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    {fuel : Nat} (hf : 0 < fuel) {prog : List JvmInstr} {pc : Nat}
    {st : JvmState Ext Heap} (hbr : isBranchInstr ((prog.drop pc).headD .nop) = true) :
    runJvmValFast hooks fuel prog pc (prog.drop pc) st =
      evalBranchInstr hooks (fuel - 1) prog pc ((prog.drop pc).headD .nop) st := by
  obtain ⟨f1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hf)
  simp only [Nat.succ_sub_one]
  cases hdrop : prog.drop pc with
  | nil => simp [hdrop, isBranchInstr] at hbr
  | cons instr rest =>
    have hrest : rest = prog.drop (pc + 1) := by
      have h1 : (instr :: rest).drop 1 = rest := rfl
      rw [← h1, ← hdrop, List.drop_drop, Nat.add_comm]
    rw [hdrop] at hbr
    simp only [List.headD] at hbr ⊢
    cases instr <;> simp [isBranchInstr] at hbr <;>
      simp [runJvmValFast, evalBranchInstr, isBranchInstr, hrest]

inductive BlockChunkRes (Ext Heap : Type) where
  | cont (fuel' : Nat) (pc' : Nat) (instrs' : List JvmInstr) (st' : JvmState Ext Heap)
  | jump (fuel' : Nat) (st' : JvmState Ext Heap)
  | done (res : Option (JvmVal Ext))

def stepBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → Nat → Nat → List JvmInstr → JvmState Ext Heap → BlockChunkRes Ext Heap
  | _, 0, _, _, _ => .done none
  | 0, f1 + 1, pc, instrs, st => .cont (f1 + 1) pc instrs st
  | m + 1, f1 + 1, pc, instrs, st =>
    match instrs with
    | [] => .done none
    | instr :: rest =>
      if isBranchInstr instr then .cont (f1 + 1) pc (instr :: rest) st
      else match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => .done none
          | f2 + 1 =>
            match f2 with
            | 0 => .done none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepBlockChunk hooks m f3 (pc + 3) rest' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => .done none
              | [] => .done none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepBlockChunk hooks m f1 (pc + 1) rest st'
            else .jump f1 st'
          | .inl none => .done none
          | .inr res => .done res
      | _ =>
        match stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc = pc + 1 then stepBlockChunk hooks m f1 (pc + 1) rest st'
          else .jump f1 st'
        | .inl none => .done none
        | .inr res => .done res

def afterBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (r : BlockChunkRes Ext Heap) (prog : List JvmInstr) : Option (JvmVal Ext) :=
  match r with
  | .cont f' pc' instrs' st' => runJvmValFast hooks f' prog pc' instrs' st'
  | .jump f' st' => runJvmValFast hooks f' prog st'.pc (prog.drop st'.pc) st'
  | .done res => res

private theorem stepBlockChunk_cons_ne {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (m f1 pc : Nat) (instr : JvmInstr) (rest : List JvmInstr)
    (st : JvmState Ext Heap) (hno : ¬∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r') :
    stepBlockChunk hooks (m + 1) (f1 + 1) pc (instr :: rest) st =
      if isBranchInstr instr then .cont (f1 + 1) pc (instr :: rest) st
      else match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then stepBlockChunk hooks m f1 (pc + 1) rest st'
        else .jump f1 st'
      | .inl none => .done none
      | .inr res => .done res := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨r2, rfl, rfl⟩
        · simp [stepBlockChunk, hv]
  | _ => rfl

private theorem runJvmValFast_stepBlockChunk_aux {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (m : Nat) (fuel : Nat) (prog : List JvmInstr)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmValFast hooks fuel prog pc instrs st =
      afterBlockChunk hooks (stepBlockChunk hooks m fuel pc instrs st) prog := by
  induction m generalizing fuel pc instrs st with
  | zero => cases fuel <;> rfl
  | succ m ih =>
    cases fuel with
    | zero => rfl
    | succ f1 =>
      cases instrs with
      | nil => rfl
      | cons instr rest =>
        by_cases hpat : ∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r'
        · rcases hpat with ⟨r', rfl, rfl⟩
          cases f1 with
          | zero => rfl
          | succ f2 =>
            cases f2 with
            | zero => rfl
            | succ f3 =>
              simp only [runJvmValFast, stepBlockChunk, isBranchInstr, Bool.false_eq_true, ↓reduceIte]
              cases st.stack with
              | nil => rfl
              | cons hd tl =>
                cases has : hd.asI32? with
                | some x => simp only [has]; exact ih f3 (pc + 3) r' _
                | none => simp only [has]; rfl
        · by_cases hbr : isBranchInstr instr = true
          · rw [stepBlockChunk_cons_ne hooks m f1 pc instr rest st hpat]
            simp only [hbr, ↓reduceIte, afterBlockChunk]
          · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            have hno' : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') :=
              fun ⟨h1, r', h2⟩ => hpat ⟨r', h1, h2⟩
            rw [stepBlockChunk_cons_ne hooks m f1 pc instr rest st hpat,
              runJvmValFast_step_nonbranch hooks f1 prog pc instr rest st hbrf hno']
            simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
            cases hst : stepInstr hooks instr { st with pc := pc } with
            | inl o =>
              cases o with
              | none => rfl
              | some st' =>
                by_cases hpc : st'.pc = pc + 1
                · simp only [hpc, ↓reduceIte]; exact ih f1 (pc + 1) rest st'
                · simp only [hpc, ↓reduceIte, afterBlockChunk]
            | inr res => cases res <;> rfl

theorem runJvmValFast_stepBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (maxSteps fuel : Nat) (prog : List JvmInstr) (pc : Nat)
    (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmValFast hooks fuel prog pc instrs st =
      afterBlockChunk hooks (stepBlockChunk hooks maxSteps fuel pc instrs st) prog :=
  runJvmValFast_stepBlockChunk_aux hooks maxSteps fuel prog pc instrs st

def stepBlockChunkWith {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (stop : JvmInstr → Bool) :
    Nat → Nat → Nat → List JvmInstr → JvmState Ext Heap → BlockChunkRes Ext Heap
  | _, 0, _, _, _ => .done none
  | 0, f1 + 1, pc, instrs, st => .cont (f1 + 1) pc instrs st
  | m + 1, f1 + 1, pc, instrs, st =>
    match instrs with
    | [] => .done none
    | instr :: rest =>
      if isBranchInstr instr || stop instr then .cont (f1 + 1) pc (instr :: rest) st
      else match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => .done none
          | f2 + 1 =>
            match f2 with
            | 0 => .done none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepBlockChunkWith hooks stop m f3 (pc + 3) rest'
                    { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => .done none
              | [] => .done none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepBlockChunkWith hooks stop m f1 (pc + 1) rest st'
            else .jump f1 st'
          | .inl none => .done none
          | .inr res => .done res
      | _ =>
        match stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc = pc + 1 then stepBlockChunkWith hooks stop m f1 (pc + 1) rest st'
          else .jump f1 st'
        | .inl none => .done none
        | .inr res => .done res

private theorem stepBlockChunkWith_cons_ne {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (stop : JvmInstr → Bool)
    (m f1 pc : Nat) (instr : JvmInstr) (rest : List JvmInstr)
    (st : JvmState Ext Heap) (hno : ¬∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r') :
    stepBlockChunkWith hooks stop (m + 1) (f1 + 1) pc (instr :: rest) st =
      if isBranchInstr instr || stop instr then .cont (f1 + 1) pc (instr :: rest) st
      else match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then stepBlockChunkWith hooks stop m f1 (pc + 1) rest st'
        else .jump f1 st'
      | .inl none => .done none
      | .inr res => .done res := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨r2, rfl, rfl⟩
        · simp [stepBlockChunkWith, hv]
  | _ => rfl

private theorem runJvmValFast_stepBlockChunkWith_aux {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (stop : JvmInstr → Bool) (m : Nat) (fuel : Nat) (prog : List JvmInstr)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmValFast hooks fuel prog pc instrs st =
      afterBlockChunk hooks (stepBlockChunkWith hooks stop m fuel pc instrs st) prog := by
  induction m generalizing fuel pc instrs st with
  | zero => cases fuel <;> rfl
  | succ m ih =>
    cases fuel with
    | zero => rfl
    | succ f1 =>
      cases instrs with
      | nil => rfl
      | cons instr rest =>
        by_cases hpat : ∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r'
        · rcases hpat with ⟨r', rfl, rfl⟩
          by_cases hs : (isBranchInstr .i2l || stop .i2l) = true
          · cases f1 with
            | zero => simp only [stepBlockChunkWith, hs, ↓reduceIte, afterBlockChunk]
            | succ f2 =>
              cases f2 with
              | zero => simp only [stepBlockChunkWith, hs, ↓reduceIte, afterBlockChunk]
              | succ f3 => simp only [stepBlockChunkWith, hs, ↓reduceIte, afterBlockChunk]
          · have hsf : (isBranchInstr .i2l || stop .i2l) = false := Bool.eq_false_iff.mpr hs
            cases f1 with
            | zero => simp only [stepBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte, afterBlockChunk]; rfl
            | succ f2 =>
              cases f2 with
              | zero => simp only [stepBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte, afterBlockChunk]; rfl
              | succ f3 =>
                simp only [runJvmValFast, stepBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte]
                cases st.stack with
                | nil => rfl
                | cons hd tl =>
                  cases has : hd.asI32? with
                  | some x => simp only [has]; exact ih f3 (pc + 3) r' _
                  | none => simp only [has]; rfl
        · by_cases hs : (isBranchInstr instr || stop instr) = true
          · rw [stepBlockChunkWith_cons_ne hooks stop m f1 pc instr rest st hpat]
            simp only [hs, ↓reduceIte, afterBlockChunk]
          · have hsf : (isBranchInstr instr || stop instr) = false := Bool.eq_false_iff.mpr hs
            have hbrf : isBranchInstr instr = false := by
              revert hsf; cases isBranchInstr instr <;> simp
            have hno' : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') :=
              fun ⟨h1, r', h2⟩ => hpat ⟨r', h1, h2⟩
            rw [stepBlockChunkWith_cons_ne hooks stop m f1 pc instr rest st hpat,
              runJvmValFast_step_nonbranch hooks f1 prog pc instr rest st hbrf hno']
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
            cases hst : stepInstr hooks instr { st with pc := pc } with
            | inl o =>
              cases o with
              | none => rfl
              | some st' =>
                by_cases hpc : st'.pc = pc + 1
                · simp only [hpc, ↓reduceIte]; exact ih f1 (pc + 1) rest st'
                · simp only [hpc, ↓reduceIte, afterBlockChunk]
            | inr res => cases res <;> rfl

theorem runJvmValFast_stepBlockChunkWith {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (stop : JvmInstr → Bool) (maxSteps fuel : Nat) (prog : List JvmInstr) (pc : Nat)
    (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmValFast hooks fuel prog pc instrs st =
      afterBlockChunk hooks (stepBlockChunkWith hooks stop maxSteps fuel pc instrs st) prog :=
  runJvmValFast_stepBlockChunkWith_aux hooks stop maxSteps fuel prog pc instrs st

def evalBranchInstrCons {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel1 : Nat) (prog : List JvmInstr) (pc : Nat) (instr : JvmInstr)
    (rest : List JvmInstr) (st : JvmState Ext Heap) : Option (JvmVal Ext) :=
  if isBranchInstr instr then
    dispatchBranch hooks pc instr st.stack
      (fun target s =>
        runJvmValFast hooks fuel1 prog target (prog.drop target) { st with pc := target, stack := s })
      (fun s =>
        runJvmValFast hooks fuel1 prog (pc + 1) rest { st with pc := pc + 1, stack := s })
  else none

theorem runJvmValFast_at_branch_cons {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (f1 : Nat) (prog : List JvmInstr) (pc : Nat)
    (instr : JvmInstr) (rest : List JvmInstr) (st : JvmState Ext Heap) (hbr : isBranchInstr instr = true) :
    runJvmValFast hooks (f1 + 1) prog pc (instr :: rest) st =
      evalBranchInstrCons hooks f1 prog pc instr rest st := by
  cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmValFast, evalBranchInstrCons, isBranchInstr]

inductive BlockResChunkRes (Ext Heap : Type) where
  | cont (fuel' : Nat) (pc' : Nat) (instrs' : List JvmInstr) (st' : JvmState Ext Heap)
  | jump (fuel' : Nat) (st' : JvmState Ext Heap)
  | done (res : Option (JvmVal Ext × JvmState Ext Heap))

def stepResBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → Nat → Nat → List JvmInstr → JvmState Ext Heap → BlockResChunkRes Ext Heap
  | _, 0, _, _, _ => .done none
  | 0, f1 + 1, pc, instrs, st => .cont (f1 + 1) pc instrs st
  | m + 1, f1 + 1, pc, instrs, st =>
    match instrs with
    | [] => .done none
    | instr :: rest =>
      if isBranchInstr instr then .cont (f1 + 1) pc (instr :: rest) st
      else match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => .done none
          | f2 + 1 =>
            match f2 with
            | 0 => .done none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepResBlockChunk hooks m f3 (pc + 3) rest' { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => .done none
              | [] => .done none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepResBlockChunk hooks m f1 (pc + 1) rest st'
            else .jump f1 st'
          | .inl none => .done none
          | .inr (some v) => .done (some (v, { st with pc := pc }))
          | .inr none => .done none
      | _ =>
        match stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc = pc + 1 then stepResBlockChunk hooks m f1 (pc + 1) rest st'
          else .jump f1 st'
        | .inl none => .done none
        | .inr (some v) => .done (some (v, { st with pc := pc }))
        | .inr none => .done none

def afterResBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (r : BlockResChunkRes Ext Heap) (prog : List JvmInstr) : Option (JvmVal Ext × JvmState Ext Heap) :=
  match r with
  | .cont f' pc' instrs' st' => runJvmResFast hooks f' prog pc' instrs' st'
  | .jump f' st' => runJvmResFast hooks f' prog st'.pc (prog.drop st'.pc) st'
  | .done res => res

private theorem stepResBlockChunk_cons_ne {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (m f1 pc : Nat) (instr : JvmInstr) (rest : List JvmInstr)
    (st : JvmState Ext Heap) (hno : ¬∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r') :
    stepResBlockChunk hooks (m + 1) (f1 + 1) pc (instr :: rest) st =
      if isBranchInstr instr then .cont (f1 + 1) pc (instr :: rest) st
      else match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then stepResBlockChunk hooks m f1 (pc + 1) rest st'
        else .jump f1 st'
      | .inl none => .done none
      | .inr (some v) => .done (some (v, { st with pc := pc }))
      | .inr none => .done none := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨r2, rfl, rfl⟩
        · simp [stepResBlockChunk, hv]
  | _ => rfl

theorem runJvmResFast_step_nonbranch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (f1 : Nat) (prog : List JvmInstr) (pc : Nat)
    (instr : JvmInstr) (rest : List JvmInstr) (st : JvmState Ext Heap) (hbr : isBranchInstr instr = false)
    (hno : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r')) :
    runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
      match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st'
        else runJvmResFast hooks f1 prog st'.pc (prog.drop st'.pc) st'
      | .inl none => none
      | .inr (some v) => some (v, { st with pc := pc })
      | .inr none => none := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨rfl, r2, rfl⟩
        · simp [runJvmResFast, hv]
  | _ => simp_all [runJvmResFast, isBranchInstr]

private theorem runJvmResFast_stepBlockChunk_aux {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (m : Nat) (fuel : Nat) (prog : List JvmInstr)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmResFast hooks fuel prog pc instrs st =
      afterResBlockChunk hooks (stepResBlockChunk hooks m fuel pc instrs st) prog := by
  induction m generalizing fuel pc instrs st with
  | zero => cases fuel <;> rfl
  | succ m ih =>
    cases fuel with
    | zero => rfl
    | succ f1 =>
      cases instrs with
      | nil => rfl
      | cons instr rest =>
        by_cases hpat : ∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r'
        · rcases hpat with ⟨r', rfl, rfl⟩
          cases f1 with
          | zero => rfl
          | succ f2 =>
            cases f2 with
            | zero => rfl
            | succ f3 =>
              simp only [runJvmResFast, stepResBlockChunk, isBranchInstr, Bool.false_eq_true, ↓reduceIte]
              cases st.stack with
              | nil => rfl
              | cons hd tl =>
                cases has : hd.asI32? with
                | some x => simp only [has]; exact ih f3 (pc + 3) r' _
                | none => simp only [has]; rfl
        · by_cases hbr : isBranchInstr instr = true
          · rw [stepResBlockChunk_cons_ne hooks m f1 pc instr rest st hpat]
            simp only [hbr, ↓reduceIte, afterResBlockChunk]
          · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            have hno' : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') :=
              fun ⟨h1, r', h2⟩ => hpat ⟨r', h1, h2⟩
            rw [stepResBlockChunk_cons_ne hooks m f1 pc instr rest st hpat,
              runJvmResFast_step_nonbranch hooks f1 prog pc instr rest st hbrf hno']
            simp only [hbrf, Bool.false_eq_true, ↓reduceIte]
            cases hst : stepInstr hooks instr { st with pc := pc } with
            | inl o =>
              cases o with
              | none => rfl
              | some st' =>
                by_cases hpc : st'.pc = pc + 1
                · simp only [hpc, ↓reduceIte]; exact ih f1 (pc + 1) rest st'
                · simp only [hpc, ↓reduceIte, afterResBlockChunk]
            | inr res => cases res <;> rfl

theorem runJvmResFast_stepBlockChunk {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (maxSteps fuel : Nat) (prog : List JvmInstr) (pc : Nat)
    (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmResFast hooks fuel prog pc instrs st =
      afterResBlockChunk hooks (stepResBlockChunk hooks maxSteps fuel pc instrs st) prog :=
  runJvmResFast_stepBlockChunk_aux hooks maxSteps fuel prog pc instrs st

def stepResBlockChunkWith {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (stop : JvmInstr → Bool) :
    Nat → Nat → Nat → List JvmInstr → JvmState Ext Heap → BlockResChunkRes Ext Heap
  | _, 0, _, _, _ => .done none
  | 0, f1 + 1, pc, instrs, st => .cont (f1 + 1) pc instrs st
  | m + 1, f1 + 1, pc, instrs, st =>
    match instrs with
    | [] => .done none
    | instr :: rest =>
      if isBranchInstr instr || stop instr then .cont (f1 + 1) pc (instr :: rest) st
      else match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => .done none
          | f2 + 1 =>
            match f2 with
            | 0 => .done none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepResBlockChunkWith hooks stop m f3 (pc + 3) rest'
                    { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => .done none
              | [] => .done none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepResBlockChunkWith hooks stop m f1 (pc + 1) rest st'
            else .jump f1 st'
          | .inl none => .done none
          | .inr (some v) => .done (some (v, { st with pc := pc }))
          | .inr none => .done none
      | _ =>
        match stepInstr hooks instr { st with pc := pc } with
        | .inl (some st') =>
          if st'.pc = pc + 1 then stepResBlockChunkWith hooks stop m f1 (pc + 1) rest st'
          else .jump f1 st'
        | .inl none => .done none
        | .inr (some v) => .done (some (v, { st with pc := pc }))
        | .inr none => .done none

private theorem stepResBlockChunkWith_cons_ne {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (stop : JvmInstr → Bool)
    (m f1 pc : Nat) (instr : JvmInstr) (rest : List JvmInstr)
    (st : JvmState Ext Heap) (hno : ¬∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r') :
    stepResBlockChunkWith hooks stop (m + 1) (f1 + 1) pc (instr :: rest) st =
      if isBranchInstr instr || stop instr then .cont (f1 + 1) pc (instr :: rest) st
      else match stepInstr hooks instr { st with pc := pc } with
      | .inl (some st') =>
        if st'.pc = pc + 1 then stepResBlockChunkWith hooks stop m f1 (pc + 1) rest st'
        else .jump f1 st'
      | .inl none => .done none
      | .inr (some v) => .done (some (v, { st with pc := pc }))
      | .inr none => .done none := by
  cases instr with
  | i2l =>
    cases rest with
    | nil => rfl
    | cons a r1 =>
      cases a <;> try rfl
      case lconst v =>
        by_cases hv : v = 4294967295
        · subst hv
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases b <;> try rfl
            exfalso; exact hno ⟨r2, rfl, rfl⟩
        · simp [stepResBlockChunkWith, hv]
  | _ => rfl

private theorem runJvmResFast_stepBlockChunkWith_aux {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (stop : JvmInstr → Bool) (m : Nat) (fuel : Nat) (prog : List JvmInstr)
    (pc : Nat) (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmResFast hooks fuel prog pc instrs st =
      afterResBlockChunk hooks (stepResBlockChunkWith hooks stop m fuel pc instrs st) prog := by
  induction m generalizing fuel pc instrs st with
  | zero => cases fuel <;> rfl
  | succ m ih =>
    cases fuel with
    | zero => rfl
    | succ f1 =>
      cases instrs with
      | nil => rfl
      | cons instr rest =>
        by_cases hpat : ∃ r', instr = .i2l ∧ rest = .lconst 4294967295 :: .land :: r'
        · rcases hpat with ⟨r', rfl, rfl⟩
          by_cases hs : (isBranchInstr .i2l || stop .i2l) = true
          · cases f1 with
            | zero => simp only [stepResBlockChunkWith, hs, ↓reduceIte, afterResBlockChunk]
            | succ f2 =>
              cases f2 with
              | zero => simp only [stepResBlockChunkWith, hs, ↓reduceIte, afterResBlockChunk]
              | succ f3 => simp only [stepResBlockChunkWith, hs, ↓reduceIte, afterResBlockChunk]
          · have hsf : (isBranchInstr .i2l || stop .i2l) = false := Bool.eq_false_iff.mpr hs
            cases f1 with
            | zero => simp only [stepResBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte, afterResBlockChunk]; rfl
            | succ f2 =>
              cases f2 with
              | zero => simp only [stepResBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte, afterResBlockChunk]; rfl
              | succ f3 =>
                simp only [runJvmResFast, stepResBlockChunkWith, hsf, Bool.false_eq_true, ↓reduceIte]
                cases st.stack with
                | nil => rfl
                | cons hd tl =>
                  cases has : hd.asI32? with
                  | some x => simp only [has]; exact ih f3 (pc + 3) r' _
                  | none => simp only [has]; rfl
        · by_cases hs : (isBranchInstr instr || stop instr) = true
          · rw [stepResBlockChunkWith_cons_ne hooks stop m f1 pc instr rest st hpat]
            simp only [hs, ↓reduceIte, afterResBlockChunk]
          · have hsf : (isBranchInstr instr || stop instr) = false := Bool.eq_false_iff.mpr hs
            have hbrf : isBranchInstr instr = false := by
              revert hsf; cases isBranchInstr instr <;> simp
            have hno' : ¬(instr = .i2l ∧ ∃ r', rest = .lconst 4294967295 :: .land :: r') :=
              fun ⟨h1, r', h2⟩ => hpat ⟨r', h1, h2⟩
            rw [stepResBlockChunkWith_cons_ne hooks stop m f1 pc instr rest st hpat,
              runJvmResFast_step_nonbranch hooks f1 prog pc instr rest st hbrf hno']
            simp only [hsf, Bool.false_eq_true, ↓reduceIte]
            cases hst : stepInstr hooks instr { st with pc := pc } with
            | inl o =>
              cases o with
              | none => rfl
              | some st' =>
                by_cases hpc : st'.pc = pc + 1
                · simp only [hpc, ↓reduceIte]; exact ih f1 (pc + 1) rest st'
                · simp only [hpc, ↓reduceIte, afterResBlockChunk]
            | inr res => cases res <;> rfl

theorem runJvmResFast_stepBlockChunkWith {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (stop : JvmInstr → Bool) (maxSteps fuel : Nat) (prog : List JvmInstr) (pc : Nat)
    (instrs : List JvmInstr) (st : JvmState Ext Heap) :
    runJvmResFast hooks fuel prog pc instrs st =
      afterResBlockChunk hooks (stepResBlockChunkWith hooks stop maxSteps fuel pc instrs st) prog :=
  runJvmResFast_stepBlockChunkWith_aux hooks stop maxSteps fuel prog pc instrs st

def evalResBranchInstrCons {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel1 : Nat) (prog : List JvmInstr) (pc : Nat) (instr : JvmInstr)
    (rest : List JvmInstr) (st : JvmState Ext Heap) : Option (JvmVal Ext × JvmState Ext Heap) :=
  if isBranchInstr instr then
    dispatchBranch hooks pc instr st.stack
      (fun target s =>
        runJvmResFast hooks fuel1 prog target (prog.drop target) { st with pc := target, stack := s })
      (fun s =>
        runJvmResFast hooks fuel1 prog (pc + 1) rest { st with pc := pc + 1, stack := s })
  else none

theorem runJvmResFast_at_branch_cons {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (f1 : Nat) (prog : List JvmInstr) (pc : Nat)
    (instr : JvmInstr) (rest : List JvmInstr) (st : JvmState Ext Heap) (hbr : isBranchInstr instr = true) :
    runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
      evalResBranchInstrCons hooks f1 prog pc instr rest st := by
  cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmResFast, evalResBranchInstrCons, isBranchInstr]

/-! ### Fast Exception-Table Execution (`runJvmResWithHandlersFast`) -/

/-- Fast instruction-cursor version of `runJvmResWithHandlers` avoiding O(pc) `prog[pc]?`
indexing on sequential steps while remaining 100% sound with respect to `runJvmResWithHandlers`. -/
def runJvmResWithHandlersFast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap := fun _ _ => none) :
    Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Option (JvmExecOutcome Ext × JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | _, _, _, [], _ => none
  | f1 + 1, prog, pc, instr :: rest, st =>
    match instr with
    | .athrow =>
      match st.stack with
      | exVal :: _ =>
        match dispatchException hooks handlers pc { st with pc := pc } exVal with
        | some (.inl st') =>
          runJvmResWithHandlersFast hooks handlers throwHook f1 prog st'.pc (prog.drop st'.pc) st'
        | some (.inr ex) => some (.thrown ex, { st with pc := pc })
        | none => none
      | _ => none
    | _ =>
      if isBranchInstr instr then
        dispatchBranch hooks pc instr st.stack
          (fun target s =>
            runJvmResWithHandlersFast hooks handlers throwHook f1 prog target (prog.drop target)
              { st with pc := target, stack := s })
          (fun s =>
            runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest
              { st with pc := pc + 1, stack := s })
      else
        let st0 := { st with pc := pc }
        match if canThrowInstr instr then throwHook st0 instr else none with
        | some (exVal, jh', hp') =>
          let stThrown := { st0 with jvmHeap := jh', heap := hp' }
          match dispatchException hooks handlers pc stThrown exVal with
          | some (.inl st') =>
            runJvmResWithHandlersFast hooks handlers throwHook f1 prog st'.pc (prog.drop st'.pc) st'
          | some (.inr ex) => some (.thrown ex, stThrown)
          | none => none
        | none =>
          match stepInstr hooks instr st0 with
          | .inl (some st') =>
            if st'.pc = pc + 1 then
              runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest st'
            else
              runJvmResWithHandlersFast hooks handlers throwHook f1 prog st'.pc (prog.drop st'.pc) st'
          | .inl none => none
          | .inr (some v) => some (.returned v, st0)
          | .inr none => none

private theorem runJvmResWithHandlers_nonbranch {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap)
    (f1 : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (instr : JvmInstr)
    (hget : prog[st.pc]? = some instr) (hnbr : isBranchInstr instr = false)
    (hnt : instr ≠ .athrow) :
    runJvmResWithHandlers hooks handlers throwHook (f1 + 1) prog st =
      match if canThrowInstr instr then throwHook st instr else none with
      | some (exVal, jh', hp') =>
        let stThrown := { st with jvmHeap := jh', heap := hp' }
        match dispatchException hooks handlers st.pc stThrown exVal with
        | some (.inl st') => runJvmResWithHandlers hooks handlers throwHook f1 prog st'
        | some (.inr ex) => some (.thrown ex, stThrown)
        | none => none
      | none =>
        match stepInstr hooks instr st with
        | .inl (some st') => runJvmResWithHandlers hooks handlers throwHook f1 prog st'
        | .inl none => none
        | .inr (some res) => some (.returned res, st)
        | .inr none => none := by
  cases instr <;> simp [isBranchInstr] at hnbr <;> try contradiction
  all_goals simp only [runJvmResWithHandlers, hget]; rfl

private theorem runJvmResWithHandlers_branch_of_evalBranchTarget {Ext Heap : Type}
    (hooks : JvmHooks Ext Heap) (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap) {f1 : Nat} {prog : List JvmInstr}
    {st : JvmState Ext Heap} {instr : JvmInstr}
    (hget : prog[st.pc]? = some instr) (hbr : isBranchInstr instr = true) :
    runJvmResWithHandlers hooks handlers throwHook (f1 + 1) prog st =
      match evalBranchTarget hooks st.pc instr st.stack with
      | some (_, nextPc, s') =>
        runJvmResWithHandlers hooks handlers throwHook f1 prog { st with pc := nextPc, stack := s' }
      | none => none := by
  cases instr <;> simp [isBranchInstr] at hbr <;>
    simp only [runJvmResWithHandlers, evalBranchTarget, dispatchBranch, hget]
  all_goals first
  | rfl
  | (rcases st.stack with _ | ⟨v0, s0⟩ <;> try rfl
     all_goals first
     | ((dsimp only; split <;> rfl); done)
     | ((dsimp only; cases h0 : hooks.isZero? v0 with | none => simp | some b => cases b <;> simp); done)
     | ((dsimp only; cases h0 : v0.asI32? <;> simp <;> try (split <;> rfl)); done)
     | (rcases s0 with _ | ⟨v1, s⟩ <;> try rfl
        dsimp only
        first
        | ((cases h1 : v1.asI32? with
           | none => simp
           | some _ => cases h0 : v0.asI32? with
             | none => simp
             | some _ => simp; split <;> rfl); done)
        | ((cases h1 : JvmVal.refEq? hooks.beqRefExt v1 v0 hooks.extDisjointFromHeap with
           | none => simp
           | some b => cases b <;> simp); done)))

theorem runJvmResWithHandlers_of_fast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (res : JvmExecOutcome Ext × JvmState Ext Heap)
    (hpc : st.pc = pc) (hdrop : prog.drop pc = instrs)
    (hfast : runJvmResWithHandlersFast hooks handlers throwHook fuel prog pc instrs st = some res) :
    runJvmResWithHandlers hooks handlers throwHook fuel prog st = some res := by
  induction fuel generalizing pc instrs st with
  | zero => simp [runJvmResWithHandlersFast] at hfast
  | succ f1 ih =>
    rcases instrs with _ | ⟨instr, rest⟩
    · simp [runJvmResWithHandlersFast] at hfast
    · have h0 : prog[st.pc]? = some instr := by
        have hg : (prog.drop pc)[0]? = prog[pc]? := by simp [List.getElem?_drop]
        rw [hpc, ← hg, hdrop]; rfl
      have hst : { st with pc := pc } = st := by cases st; cases hpc; rfl
      by_cases hath : instr = .athrow
      · subst hath
        simp only [runJvmResWithHandlers, h0]
        simp only [runJvmResWithHandlersFast, hst] at hfast
        rw [← hpc] at hfast
        rcases hstk : st.stack with _ | ⟨exVal, restS⟩
        · simp [hstk] at hfast
        · simp only [hstk] at hfast ⊢
          cases hd : dispatchException hooks handlers st.pc st exVal with
          | none => simp [hd] at hfast
          | some out =>
            simp only [hd] at hfast ⊢
            cases out with
            | inl st' => exact ih st'.pc (prog.drop st'.pc) st' rfl rfl hfast
            | inr ex => exact hfast
      · by_cases hbr : isBranchInstr instr
        · rw [runJvmResWithHandlers_branch_of_evalBranchTarget hooks handlers throwHook h0 hbr, hpc]
          have hfastBr :
              (match evalBranchTarget hooks pc instr st.stack with
              | some (true, target, s) =>
                runJvmResWithHandlersFast hooks handlers throwHook f1 prog target (prog.drop target)
                  { st with pc := target, stack := s }
              | some (false, _, s) =>
                runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest
                  { st with pc := pc + 1, stack := s }
              | none => none) = some res := by
            rw [← dispatchBranch_eq_evalBranchTarget]
            cases instr <;> simp [isBranchInstr] at hbr <;>
              simpa [runJvmResWithHandlersFast, isBranchInstr] using hfast
          cases hev : evalBranchTarget hooks pc instr st.stack with
          | none => simp [hev] at hfastBr
          | some x =>
            rcases x with ⟨taken, nextPc, s'⟩
            simp only [hev] at hfastBr ⊢
            cases taken with
            | true => exact ih nextPc (prog.drop nextPc) { st with pc := nextPc, stack := s' } rfl rfl hfastBr
            | false =>
              have hnpc := evalBranchTarget_false_pc hooks hev
              subst hnpc
              exact ih (pc + 1) rest { st with pc := pc + 1, stack := s' } rfl
                (by rw [← List.drop_drop, hdrop]; rfl) hfastBr
        · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
          rw [runJvmResWithHandlers_nonbranch hooks handlers throwHook f1 prog st instr h0 hbrf hath]
          have hf :
              (match if canThrowInstr instr then throwHook st instr else none with
              | some (exVal, jh', hp') =>
                let stThrown := { st with jvmHeap := jh', heap := hp' }
                match dispatchException hooks handlers pc stThrown exVal with
                | some (.inl st') =>
                  runJvmResWithHandlersFast hooks handlers throwHook f1 prog st'.pc (prog.drop st'.pc) st'
                | some (.inr ex) => some (.thrown ex, stThrown)
                | none => none
              | none =>
                match stepInstr hooks instr st with
                | .inl (some st') =>
                  if st'.pc = pc + 1 then
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest st'
                  else
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog st'.pc (prog.drop st'.pc) st'
                | .inl none => none
                | .inr (some v) => some (.returned v, st)
                | .inr none => none) = some res := by
            cases instr <;> try contradiction
            all_goals simp only [runJvmResWithHandlersFast, hbrf, Bool.false_eq_true, ↓reduceIte, ← hpc] at hfast ⊢
            all_goals exact hfast
          cases hth : (if canThrowInstr instr then throwHook st instr else none) with
          | some thr =>
            rcases thr with ⟨exVal, jh', hp'⟩
            simp only [hth] at hf ⊢
            rw [← hpc] at hf
            cases hd : dispatchException hooks handlers st.pc { st with jvmHeap := jh', heap := hp' } exVal with
            | none => simp [hd] at hf
            | some out =>
              simp only [hd] at hf ⊢
              cases out with
              | inl st' => exact ih st'.pc (prog.drop st'.pc) st' rfl rfl hf
              | inr ex => exact hf
          | none =>
            simp only [hth] at hf ⊢
            cases hs : stepInstr hooks instr st with
            | inl opt =>
              cases opt with
              | none => simp [hs] at hf
              | some st' =>
                simp only [hs] at hf ⊢
                split at hf
                · next hpc' =>
                  exact ih (pc + 1) rest st' hpc' (by rw [← List.drop_drop, hdrop]; rfl) hf
                · exact ih st'.pc (prog.drop st'.pc) st' rfl rfl hf
            | inr r =>
              cases r with
              | none => simp [hs] at hf
              | some v => simp only [hs] at hf ⊢; exact hf

theorem runJvmResWithHandlers_of_fast0 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (res : JvmExecOutcome Ext × JvmState Ext Heap)
    (hpc : st.pc = 0)
    (hfast : runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st = some res) :
    runJvmResWithHandlers hooks handlers throwHook fuel prog st = some res :=
  runJvmResWithHandlers_of_fast hooks handlers throwHook fuel prog 0 prog st res hpc rfl hfast

theorem runJvmWithHandlers_of_fast0 {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (out : JvmExecOutcome Ext) (st' : JvmState Ext Heap)
    (hpc : st.pc = 0)
    (hfast : runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st = some (out, st')) :
    runJvmWithHandlers hooks handlers throwHook fuel prog st = some out := by
  unfold runJvmWithHandlers
  rw [runJvmResWithHandlers_of_fast0 hooks handlers throwHook fuel prog st (out, st') hpc hfast]
  rfl

private theorem dispatchException_nil {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (pc : Nat) (st : JvmState Ext Heap) (exVal : JvmVal Ext) :
    dispatchException hooks [] pc st exVal =
      if !isValidThrowableRef st.jvmHeap exVal then none else some (.inr exVal) := rfl

/-- When `handlers = []` and `throwHook` never throws, `runJvmResWithHandlers` agrees identically
with `runJvmRes` on every normal-return execution. -/
theorem runJvmResWithHandlers_eq_runJvmRes_of_returned {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (v : JvmVal Ext) (st' : JvmState Ext Heap) :
    runJvmRes hooks fuel prog st = some (v, st') ↔
      runJvmResWithHandlers hooks [] (fun _ _ => none) fuel prog st = some (.returned v, st') := by
  induction fuel generalizing st with
  | zero => simp [runJvmRes, runJvmResWithHandlers]
  | succ f1 ih =>
    cases h : prog[st.pc]? with
    | none => simp [runJvmRes, runJvmResWithHandlers, h]
    | some instr =>
      by_cases hath : instr = .athrow
      · subst hath
        have hstep : stepInstr hooks .athrow st = .inr none := rfl
        rw [runJvmRes_nonbranch hooks f1 prog st .athrow h rfl, hstep]
        simp only [runJvmResWithHandlers, h]
        rcases st.stack with _ | ⟨exVal, rest⟩
        · simp
        · simp only [dispatchException_nil]
          by_cases hv : (!isValidThrowableRef st.jvmHeap exVal) = true <;> simp [hv]
      · by_cases hbr : isBranchInstr instr
        · rw [runJvmRes_branch_of_evalBranchTarget hooks h hbr,
            runJvmResWithHandlers_branch_of_evalBranchTarget hooks [] (fun _ _ => none) h hbr]
          cases evalBranchTarget hooks st.pc instr st.stack with
          | none => simp
          | some x => rcases x with ⟨_, npc, s'⟩; exact ih _
        · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
          rw [runJvmRes_nonbranch hooks f1 prog st instr h hbrf,
            runJvmResWithHandlers_nonbranch hooks [] (fun _ _ => none) f1 prog st instr h hbrf hath]
          simp only [ite_self]
          cases stepInstr hooks instr st with
          | inl opt => cases opt with | none => simp | some stNext => exact ih stNext
          | inr r => cases r with | none => simp | some v' => simp

/-! ### Generic Bounded Steppers (`stepFastUntil`, `stepFastN`, and `WithHandlers` Variants) -/

/-- Steps `runJvmResFast` until reaching `stopPc`, returning `some (remFuel, instrs', st')`.
Handles all 19 branch opcodes via `dispatchBranch` as well as the `i2l; lconst 0xffffffff; land`
peephole so `runJvmResFast_of_stepFastUntil` holds unconditionally. -/
def stepFastUntil {Ext Heap : Type} (hooks : JvmHooks Ext Heap) (stopPc : Nat) :
    Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Option (Nat × List JvmInstr × JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | f1 + 1, prog, pc, instrs, st =>
    if pc == stopPc then
      some (f1 + 1, instrs, st)
    else
      match instrs with
      | [] => none
      | instr :: rest =>
        match instr with
        | .i2l =>
          match rest with
          | .lconst 4294967295 :: .land :: rest' =>
            match f1 with
            | 0 => none
            | f2 + 1 =>
              match f2 with
              | 0 => none
              | f3 + 1 =>
                match st.stack with
                | v :: s =>
                  match v.asI32? with
                  | some x =>
                    stepFastUntil hooks stopPc f3 prog (pc + 3) rest'
                      { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                  | none => none
                | [] => none
          | _ =>
            match stepInstr hooks instr { st with pc := pc } with
            | .inl (some st') =>
              if st'.pc = pc + 1 then stepFastUntil hooks stopPc f1 prog (pc + 1) rest st'
              else stepFastUntil hooks stopPc f1 prog st'.pc (prog.drop st'.pc) st'
            | _ => none
        | _ =>
          if isBranchInstr instr then
            dispatchBranch hooks pc instr st.stack
              (fun target s =>
                stepFastUntil hooks stopPc f1 prog target (prog.drop target)
                  { st with pc := target, stack := s })
              (fun s =>
                stepFastUntil hooks stopPc f1 prog (pc + 1) rest
                  { st with pc := pc + 1, stack := s })
          else
            match stepInstr hooks instr { st with pc := pc } with
            | .inl (some st') =>
              if st'.pc = pc + 1 then stepFastUntil hooks stopPc f1 prog (pc + 1) rest st'
              else stepFastUntil hooks stopPc f1 prog st'.pc (prog.drop st'.pc) st'
            | _ => none

theorem runJvmResFast_of_stepFastUntil {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (stopPc fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (rem : Nat) (instrs' : List JvmInstr) (st' : JvmState Ext Heap)
    (h : stepFastUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st')) :
    runJvmResFast hooks fuel prog pc instrs st =
      runJvmResFast hooks rem prog stopPc instrs' st' := by
  refine Nat.strongRecOn (motive := fun fuel =>
      ∀ pc instrs st,
        stepFastUntil hooks stopPc fuel prog pc instrs st = some (rem, instrs', st') →
        runJvmResFast hooks fuel prog pc instrs st =
          runJvmResFast hooks rem prog stopPc instrs' st')
    fuel (fun fuel ih pc instrs st h => ?_) pc instrs st h
  · cases fuel with
    | zero => simp [stepFastUntil] at h
    | succ f1 =>
      by_cases hpc : pc == stopPc
      · unfold stepFastUntil at h
        simp only [hpc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        have hpeq : pc = stopPc := LawfulBEq.eq_of_beq hpc
        rcases h with ⟨hrem, hinstr, hst⟩
        rw [hpeq, hrem, hinstr, hst]
      · have hpcf : (pc == stopPc) = false := Bool.eq_false_iff.mpr hpc
        rcases instrs with _ | ⟨instr, rest⟩
        · simp [stepFastUntil, hpcf] at h
        · have step_normal
              (hf : (match stepInstr hooks instr { st with pc := pc } with
                | .inl (some st1) =>
                  if st1.pc = pc + 1 then stepFastUntil hooks stopPc f1 prog (pc + 1) rest st1
                  else stepFastUntil hooks stopPc f1 prog st1.pc (prog.drop st1.pc) st1
                | _ => none) = some (rem, instrs', st'))
              (hr : runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                match stepInstr hooks instr { st with pc := pc } with
                | .inl (some st1) =>
                  if st1.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st1
                  else runJvmResFast hooks f1 prog st1.pc (prog.drop st1.pc) st1
                | .inl none => none
                | .inr (some v) => some (v, { st with pc := pc })
                | .inr none => none) :
              runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                runJvmResFast hooks rem prog stopPc instrs' st' := by
            rw [hr]
            cases hs : stepInstr hooks instr { st with pc := pc } with
            | inl opt =>
              cases opt with
              | none => simp [hs] at hf
              | some st1 =>
                simp only [hs] at hf ⊢
                split at hf <;> rename_i hpc1
                · simp only [hpc1, ↓reduceIte]
                  exact ih f1 (Nat.lt_succ_self f1) (pc + 1) rest st1 hf
                · simp only [hpc1, ↓reduceIte]
                  exact ih f1 (Nat.lt_succ_self f1) st1.pc (prog.drop st1.pc) st1 hf
            | inr _ => simp [hs] at hf
          by_cases hi2l : instr = .i2l
          · subst hi2l
            rcases rest with _ | ⟨i1, rest1⟩
            · exact step_normal (by simpa [stepFastUntil, hpcf] using h) rfl
            · cases i1 with
              | lconst v =>
                by_cases hv : v = 4294967295
                · subst hv
                  rcases rest1 with _ | ⟨i2, rest2⟩
                  · exact step_normal (by simpa [stepFastUntil, hpcf] using h) rfl
                  · cases i2 with
                    | land =>
                      cases f1 with
                      | zero => simp [stepFastUntil, hpcf] at h
                      | succ f2 =>
                        cases f2 with
                        | zero => simp [stepFastUntil, hpcf] at h
                        | succ f3 =>
                          rcases hstk : st.stack with _ | ⟨hd, s⟩
                          · simp [stepFastUntil, hpcf, hstk] at h
                          · cases has : hd.asI32? with
                            | none => simp [stepFastUntil, hpcf, hstk, has] at h
                            | some x =>
                              simp only [stepFastUntil, hpcf, Bool.false_eq_true, ↓reduceIte, hstk, has] at h
                              simp only [runJvmResFast, hstk, has]
                              exact ih f3 (by omega) (pc + 3) rest2
                                { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } h
                    | _ => exact step_normal (by simpa [stepFastUntil, hpcf] using h) rfl
                · exact step_normal (by cases rest1 <;> simp [stepFastUntil, hpcf, hv] at h <;> exact h)
                    (by cases rest1 <;> simp [runJvmResFast, hv])
              | _ => exact step_normal (by simpa [stepFastUntil, hpcf] using h) rfl
          · by_cases hbr : isBranchInstr instr
            · have hbrStep :
                  (match evalBranchTarget hooks pc instr st.stack with
                  | some (true, target, s) =>
                    stepFastUntil hooks stopPc f1 prog target (prog.drop target) { st with pc := target, stack := s }
                  | some (false, _, s) =>
                    stepFastUntil hooks stopPc f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                  | none => none) = some (rem, instrs', st') := by
                rw [← dispatchBranch_eq_evalBranchTarget]
                cases instr <;> simp [isBranchInstr] at hbr <;>
                  simpa [stepFastUntil, hpcf, isBranchInstr] using h
              have hbrRun :
                  runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                    match evalBranchTarget hooks pc instr st.stack with
                    | some (true, target, s) =>
                      runJvmResFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s }
                    | some (false, _, s) =>
                      runJvmResFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                    | none => none := by
                rw [← dispatchBranch_eq_evalBranchTarget]
                cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmResFast, isBranchInstr]
              rw [hbrRun]
              cases hev : evalBranchTarget hooks pc instr st.stack with
              | none => simp [hev] at hbrStep
              | some x =>
                rcases x with ⟨taken, nextPc, s'⟩
                simp only [hev] at hbrStep ⊢
                cases taken with
                | true => exact ih f1 (Nat.lt_succ_self f1) nextPc (prog.drop nextPc) { st with pc := nextPc, stack := s' } hbrStep
                | false => exact ih f1 (Nat.lt_succ_self f1) (pc + 1) rest { st with pc := pc + 1, stack := s' } hbrStep
            · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
              exact step_normal
                (by cases instr <;> try contradiction
                    all_goals simpa [stepFastUntil, hpcf, hbrf] using h)
                (by cases instr <;> try contradiction
                    all_goals simp [runJvmResFast, hbrf])

/-- Executes `n` steps of `runJvmResFast`, returning `some (remFuel, nextPc, nextInstrs, nextSt)`. -/
def stepFastN {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Option (Nat × Nat × List JvmInstr × JvmState Ext Heap)
  | 0, fuel, _, pc, instrs, st => some (fuel, pc, instrs, st)
  | _ + 1, 0, _, _, _, _ => none
  | n + 1, f1 + 1, prog, pc, instrs, st =>
    match instrs with
    | [] => none
    | instr :: rest =>
      match instr with
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => none
          | f2 + 1 =>
            match f2 with
            | 0 => none
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepFastN hooks n f3 prog (pc + 3) rest'
                    { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => none
              | [] => none
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepFastN hooks n f1 prog (pc + 1) rest st'
            else stepFastN hooks n f1 prog st'.pc (prog.drop st'.pc) st'
          | _ => none
      | _ =>
        if isBranchInstr instr then
          dispatchBranch hooks pc instr st.stack
            (fun target s =>
              stepFastN hooks n f1 prog target (prog.drop target) { st with pc := target, stack := s })
            (fun s =>
              stepFastN hooks n f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s })
        else
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepFastN hooks n f1 prog (pc + 1) rest st'
            else stepFastN hooks n f1 prog st'.pc (prog.drop st'.pc) st'
          | _ => none

theorem runJvmResFast_of_stepFastN {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (n fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (rem nextPc : Nat) (nextInstrs : List JvmInstr)
    (nextSt : JvmState Ext Heap)
    (h : stepFastN hooks n fuel prog pc instrs st = some (rem, nextPc, nextInstrs, nextSt)) :
    runJvmResFast hooks fuel prog pc instrs st =
      runJvmResFast hooks rem prog nextPc nextInstrs nextSt := by
  induction n generalizing fuel pc instrs st with
  | zero =>
    simp only [stepFastN, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ n ih =>
    cases fuel with
    | zero => simp [stepFastN] at h
    | succ f1 =>
      rcases instrs with _ | ⟨instr, rest⟩
      · simp [stepFastN] at h
      · have step_normal
            (hf : (match stepInstr hooks instr { st with pc := pc } with
              | .inl (some st1) =>
                if st1.pc = pc + 1 then stepFastN hooks n f1 prog (pc + 1) rest st1
                else stepFastN hooks n f1 prog st1.pc (prog.drop st1.pc) st1
              | _ => none) = some (rem, nextPc, nextInstrs, nextSt))
            (hr : runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
              match stepInstr hooks instr { st with pc := pc } with
              | .inl (some st1) =>
                if st1.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st1
                else runJvmResFast hooks f1 prog st1.pc (prog.drop st1.pc) st1
              | .inl none => none
              | .inr (some v) => some (v, { st with pc := pc })
              | .inr none => none) :
            runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
              runJvmResFast hooks rem prog nextPc nextInstrs nextSt := by
          rw [hr]
          cases hs : stepInstr hooks instr { st with pc := pc } with
          | inl opt =>
            cases opt with
            | none => simp [hs] at hf
            | some st1 =>
              simp only [hs] at hf ⊢
              split at hf <;> rename_i hpc1
              · simp only [hpc1, ↓reduceIte]; exact ih f1 (pc + 1) rest st1 hf
              · simp only [hpc1, ↓reduceIte]; exact ih f1 st1.pc (prog.drop st1.pc) st1 hf
          | inr _ => simp [hs] at hf
        by_cases hi2l : instr = .i2l
        · subst hi2l
          rcases rest with _ | ⟨i1, rest1⟩
          · exact step_normal (by simpa [stepFastN] using h) rfl
          · cases i1 with
            | lconst v =>
              by_cases hv : v = 4294967295
              · subst hv
                rcases rest1 with _ | ⟨i2, rest2⟩
                · exact step_normal (by simpa [stepFastN] using h) rfl
                · cases i2 with
                  | land =>
                    cases f1 with
                    | zero => simp [stepFastN] at h
                    | succ f2 =>
                      cases f2 with
                      | zero => simp [stepFastN] at h
                      | succ f3 =>
                        rcases hstk : st.stack with _ | ⟨hd, s⟩
                        · simp [stepFastN, hstk] at h
                        · cases has : hd.asI32? with
                          | none => simp [stepFastN, hstk, has] at h
                          | some x =>
                            simp only [stepFastN, hstk, has] at h
                            simp only [runJvmResFast, hstk, has]
                            exact ih f3 (pc + 3) rest2
                              { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } h
                  | _ => exact step_normal (by simpa [stepFastN] using h) rfl
              · exact step_normal (by cases rest1 <;> simp [stepFastN, hv] at h <;> exact h)
                  (by cases rest1 <;> simp [runJvmResFast, hv])
            | _ => exact step_normal (by simpa [stepFastN] using h) rfl
        · by_cases hbr : isBranchInstr instr
          · have hbrStep :
                (match evalBranchTarget hooks pc instr st.stack with
                | some (true, target, s) =>
                  stepFastN hooks n f1 prog target (prog.drop target) { st with pc := target, stack := s }
                | some (false, _, s) =>
                  stepFastN hooks n f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                | none => none) = some (rem, nextPc, nextInstrs, nextSt) := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simpa [stepFastN, isBranchInstr] using h
            have hbrRun :
                runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                  match evalBranchTarget hooks pc instr st.stack with
                  | some (true, target, s) =>
                    runJvmResFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s }
                  | some (false, _, s) =>
                    runJvmResFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                  | none => none := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmResFast, isBranchInstr]
            rw [hbrRun]
            cases hev : evalBranchTarget hooks pc instr st.stack with
            | none => simp [hev] at hbrStep
            | some x =>
              rcases x with ⟨taken, targetPc, s'⟩
              simp only [hev] at hbrStep ⊢
              cases taken with
              | true => exact ih f1 targetPc (prog.drop targetPc) { st with pc := targetPc, stack := s' } hbrStep
              | false => exact ih f1 (pc + 1) rest { st with pc := pc + 1, stack := s' } hbrStep
          · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            exact step_normal
              (by cases instr <;> try contradiction
                  all_goals simpa [stepFastN, hbrf] using h)
              (by cases instr <;> try contradiction
                  all_goals simp [runJvmResFast, hbrf])

/-- Steps `runJvmResWithHandlersFast` until reaching `stopPc`, returning
`some (remFuel, instrs', st')`. Supports branches, `.athrow`, and `throwHook` handler dispatch. -/
def stepFastWithHandlersUntil {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap := fun _ _ => none) (stopPc : Nat) :
    Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Option (Nat × List JvmInstr × JvmState Ext Heap)
  | 0, _, _, _, _ => none
  | f1 + 1, prog, pc, instrs, st =>
    if pc == stopPc then
      some (f1 + 1, instrs, st)
    else
      match instrs with
      | [] => none
      | instr :: rest =>
        match instr with
        | .athrow =>
          match st.stack with
          | exVal :: _ =>
            match dispatchException hooks handlers pc { st with pc := pc } exVal with
            | some (.inl st') =>
              stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog st'.pc (prog.drop st'.pc) st'
            | _ => none
          | _ => none
        | _ =>
          if isBranchInstr instr then
            dispatchBranch hooks pc instr st.stack
              (fun target s =>
                stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog target (prog.drop target)
                  { st with pc := target, stack := s })
              (fun s =>
                stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog (pc + 1) rest
                  { st with pc := pc + 1, stack := s })
          else
            let st0 := { st with pc := pc }
            match if canThrowInstr instr then throwHook st0 instr else none with
            | some (exVal, jh', hp') =>
              let stThrown := { st0 with jvmHeap := jh', heap := hp' }
              match dispatchException hooks handlers pc stThrown exVal with
              | some (.inl st') =>
                stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog st'.pc (prog.drop st'.pc) st'
              | _ => none
            | none =>
              match stepInstr hooks instr st0 with
              | .inl (some st') =>
                if st'.pc = pc + 1 then
                  stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog (pc + 1) rest st'
                else
                  stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog st'.pc (prog.drop st'.pc) st'
              | _ => none

theorem runJvmResWithHandlersFast_of_stepUntil {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap)
    (stopPc fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (rem : Nat) (instrs' : List JvmInstr) (st' : JvmState Ext Heap)
    (h : stepFastWithHandlersUntil hooks handlers throwHook stopPc fuel prog pc instrs st =
           some (rem, instrs', st')) :
    runJvmResWithHandlersFast hooks handlers throwHook fuel prog pc instrs st =
      runJvmResWithHandlersFast hooks handlers throwHook rem prog stopPc instrs' st' := by
  induction fuel generalizing pc instrs st with
  | zero => simp [stepFastWithHandlersUntil] at h
  | succ f1 ih =>
    by_cases hpc : pc == stopPc
    · simp only [stepFastWithHandlersUntil, hpc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hpeq : pc = stopPc := LawfulBEq.eq_of_beq hpc
      subst hpeq
      rcases h with ⟨rfl, rfl, rfl⟩
      rfl
    · have hpcf : (pc == stopPc) = false := Bool.eq_false_iff.mpr hpc
      rcases instrs with _ | ⟨instr, rest⟩
      · simp [stepFastWithHandlersUntil, hpcf] at h
      · by_cases hath : instr = .athrow
        · subst hath
          simp only [stepFastWithHandlersUntil, hpcf, Bool.false_eq_true, ↓reduceIte] at h
          simp only [runJvmResWithHandlersFast]
          rcases st with ⟨spc, stk, locs, jh, hp⟩
          rcases stk with _ | ⟨exVal, restS⟩
          · simp at h
          · dsimp only at h ⊢
            cases hd : dispatchException hooks handlers pc ⟨pc, exVal :: restS, locs, jh, hp⟩ exVal with
            | none => simp [hd] at h
            | some out =>
              simp only [hd] at h ⊢
              cases out with
              | inl st1 => exact ih st1.pc (prog.drop st1.pc) st1 h
              | inr _ => simp at h
        · by_cases hbr : isBranchInstr instr
          · have hbrStep :
                (match evalBranchTarget hooks pc instr st.stack with
                | some (true, target, s) =>
                  stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog target (prog.drop target)
                    { st with pc := target, stack := s }
                | some (false, _, s) =>
                  stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog (pc + 1) rest
                    { st with pc := pc + 1, stack := s }
                | none => none) = some (rem, instrs', st') := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simpa [stepFastWithHandlersUntil, hpcf, isBranchInstr] using h
            have hbrRun :
                runJvmResWithHandlersFast hooks handlers throwHook (f1 + 1) prog pc (instr :: rest) st =
                  match evalBranchTarget hooks pc instr st.stack with
                  | some (true, target, s) =>
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog target (prog.drop target)
                      { st with pc := target, stack := s }
                  | some (false, _, s) =>
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest
                      { st with pc := pc + 1, stack := s }
                  | none => none := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simp [runJvmResWithHandlersFast, isBranchInstr]
            rw [hbrRun]
            cases hev : evalBranchTarget hooks pc instr st.stack with
            | none => simp [hev] at hbrStep
            | some x =>
              rcases x with ⟨taken, targetPc, s'⟩
              simp only [hev] at hbrStep ⊢
              cases taken with
              | true => exact ih targetPc (prog.drop targetPc) { st with pc := targetPc, stack := s' } hbrStep
              | false => exact ih (pc + 1) rest { st with pc := pc + 1, stack := s' } hbrStep
          · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            have hstep :
                (let st0 := { st with pc := pc }
                match if canThrowInstr instr then throwHook st0 instr else none with
                | some (exVal, jh', hp') =>
                  let stThrown := { st0 with jvmHeap := jh', heap := hp' }
                  match dispatchException hooks handlers pc stThrown exVal with
                  | some (.inl st1) =>
                    stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog st1.pc (prog.drop st1.pc) st1
                  | _ => none
                | none =>
                  match stepInstr hooks instr st0 with
                  | .inl (some st1) =>
                    if st1.pc = pc + 1 then
                      stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog (pc + 1) rest st1
                    else
                      stepFastWithHandlersUntil hooks handlers throwHook stopPc f1 prog st1.pc (prog.drop st1.pc) st1
                  | _ => none) = some (rem, instrs', st') := by
              cases instr <;> try contradiction
              all_goals simpa [stepFastWithHandlersUntil, hpcf, hbrf] using h
            have hrun :
                runJvmResWithHandlersFast hooks handlers throwHook (f1 + 1) prog pc (instr :: rest) st =
                  let st0 := { st with pc := pc }
                  match if canThrowInstr instr then throwHook st0 instr else none with
                  | some (exVal, jh', hp') =>
                    let stThrown := { st0 with jvmHeap := jh', heap := hp' }
                    match dispatchException hooks handlers pc stThrown exVal with
                    | some (.inl st1) =>
                      runJvmResWithHandlersFast hooks handlers throwHook f1 prog st1.pc (prog.drop st1.pc) st1
                    | some (.inr ex) => some (.thrown ex, stThrown)
                    | none => none
                  | none =>
                    match stepInstr hooks instr st0 with
                    | .inl (some st1) =>
                      if st1.pc = pc + 1 then
                        runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest st1
                      else
                        runJvmResWithHandlersFast hooks handlers throwHook f1 prog st1.pc (prog.drop st1.pc) st1
                    | .inl none => none
                    | .inr (some v) => some (.returned v, st0)
                    | .inr none => none := by
              cases instr <;> try contradiction
              all_goals simp [runJvmResWithHandlersFast, hbrf]
            rw [hrun]
            dsimp only at hstep ⊢
            cases hth : (if canThrowInstr instr then throwHook { st with pc := pc } instr else none) with
            | some thr =>
              rcases thr with ⟨exVal, jh', hp'⟩
              simp only [hth] at hstep ⊢
              cases hd : dispatchException hooks handlers pc { st with pc := pc, jvmHeap := jh', heap := hp' } exVal with
              | none => simp [hd] at hstep
              | some out =>
                simp only [hd] at hstep ⊢
                cases out with
                | inl st1 => exact ih st1.pc (prog.drop st1.pc) st1 hstep
                | inr _ => simp at hstep
            | none =>
              simp only [hth] at hstep ⊢
              cases hs : stepInstr hooks instr { st with pc := pc } with
              | inl opt =>
                cases opt with
                | none => simp [hs] at hstep
                | some st1 =>
                  simp only [hs] at hstep ⊢
                  split at hstep <;> rename_i hpc1
                  · simp only [hpc1, ↓reduceIte]; exact ih (pc + 1) rest st1 hstep
                  · simp only [hpc1, ↓reduceIte]; exact ih st1.pc (prog.drop st1.pc) st1 hstep
              | inr _ => simp [hs] at hstep

/-- Executes `n` steps of `runJvmResWithHandlersFast`, returning
`some (remFuel, nextPc, nextInstrs, nextSt)`. -/
def stepFastWithHandlersN {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler)
    (throwHook : JvmThrowHook Ext Heap := fun _ _ => none) :
    Nat → Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Option (Nat × Nat × List JvmInstr × JvmState Ext Heap)
  | 0, fuel, _, pc, instrs, st => some (fuel, pc, instrs, st)
  | _ + 1, 0, _, _, _, _ => none
  | n + 1, f1 + 1, prog, pc, instrs, st =>
    match instrs with
    | [] => none
    | instr :: rest =>
      match instr with
      | .athrow =>
        match st.stack with
        | exVal :: _ =>
          match dispatchException hooks handlers pc { st with pc := pc } exVal with
          | some (.inl st') =>
            stepFastWithHandlersN hooks handlers throwHook n f1 prog st'.pc (prog.drop st'.pc) st'
          | _ => none
        | _ => none
      | _ =>
        if isBranchInstr instr then
          dispatchBranch hooks pc instr st.stack
            (fun target s =>
              stepFastWithHandlersN hooks handlers throwHook n f1 prog target (prog.drop target)
                { st with pc := target, stack := s })
            (fun s =>
              stepFastWithHandlersN hooks handlers throwHook n f1 prog (pc + 1) rest
                { st with pc := pc + 1, stack := s })
        else
          let st0 := { st with pc := pc }
          match if canThrowInstr instr then throwHook st0 instr else none with
          | some (exVal, jh', hp') =>
            let stThrown := { st0 with jvmHeap := jh', heap := hp' }
            match dispatchException hooks handlers pc stThrown exVal with
            | some (.inl st') =>
              stepFastWithHandlersN hooks handlers throwHook n f1 prog st'.pc (prog.drop st'.pc) st'
            | _ => none
          | none =>
            match stepInstr hooks instr st0 with
            | .inl (some st') =>
              if st'.pc = pc + 1 then
                stepFastWithHandlersN hooks handlers throwHook n f1 prog (pc + 1) rest st'
              else
                stepFastWithHandlersN hooks handlers throwHook n f1 prog st'.pc (prog.drop st'.pc) st'
            | _ => none

theorem runJvmResWithHandlersFast_of_stepN {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap)
    (n fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (rem nextPc : Nat) (nextInstrs : List JvmInstr)
    (nextSt : JvmState Ext Heap)
    (h : stepFastWithHandlersN hooks handlers throwHook n fuel prog pc instrs st =
           some (rem, nextPc, nextInstrs, nextSt)) :
    runJvmResWithHandlersFast hooks handlers throwHook fuel prog pc instrs st =
      runJvmResWithHandlersFast hooks handlers throwHook rem prog nextPc nextInstrs nextSt := by
  induction n generalizing fuel pc instrs st with
  | zero =>
    simp only [stepFastWithHandlersN, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ n ih =>
    cases fuel with
    | zero => simp [stepFastWithHandlersN] at h
    | succ f1 =>
      rcases instrs with _ | ⟨instr, rest⟩
      · simp [stepFastWithHandlersN] at h
      · by_cases hath : instr = .athrow
        · subst hath
          simp only [stepFastWithHandlersN] at h
          simp only [runJvmResWithHandlersFast]
          rcases st with ⟨spc, stk, locs, jh, hp⟩
          rcases stk with _ | ⟨exVal, restS⟩
          · simp at h
          · dsimp only at h ⊢
            cases hd : dispatchException hooks handlers pc ⟨pc, exVal :: restS, locs, jh, hp⟩ exVal with
            | none => simp [hd] at h
            | some out =>
              simp only [hd] at h ⊢
              cases out with
              | inl st1 => exact ih f1 st1.pc (prog.drop st1.pc) st1 h
              | inr _ => simp at h
        · by_cases hbr : isBranchInstr instr
          · have hbrStep :
                (match evalBranchTarget hooks pc instr st.stack with
                | some (true, target, s) =>
                  stepFastWithHandlersN hooks handlers throwHook n f1 prog target (prog.drop target)
                    { st with pc := target, stack := s }
                | some (false, _, s) =>
                  stepFastWithHandlersN hooks handlers throwHook n f1 prog (pc + 1) rest
                    { st with pc := pc + 1, stack := s }
                | none => none) = some (rem, nextPc, nextInstrs, nextSt) := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simpa [stepFastWithHandlersN, isBranchInstr] using h
            have hbrRun :
                runJvmResWithHandlersFast hooks handlers throwHook (f1 + 1) prog pc (instr :: rest) st =
                  match evalBranchTarget hooks pc instr st.stack with
                  | some (true, target, s) =>
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog target (prog.drop target)
                      { st with pc := target, stack := s }
                  | some (false, _, s) =>
                    runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest
                      { st with pc := pc + 1, stack := s }
                  | none => none := by
              rw [← dispatchBranch_eq_evalBranchTarget]
              cases instr <;> simp [isBranchInstr] at hbr <;>
                simp [runJvmResWithHandlersFast, isBranchInstr]
            rw [hbrRun]
            cases hev : evalBranchTarget hooks pc instr st.stack with
            | none => simp [hev] at hbrStep
            | some x =>
              rcases x with ⟨taken, targetPc, s'⟩
              simp only [hev] at hbrStep ⊢
              cases taken with
              | true => exact ih f1 targetPc (prog.drop targetPc) { st with pc := targetPc, stack := s' } hbrStep
              | false => exact ih f1 (pc + 1) rest { st with pc := pc + 1, stack := s' } hbrStep
          · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
            have hstep :
                (let st0 := { st with pc := pc }
                match if canThrowInstr instr then throwHook st0 instr else none with
                | some (exVal, jh', hp') =>
                  let stThrown := { st0 with jvmHeap := jh', heap := hp' }
                  match dispatchException hooks handlers pc stThrown exVal with
                  | some (.inl st1) =>
                    stepFastWithHandlersN hooks handlers throwHook n f1 prog st1.pc (prog.drop st1.pc) st1
                  | _ => none
                | none =>
                  match stepInstr hooks instr st0 with
                  | .inl (some st1) =>
                    if st1.pc = pc + 1 then
                      stepFastWithHandlersN hooks handlers throwHook n f1 prog (pc + 1) rest st1
                    else
                      stepFastWithHandlersN hooks handlers throwHook n f1 prog st1.pc (prog.drop st1.pc) st1
                  | _ => none) = some (rem, nextPc, nextInstrs, nextSt) := by
              cases instr <;> try contradiction
              all_goals simpa [stepFastWithHandlersN, hbrf] using h
            have hrun :
                runJvmResWithHandlersFast hooks handlers throwHook (f1 + 1) prog pc (instr :: rest) st =
                  let st0 := { st with pc := pc }
                  match if canThrowInstr instr then throwHook st0 instr else none with
                  | some (exVal, jh', hp') =>
                    let stThrown := { st0 with jvmHeap := jh', heap := hp' }
                    match dispatchException hooks handlers pc stThrown exVal with
                    | some (.inl st1) =>
                      runJvmResWithHandlersFast hooks handlers throwHook f1 prog st1.pc (prog.drop st1.pc) st1
                    | some (.inr ex) => some (.thrown ex, stThrown)
                    | none => none
                  | none =>
                    match stepInstr hooks instr st0 with
                    | .inl (some st1) =>
                      if st1.pc = pc + 1 then
                        runJvmResWithHandlersFast hooks handlers throwHook f1 prog (pc + 1) rest st1
                      else
                        runJvmResWithHandlersFast hooks handlers throwHook f1 prog st1.pc (prog.drop st1.pc) st1
                    | .inl none => none
                    | .inr (some v) => some (.returned v, st0)
                    | .inr none => none := by
              cases instr <;> try contradiction
              all_goals simp [runJvmResWithHandlersFast, hbrf]
            rw [hrun]
            dsimp only at hstep ⊢
            cases hth : (if canThrowInstr instr then throwHook { st with pc := pc } instr else none) with
            | some thr =>
              rcases thr with ⟨exVal, jh', hp'⟩
              simp only [hth] at hstep ⊢
              cases hd : dispatchException hooks handlers pc { st with pc := pc, jvmHeap := jh', heap := hp' } exVal with
              | none => simp [hd] at hstep
              | some out =>
                simp only [hd] at hstep ⊢
                cases out with
                | inl st1 => exact ih f1 st1.pc (prog.drop st1.pc) st1 hstep
                | inr _ => simp at hstep
            | none =>
              simp only [hth] at hstep ⊢
              cases hs : stepInstr hooks instr { st with pc := pc } with
              | inl opt =>
                cases opt with
                | none => simp [hs] at hstep
                | some st1 =>
                  simp only [hs] at hstep ⊢
                  split at hstep <;> rename_i hpc1
                  · simp only [hpc1, ↓reduceIte]; exact ih f1 (pc + 1) rest st1 hstep
                  · simp only [hpc1, ↓reduceIte]; exact ih f1 st1.pc (prog.drop st1.pc) st1 hstep
              | inr _ => simp [hs] at hstep

/-! ### Projected Existential Elimination (Zero `endSt` Materialization) -/

/-- Proves `∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt)` by reducing only
    `(runJvmResFast ...).map Prod.fst`, avoiding materializing `endSt` in the proof term. -/
theorem runJvmRes_exists_of_fast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (v : JvmVal Ext)
    (hpc : st.pc = 0)
    (h : (runJvmResFast hooks fuel prog 0 prog st).map Prod.fst = some v) :
    ∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt) := by
  cases hr : runJvmResFast hooks fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨v', endSt⟩
    rw [hr] at h
    injection h with hv
    subst hv
    exact ⟨endSt, runJvmRes_of_runJvmResFast0 hooks fuel prog st (v', endSt) hpc hr⟩

/-- Proves `∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt) ∧ proj endSt = expected`
    by projecting `proj` before kernel equality, avoiding materializing `endSt` (and its deep
    `locals` closure) in the proof term. -/
theorem runJvmRes_exists_of_proj {Ext Heap α : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (v : JvmVal Ext) (proj : JvmState Ext Heap → α) (expected : α)
    (hpc : st.pc = 0)
    (h : (runJvmResFast hooks fuel prog 0 prog st).map (fun p => (p.1, proj p.2)) = some (v, expected)) :
    ∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt) ∧ proj endSt = expected := by
  cases hr : runJvmResFast hooks fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨v', endSt⟩
    rw [hr] at h
    injection h with hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast0 hooks fuel prog st (v', endSt) hpc hr, rfl⟩

/-- Proves `∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt) ∧ P endSt` via `runJvmResFast`
    without exposing `endSt` before reduction. -/
theorem runJvmRes_exists_of_fast_pred {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (v : JvmVal Ext) (P : JvmState Ext Heap → Prop)
    (hpc : st.pc = 0)
    (h : match runJvmResFast hooks fuel prog 0 prog st with
         | some (v', endSt) => v' = v ∧ P endSt
         | none => False) :
    ∃ endSt, runJvmRes hooks fuel prog st = some (v, endSt) ∧ P endSt := by
  cases hr : runJvmResFast hooks fuel prog 0 prog st with
  | none => rw [hr] at h; exact h.elim
  | some p =>
    rcases p with ⟨v', endSt⟩
    rw [hr] at h
    rcases h with ⟨rfl, hp⟩
    exact ⟨endSt, runJvmRes_of_runJvmResFast0 hooks fuel prog st (v', endSt) hpc hr, hp⟩

/-- `WithHandlers` variant of `runJvmRes_exists_of_fast`. -/
theorem runJvmResWithHandlers_exists_of_fast {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap) (out : JvmExecOutcome Ext)
    (hpc : st.pc = 0)
    (h : (runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st).map Prod.fst = some out) :
    ∃ endSt, runJvmResWithHandlers hooks handlers throwHook fuel prog st = some (out, endSt) := by
  cases hr : runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨out', endSt⟩
    rw [hr] at h
    injection h with ho
    subst ho
    exact ⟨endSt, runJvmResWithHandlers_of_fast0 hooks handlers throwHook fuel prog st (out', endSt) hpc hr⟩

/-- `WithHandlers` variant of `runJvmRes_exists_of_proj`. -/
theorem runJvmResWithHandlers_exists_of_proj {Ext Heap α : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (out : JvmExecOutcome Ext) (proj : JvmState Ext Heap → α) (expected : α)
    (hpc : st.pc = 0)
    (h : (runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st).map
          (fun p => (p.1, proj p.2)) = some (out, expected)) :
    ∃ endSt,
      runJvmResWithHandlers hooks handlers throwHook fuel prog st = some (out, endSt) ∧
      proj endSt = expected := by
  cases hr : runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st with
  | none => rw [hr] at h; cases h
  | some p =>
    rcases p with ⟨out', endSt⟩
    rw [hr] at h
    injection h with hEq
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨endSt, runJvmResWithHandlers_of_fast0 hooks handlers throwHook fuel prog st (out', endSt) hpc hr, rfl⟩

/-- `WithHandlers` variant of `runJvmRes_exists_of_fast_pred`. -/
theorem runJvmResWithHandlers_exists_of_fast_pred {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (handlers : List JvmExceptionHandler) (throwHook : JvmThrowHook Ext Heap := fun _ _ => none)
    (fuel : Nat) (prog : List JvmInstr) (st : JvmState Ext Heap)
    (out : JvmExecOutcome Ext) (P : JvmState Ext Heap → Prop)
    (hpc : st.pc = 0)
    (h : match runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st with
         | some (out', endSt) => out' = out ∧ P endSt
         | none => False) :
    ∃ endSt,
      runJvmResWithHandlers hooks handlers throwHook fuel prog st = some (out, endSt) ∧
      P endSt := by
  cases hr : runJvmResWithHandlersFast hooks handlers throwHook fuel prog 0 prog st with
  | none => rw [hr] at h; exact h.elim
  | some p =>
    rcases p with ⟨out', endSt⟩
    rw [hr] at h
    rcases h with ⟨rfl, hp⟩
    exact ⟨endSt, runJvmResWithHandlers_of_fast0 hooks handlers throwHook fuel prog st (out', endSt) hpc hr, hp⟩

/-! ### Single-Pass Auto-Stepper (`stepFastAuto`) -/

/-- Whether an instruction terminates the current frame (`*return` or `.athrow`). -/
def isTermInstr : JvmInstr → Bool
  | .ireturn | .lreturn | .freturn | .dreturn | .areturn | .vreturn | .athrow => true
  | _ => false

/-- Single-pass auto-stepper: executes up to `maxSteps` concrete instructions of `runJvmResFast`,
    stopping cleanly before any terminating instruction (`*return`/`.athrow`), backward `goto`,
    or exhausted fuel. Returns `(remFuel, nextPc, nextInstrs, nextSt)` so `jvm_auto_step` reduces
    straight-line and forward-branch segments in a single pass instead of 1-step-at-a-time probing. -/
def stepFastAuto {Ext Heap : Type} (hooks : JvmHooks Ext Heap) :
    Nat → Nat → List JvmInstr → Nat → List JvmInstr → JvmState Ext Heap →
      Nat × Nat × List JvmInstr × JvmState Ext Heap
  | 0, fuel, _, pc, instrs, st => (fuel, pc, instrs, st)
  | _ + 1, 0, _, pc, instrs, st => (0, pc, instrs, st)
  | n + 1, f1 + 1, prog, pc, instrs, st =>
    match instrs with
    | [] => (f1 + 1, pc, [], st)
    | instr :: rest =>
      if isTermInstr instr then
        (f1 + 1, pc, instr :: rest, st)
      else match instr with
      | .goto target =>
        if target ≤ pc then
          (f1 + 1, pc, instr :: rest, st)
        else
          stepFastAuto hooks n f1 prog target (prog.drop target) { st with pc := target }
      | .i2l =>
        match rest with
        | .lconst 4294967295 :: .land :: rest' =>
          match f1 with
          | 0 => (1, pc, instr :: rest, st)
          | f2 + 1 =>
            match f2 with
            | 0 => (2, pc, instr :: rest, st)
            | f3 + 1 =>
              match st.stack with
              | v :: s =>
                match v.asI32? with
                | some x =>
                  stepFastAuto hooks n f3 prog (pc + 3) rest'
                    { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s }
                | none => (f3 + 3, pc, instr :: rest, st)
              | [] => (f3 + 3, pc, instr :: rest, st)
        | _ =>
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepFastAuto hooks n f1 prog (pc + 1) rest st'
            else stepFastAuto hooks n f1 prog st'.pc (prog.drop st'.pc) st'
          | _ => (f1 + 1, pc, instr :: rest, st)
      | _ =>
        if isBranchInstr instr then
          match evalBranchTarget hooks pc instr st.stack with
          | some (true, target, s) =>
            stepFastAuto hooks n f1 prog target (prog.drop target) { st with pc := target, stack := s }
          | some (false, _, s) =>
            stepFastAuto hooks n f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
          | none => (f1 + 1, pc, instr :: rest, st)
        else
          match stepInstr hooks instr { st with pc := pc } with
          | .inl (some st') =>
            if st'.pc = pc + 1 then stepFastAuto hooks n f1 prog (pc + 1) rest st'
            else stepFastAuto hooks n f1 prog st'.pc (prog.drop st'.pc) st'
          | _ => (f1 + 1, pc, instr :: rest, st)

theorem runJvmResFast_of_stepFastAuto {Ext Heap : Type} (hooks : JvmHooks Ext Heap)
    (n fuel : Nat) (prog : List JvmInstr) (pc : Nat) (instrs : List JvmInstr)
    (st : JvmState Ext Heap) (rem nextPc : Nat) (nextInstrs : List JvmInstr)
    (nextSt : JvmState Ext Heap)
    (h : stepFastAuto hooks n fuel prog pc instrs st = (rem, nextPc, nextInstrs, nextSt)) :
    runJvmResFast hooks fuel prog pc instrs st =
      runJvmResFast hooks rem prog nextPc nextInstrs nextSt := by
  induction n generalizing fuel pc instrs st with
  | zero =>
    simp only [stepFastAuto, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | succ n ih =>
    cases fuel with
    | zero =>
      simp only [stepFastAuto, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    | succ f1 =>
      rcases instrs with _ | ⟨instr, rest⟩
      · simp only [stepFastAuto, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl⟩
        rfl
      · by_cases hterm : isTermInstr instr
        · simp only [stepFastAuto, hterm, ↓reduceIte, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          rfl
        · have htermf : isTermInstr instr = false := Bool.eq_false_iff.mpr hterm
          have step_normal
              (hf : (match stepInstr hooks instr { st with pc := pc } with
                | .inl (some st1) =>
                  if st1.pc = pc + 1 then stepFastAuto hooks n f1 prog (pc + 1) rest st1
                  else stepFastAuto hooks n f1 prog st1.pc (prog.drop st1.pc) st1
                | _ => (f1 + 1, pc, instr :: rest, st)) = (rem, nextPc, nextInstrs, nextSt))
              (hr : runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                match stepInstr hooks instr { st with pc := pc } with
                | .inl (some st1) =>
                  if st1.pc = pc + 1 then runJvmResFast hooks f1 prog (pc + 1) rest st1
                  else runJvmResFast hooks f1 prog st1.pc (prog.drop st1.pc) st1
                | .inl none => none
                | .inr (some v) => some (v, { st with pc := pc })
                | .inr none => none) :
              runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                runJvmResFast hooks rem prog nextPc nextInstrs nextSt := by
            cases hs : stepInstr hooks instr { st with pc := pc } with
            | inl opt =>
              cases opt with
              | none =>
                simp only [hs, Prod.mk.injEq] at hf
                rcases hf with ⟨rfl, rfl, rfl, rfl⟩; rfl
              | some st1 =>
                rw [hr]; simp only [hs] at hf ⊢
                split at hf <;> rename_i hpc1
                · simp only [hpc1, ↓reduceIte]; exact ih f1 (pc + 1) rest st1 hf
                · simp only [hpc1, ↓reduceIte]; exact ih f1 st1.pc (prog.drop st1.pc) st1 hf
            | inr _ =>
              simp only [hs, Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, rfl, rfl, rfl⟩; rfl
          by_cases hgoto : ∃ tgt, instr = .goto tgt
          · rcases hgoto with ⟨tgt, rfl⟩
            simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hle : tgt ≤ pc
            · simp only [hle, ↓reduceIte, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
            · simp only [hle, ↓reduceIte] at h
              have hrunGoto : runJvmResFast hooks (f1 + 1) prog pc (.goto tgt :: rest) st =
                  runJvmResFast hooks f1 prog tgt (prog.drop tgt) { st with pc := tgt } := rfl
              rw [hrunGoto]
              exact ih f1 tgt (prog.drop tgt) { st with pc := tgt } h
          · by_cases hi2l : instr = .i2l
            · subst hi2l
              rcases rest with _ | ⟨i1, rest1⟩
              · exact step_normal (by simpa [stepFastAuto, htermf] using h) rfl
              · cases i1 with
                | lconst v =>
                  by_cases hv : v = 4294967295
                  · subst hv
                    rcases rest1 with _ | ⟨i2, rest2⟩
                    · exact step_normal (by simpa [stepFastAuto, htermf] using h) rfl
                    · cases i2 with
                      | land =>
                        cases f1 with
                        | zero =>
                          simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
                        | succ f2 =>
                          cases f2 with
                          | zero =>
                            simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
                          | succ f3 =>
                            rcases hstk : st.stack with _ | ⟨hd, s⟩
                            · simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte, hstk, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
                            · cases has : hd.asI32? with
                              | none =>
                                simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte, hstk, has, Prod.mk.injEq] at h
                                rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
                              | some x =>
                                simp only [stepFastAuto, isTermInstr, Bool.false_eq_true, ↓reduceIte, hstk, has] at h
                                simp only [runJvmResFast, hstk, has]
                                exact ih f3 (pc + 3) rest2
                                  { st with pc := pc + 3, stack := .i64 x.toUInt64 :: s } h
                      | _ => exact step_normal (by simpa [stepFastAuto, htermf] using h) rfl
                  · exact step_normal (by cases rest1 <;> simp [stepFastAuto, htermf, hv] at h <;> exact h)
                      (by cases rest1 <;> simp [runJvmResFast, hv])
                | _ => exact step_normal (by simpa [stepFastAuto, htermf] using h) rfl
            · by_cases hbr : isBranchInstr instr
              · have hbrStep :
                    (match evalBranchTarget hooks pc instr st.stack with
                    | some (true, target, s) =>
                      stepFastAuto hooks n f1 prog target (prog.drop target) { st with pc := target, stack := s }
                    | some (false, _, s) =>
                      stepFastAuto hooks n f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                    | none => (f1 + 1, pc, instr :: rest, st)) = (rem, nextPc, nextInstrs, nextSt) := by
                  cases instr <;> simp [isBranchInstr] at hbr
                  all_goals first
                    | exact absurd ⟨_, rfl⟩ hgoto
                    | simpa [stepFastAuto, htermf, isBranchInstr] using h
                have hbrRun :
                    runJvmResFast hooks (f1 + 1) prog pc (instr :: rest) st =
                      match evalBranchTarget hooks pc instr st.stack with
                      | some (true, target, s) =>
                        runJvmResFast hooks f1 prog target (prog.drop target) { st with pc := target, stack := s }
                      | some (false, _, s) =>
                        runJvmResFast hooks f1 prog (pc + 1) rest { st with pc := pc + 1, stack := s }
                      | none => none := by
                  rw [← dispatchBranch_eq_evalBranchTarget]
                  cases instr <;> simp [isBranchInstr] at hbr <;> simp [runJvmResFast, isBranchInstr]
                cases hev : evalBranchTarget hooks pc instr st.stack with
                | none =>
                  simp only [hev, Prod.mk.injEq] at hbrStep
                  rcases hbrStep with ⟨rfl, rfl, rfl, rfl⟩; rfl
                | some x =>
                  rcases x with ⟨taken, targetPc, s'⟩
                  rw [hbrRun]; simp only [hev] at hbrStep ⊢
                  cases taken with
                  | true => exact ih f1 targetPc (prog.drop targetPc) { st with pc := targetPc, stack := s' } hbrStep
                  | false => exact ih f1 (pc + 1) rest { st with pc := pc + 1, stack := s' } hbrStep
              · have hbrf : isBranchInstr instr = false := Bool.eq_false_iff.mpr hbr
                exact step_normal
                  (by cases instr <;> try contradiction
                      all_goals first
                        | exact absurd ⟨_, rfl⟩ hgoto
                        | simpa [stepFastAuto, htermf, hbrf] using h)
                  (by cases instr <;> try contradiction
                      all_goals simp [runJvmResFast, hbrf])

end Jvm

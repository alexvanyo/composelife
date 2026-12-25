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

import Jvm
import JvmSemantics
import KotlinJvmBytecode
import models.ParameterizedStringModel
import theorems.ParameterizedStringModelTheorems

namespace ParameterizedString.KotlinJvmVerification

open ParameterizedString.JvmVerification
open ParameterizedString.KotlinJvmBytecode
open ParameterizedString.Model

set_option maxRecDepth 4000

/-- Program resolver mapping cross-method calls in `:parameterized-string` to lifted `*_prog` bodies. -/
def resolvePsProg : String → Option (List JvmInstr)
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString_desktopKt.getParameterizedString:(Landroidx/compose/ui/text/intl/Locale;Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Ljava/lang/String;" =>
    some ParameterizedString_desktopKt_getParameterizedString_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString.copy:(Ljava/lang/String;Ljava/util/List;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString$BasicString;" =>
    some ParameterizedString_BasicString_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg.copy:(Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedString;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$ParameterizedStringArg;" =>
    some ParameterizedStringArgument_ParameterizedStringArg_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg.copy:(Ljava/lang/String;)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$StringArg;" =>
    some ParameterizedStringArgument_StringArg_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg.copy:(I)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$IntArg;" =>
    some ParameterizedStringArgument_IntArg_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg.copy:(F)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$FloatArg;" =>
    some ParameterizedStringArgument_FloatArg_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg.copy:(D)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$DoubleArg;" =>
    some ParameterizedStringArgument_DoubleArg_copy_prog
  | "com/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg.copy:(C)Lcom/alexvanyo/composelife/parameterizedstring/ParameterizedStringArgument$CharArg;" =>
    some ParameterizedStringArgument_CharArg_copy_prog
  | _ => none

/-- Hooks for `copy$default` dispatching to lifted `*_copy_prog`. -/
def psCopyHooks : Jvm.JvmHooks PsExt PsHeap := mkPsCopyHooks resolvePsProg 30

/-- Depth-indexed hooks for recursive `getParameterizedString`, `parameterizedStringResource`, and lambdas. -/
def psHooks (subFuel depth : Nat) : Jvm.JvmHooks PsExt PsHeap := mkPsHooks resolvePsProg subFuel depth

/-! ### Generic Stepping Lemmas -/

theorem runJvmRes_step_inl {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {st st' : PsState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inl (some st')) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog st' := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

theorem runJvmRes_step_inr {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PsState} {instr : JvmInstr} {v : PsVal}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr (some v)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = some (v, st) := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

theorem runJvmRes_step_none {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PsState} {instr : JvmInstr}
    (hfetch : prog[st.pc]? = some instr)
    (hnobr : Jvm.isBranchInstr instr = false)
    (hstep : Jvm.stepInstr hooks instr st = .inr none) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = none := by
  rw [Jvm.runJvmRes_nonbranch hooks fuel prog st instr hfetch hnobr, hstep]

theorem runJvmRes_goto {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {st : PsState} {target : Nat}
    (hfetch : prog[st.pc]? = some (.goto target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog st = Jvm.runJvmRes hooks fuel prog { st with pc := target } := by
  have hstep : Jvm.stepInstr hooks (.goto target) st = .inl (some { st with pc := target }) := rfl
  rw [Jvm.runJvmRes, hfetch]
  dsimp only
  rw [hstep]

theorem runJvmRes_ifeq {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {v : PsVal} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifeq target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then target else pc + 1, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

theorem runJvmRes_ifne {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {v : PsVal} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {b : Bool}
    (hfetch : prog[pc]? = some (.ifne target))
    (hzero : hooks.isZero? v = some b) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, v :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if b then pc + 1 else target, rest, locs, jh, hp⟩ := by
  cases b <;> simp [Jvm.runJvmRes, hfetch, hzero]

theorem runJvmRes_if_icmpeq {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {av bv : UInt32} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hfetch : prog[pc]? = some (.if_icmpeq target)) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, .i32 bv :: .i32 av :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if av == bv then target else pc + 1, rest, locs, jh, hp⟩ := by
  by_cases h : av == bv <;> simp [Jvm.runJvmRes, hfetch, h]

theorem runJvmRes_if_acmpne {hooks : Jvm.JvmHooks PsExt PsHeap}
    {fuel : Nat} {prog : List JvmInstr} {pc target : Nat} {a b : PsVal} {rest : List PsVal}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap} {eqb : Bool}
    (hfetch : prog[pc]? = some (.if_acmpne target))
    (hreq : Jvm.JvmVal.refEq? hooks.beqRefExt a b hooks.extDisjointFromHeap = some eqb) :
    Jvm.runJvmRes hooks (fuel + 1) prog ⟨pc, b :: a :: rest, locs, jh, hp⟩ =
      Jvm.runJvmRes hooks fuel prog ⟨if eqb then pc + 1 else target, rest, locs, jh, hp⟩ := by
  cases eqb <;> simp [Jvm.runJvmRes, hfetch, hreq]

theorem runJvm_eq_of_runJvmRes {hooks : Jvm.JvmHooks PsExt PsHeap}
    (hiteZ : ∀ v t e, hooks.iteZero? v t e =
      match hooks.isZero? v with | some true => t | some false => e | none => none)
    (hiteNZ : ∀ v t e, hooks.iteNonZero? v t e =
      match hooks.isZero? v with | some true => e | some false => t | none => none)
    {fuel : Nat} {prog : List JvmInstr} {st endSt : PsState} {v : PsVal}
    (h : Jvm.runJvmRes hooks fuel prog st = some (v, endSt)) :
    Jvm.runJvm hooks fuel prog st = some v := by
  rw [Jvm.runJvm_eq_runJvmRes hooks hiteZ hiteNZ, h]
  rfl

theorem psBaseHooks_iteZero (v : PsVal) (t e : Option PsVal) :
    psBaseHooks.iteZero? v t e =
      match psBaseHooks.isZero? v with | some true => t | some false => e | none => none := by
  dsimp [psBaseHooks, Jvm.JvmHooks.iteZero?, Jvm.JvmHooks.isZero?]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h]

theorem psBaseHooks_iteNonZero (v : PsVal) (t e : Option PsVal) :
    psBaseHooks.iteNonZero? v t e =
      match psBaseHooks.isZero? v with | some true => e | some false => t | none => none := by
  dsimp [psBaseHooks, Jvm.JvmHooks.iteNonZero?, Jvm.JvmHooks.isZero?]
  cases v.asI32? with
  | none => rfl
  | some x => cases h : (x == 0) <;> simp [h]

theorem psHooks_iteZero (subFuel depth : Nat) (v : PsVal) (t e : Option PsVal) :
    (psHooks subFuel depth).iteZero? v t e =
      match (psHooks subFuel depth).isZero? v with | some true => t | some false => e | none => none := by
  cases depth with
  | zero => exact psBaseHooks_iteZero v t e
  | succ _ => exact psBaseHooks_iteZero v t e

theorem psHooks_iteNonZero (subFuel depth : Nat) (v : PsVal) (t e : Option PsVal) :
    (psHooks subFuel depth).iteNonZero? v t e =
      match (psHooks subFuel depth).isZero? v with | some true => e | some false => t | none => none := by
  cases depth with
  | zero => exact psBaseHooks_iteNonZero v t e
  | succ _ => exact psBaseHooks_iteNonZero v t e

/-! ### Heap Monotonicity (`HeapExtends`) & Static-Field Helpers -/

/-- `jh2` extends `jh1`: all addresses `< jh1.objects.size` retain their exact heap objects. -/
def HeapExtends (jh1 jh2 : Jvm.JvmHeap PsExt) : Prop :=
  jh1.objects.size ≤ jh2.objects.size ∧ ∀ a < jh1.objects.size, jh2.get? a = jh1.get? a

theorem HeapExtends.refl (jh : Jvm.JvmHeap PsExt) : HeapExtends jh jh :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem HeapExtends.trans {jh1 jh2 jh3 : Jvm.JvmHeap PsExt}
    (h12 : HeapExtends jh1 jh2) (h23 : HeapExtends jh2 jh3) : HeapExtends jh1 jh3 :=
  ⟨Nat.le_trans h12.1 h23.1, fun a ha => by
    rw [h23.2 a (Nat.lt_of_lt_of_le ha h12.1), h12.2 a ha]⟩

theorem HeapExtends.alloc (jh : Jvm.JvmHeap PsExt) (obj : Jvm.HeapObj PsExt) :
    HeapExtends jh (jh.alloc obj).2 :=
  ⟨by simp [Jvm.JvmHeap.alloc], fun a ha => Jvm.jvmHeap_get?_alloc_old jh obj ha⟩

theorem HeapExtends.set_ge {jh1 jh2 : Jvm.JvmHeap PsExt}
    (hext : HeapExtends jh1 jh2) {b : Nat} (hge : jh1.objects.size ≤ b) (obj : Jvm.HeapObj PsExt) :
    HeapExtends jh1 (jh2.set b obj) := by
  refine ⟨?_, ?_⟩
  · have hsz : (jh2.set b obj).objects.size = jh2.objects.size := by
      unfold Jvm.JvmHeap.set; split <;> simp
    rw [hsz]; exact hext.1
  · intro a ha
    have hne : a ≠ b := by omega
    rw [Jvm.jvmHeap_get?_set_ne jh2 obj hne, hext.2 a ha]

theorem HeapExtends.get?_of_some {jh1 jh2 : Jvm.JvmHeap PsExt}
    (hext : HeapExtends jh1 jh2) {a : Nat} {obj : Jvm.HeapObj PsExt}
    (hg : jh1.get? a = some obj) : jh2.get? a = some obj := by
  have hlt := Jvm.jvmHeap_get?_some_lt hg
  rw [hext.2 a hlt, hg]

theorem HeapExtends.extractListArray?_of_some {jh1 jh2 : Jvm.JvmHeap PsExt}
    (hext : HeapExtends jh1 jh2) {listAddr : Nat} {elems : Array PsVal}
    (h : Jvm.extractListArray? jh1 listAddr = some elems) :
    Jvm.extractListArray? jh2 listAddr = some elems := by
  unfold Jvm.extractListArray? at h ⊢
  cases hg : jh1.get? listAddr with
  | none => simp [hg] at h
  | some obj =>
    rw [hext.get?_of_some hg]
    cases obj with
    | «instance» cls fields =>
      simp only [hg] at h
      split at h
      · next hcls =>
        simp only [hcls, ↓reduceIte]
        cases hfind : (fields.find? (fun (f, _) => f == "arr")).map Prod.snd with
        | none => simp [hfind] at h
        | some arrv =>
          simp only [hfind] at h ⊢
          cases arrv with
          | heapRef arrAddr =>
            dsimp only at h ⊢
            cases ha : jh1.get? arrAddr with
            | none => simp [ha] at h
            | some aobj =>
              rw [hext.get?_of_some ha]
              simpa [ha] using h
          | _ => simp at h
      · simp at h
    | _ => simp [hg] at h

theorem jvmHeap_getStatic_set (jh : Jvm.JvmHeap PsExt) (addr : Nat) (obj : Jvm.HeapObj PsExt)
    (cls field : String) :
    (jh.set addr obj).getStatic? cls field = jh.getStatic? cls field := by
  unfold Jvm.JvmHeap.set
  split <;> rfl

theorem jvmHeap_getStatic_setStatic_same (jh : Jvm.JvmHeap PsExt)
    (cls field : String) (v : PsVal) :
    (jh.setStatic cls field v).getStatic? cls field = some v := by
  simp [Jvm.JvmHeap.setStatic, Jvm.JvmHeap.getStatic?]

private theorem list_find_filter_of_disjoint {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x, p x = true → q x = true) :
    (l.filter q).find? p = l.find? p := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases hqa : q a with
    | true =>
      simp only [List.filter, hqa, List.find?]
      cases hpa : p a with
      | true => rfl
      | false => exact ih
    | false =>
      have hpa : p a = false := by
        cases hpa : p a with
        | false => rfl
        | true => exfalso; have := h a hpa; rw [hqa] at this; exact Bool.false_ne_true this
      simp only [List.filter, hqa, List.find?, hpa]
      exact ih

theorem jvmHeap_getStatic_setStatic_ne (jh : Jvm.JvmHeap PsExt)
    (cls1 f1 cls2 f2 : String) (v : PsVal) (hne : (cls1, f1) ≠ (cls2, f2)) :
    (jh.setStatic cls1 f1 v).getStatic? cls2 f2 = jh.getStatic? cls2 f2 := by
  unfold Jvm.JvmHeap.setStatic Jvm.JvmHeap.getStatic?
  have hhead : (cls1 == cls2 && f1 == f2) = false := by
    cases hc : (cls1 == cls2) <;> cases hf : (f1 == f2) <;> simp_all
  simp only [List.find?, hhead]
  congr 1
  apply list_find_filter_of_disjoint
  intro ⟨c, f, _⟩ hp
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  rcases hp with ⟨rfl, rfl⟩
  have : (c == cls1 && f == f1) = false := by
    cases hc : (c == cls1) <;> cases hf : (f == f1) <;> simp_all
  simp [this]

/-- Hygiene predicate ensuring `resolveStatic` built-in singletons are not shadowed in `jh.statics`. -/
def HasPsCleanStatics (jh : Jvm.JvmHeap PsExt) : Prop :=
  jh.getStatic? "kotlin/LazyThreadSafetyMode" "PUBLICATION" = none ∧
  jh.getStatic? "androidx/compose/runtime/Composer" "Companion" = none ∧
  jh.getStatic? clsParameterizedString "Companion" = none ∧
  jh.getStatic? clsParameterizedString "$stable" = none ∧
  jh.getStatic? clsParameterizedStringArg "Companion" = none ∧
  jh.getStatic? clsBasicStringSerializer "INSTANCE" = none ∧
  jh.getStatic? clsParamStrArgSerializer "INSTANCE" = none ∧
  jh.getStatic? clsStringArgSerializer "INSTANCE" = none ∧
  jh.getStatic? clsIntArgSerializer "INSTANCE" = none ∧
  jh.getStatic? clsFloatArgSerializer "INSTANCE" = none ∧
  jh.getStatic? clsDoubleArgSerializer "INSTANCE" = none ∧
  jh.getStatic? clsCharArgSerializer "INSTANCE" = none

theorem emptyJvmHeap_cleanStatics : HasPsCleanStatics ({} : Jvm.JvmHeap PsExt) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Heap Representation Predicates (`RepresentsPs` / `RepresentsArg`) -/

-- Structural heap representation linking JVM heap objects to `ParameterizedStringModel` values.
mutual
  /-- Heap representation of a `ParameterizedString.BasicString` node. -/
  def RepresentsPs (jh : Jvm.JvmHeap PsExt) (addr : Nat) : ParameterizedStringModel → Prop
    | .basicString value args =>
      ∃ listAddr arrAddr elems,
        jh.get? addr = some (.instance clsBasicString [("args", .heapRef listAddr), ("value", .str value)]) ∧
        jh.get? listAddr = some (.instance "java/util/List" [("arr", .heapRef arrAddr)]) ∧
        jh.get? arrAddr = some (.objArray "java/lang/Object" elems) ∧
        elems.size < 2 ^ 31 ∧
        RepresentsArgs jh elems.toList args

  def RepresentsArg (jh : Jvm.JvmHeap PsExt) (v : PsVal) : ParameterizedStringArgModel → Prop
    | .paramStrArg inner =>
      ∃ addr innerAddr,
        v = .heapRef addr ∧
        jh.get? addr = some (.instance clsParamStrArg [("value", .heapRef innerAddr)]) ∧
        RepresentsPs jh innerAddr inner
    | .stringArg s =>
      ∃ addr, v = .heapRef addr ∧ jh.get? addr = some (.instance clsStringArg [("value", .str s)])
    | .intArg i =>
      ∃ addr, v = .heapRef addr ∧ jh.get? addr = some (.instance clsIntArg [("value", .i32 i.toUInt32)])
    | .floatArg f =>
      ∃ addr, v = .heapRef addr ∧ jh.get? addr = some (.instance clsFloatArg [("value", .f32 f)])
    | .doubleArg d =>
      ∃ addr, v = .heapRef addr ∧ jh.get? addr = some (.instance clsDoubleArg [("value", .f64 d)])
    | .charArg c =>
      ∃ addr, v = .heapRef addr ∧ jh.get? addr = some (.instance clsCharArg [("value", .i32 c.toUInt32)])

  def RepresentsArgs (jh : Jvm.JvmHeap PsExt) : List PsVal → List ParameterizedStringArgModel → Prop
    | [], [] => True
    | v :: vs, a :: as => RepresentsArg jh v a ∧ RepresentsArgs jh vs as
    | _, _ => False
end

theorem RepresentsArgs.length_eq {jh : Jvm.JvmHeap PsExt}
    {vs : List PsVal} {args : List ParameterizedStringArgModel}
    (h : RepresentsArgs jh vs args) : vs.length = args.length := by
  induction vs generalizing args with
  | nil => cases args with | nil => rfl | cons _ _ => exact False.elim h
  | cons v vs ih =>
    cases args with
    | nil => exact False.elim h
    | cons a as => simp [ih h.2]

theorem RepresentsArgs.getElem {jh : Jvm.JvmHeap PsExt}
    {vs : List PsVal} {args : List ParameterizedStringArgModel}
    (h : RepresentsArgs jh vs args) {i : Nat} (hi : i < vs.length) (hi' : i < args.length) :
    RepresentsArg jh vs[i] args[i] := by
  induction vs generalizing args i with
  | nil => simp at hi
  | cons v vs ih =>
    cases args with
    | nil => exact False.elim h
    | cons a as =>
      cases i with
      | zero => exact h.1
      | succ k => exact ih h.2 (by simp at hi; omega) (by simp at hi'; omega)

mutual
  theorem RepresentsPs.mono {jh1 jh2 : Jvm.JvmHeap PsExt} (hext : HeapExtends jh1 jh2)
      {addr : Nat} : ∀ {ps : ParameterizedStringModel},
      RepresentsPs jh1 addr ps → RepresentsPs jh2 addr ps
    | .basicString value args, h => by
      rcases h with ⟨listAddr, arrAddr, elems, hps, hlist, harr, hsz, hargs⟩
      exact ⟨listAddr, arrAddr, elems, hext.get?_of_some hps, hext.get?_of_some hlist,
        hext.get?_of_some harr, hsz, RepresentsArgs.mono hext hargs⟩

  theorem RepresentsArg.mono {jh1 jh2 : Jvm.JvmHeap PsExt} (hext : HeapExtends jh1 jh2)
      {v : PsVal} : ∀ {arg : ParameterizedStringArgModel},
      RepresentsArg jh1 v arg → RepresentsArg jh2 v arg
    | .paramStrArg inner, h => by
      rcases h with ⟨addr, innerAddr, hv, harg, hinner⟩
      exact ⟨addr, innerAddr, hv, hext.get?_of_some harg, RepresentsPs.mono hext hinner⟩
    | .stringArg s, h => by
      rcases h with ⟨addr, hv, harg⟩
      exact ⟨addr, hv, hext.get?_of_some harg⟩
    | .intArg i, h => by
      rcases h with ⟨addr, hv, harg⟩
      exact ⟨addr, hv, hext.get?_of_some harg⟩
    | .floatArg f, h => by
      rcases h with ⟨addr, hv, harg⟩
      exact ⟨addr, hv, hext.get?_of_some harg⟩
    | .doubleArg d, h => by
      rcases h with ⟨addr, hv, harg⟩
      exact ⟨addr, hv, hext.get?_of_some harg⟩
    | .charArg c, h => by
      rcases h with ⟨addr, hv, harg⟩
      exact ⟨addr, hv, hext.get?_of_some harg⟩

  theorem RepresentsArgs.mono {jh1 jh2 : Jvm.JvmHeap PsExt} (hext : HeapExtends jh1 jh2) :
      ∀ {vs : List PsVal} {args : List ParameterizedStringArgModel},
      RepresentsArgs jh1 vs args → RepresentsArgs jh2 vs args
    | [], [], h => h
    | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨RepresentsArg.mono hext h1, RepresentsArgs.mono hext h2⟩
    | [], _ :: _, h => False.elim h
    | _ :: _, [], h => False.elim h
end

/-! ### Reusable Single-Step Helpers -/

/-- Right-associated character-by-character append matching `Jvm.evalMakeConcatWithConstants`. -/
def foldCharsAppend (cs : List Char) (tail : String) : String :=
  cs.foldr (fun c acc => String.singleton c ++ acc) tail

/-- Option-lifting of `foldCharsAppend` matching `Jvm.interpConcatRecipeAux` on symbolic arguments. -/
def foldCharsOpt (cs : List Char) (tail : Option String) : Option String :=
  cs.foldr (fun c acc => match acc with | some s => some (String.singleton c ++ s) | none => none) tail

theorem foldCharsAppend_eq (s tail : String) :
    foldCharsAppend s.toList tail = s ++ tail := by
  have haux : ∀ (cs : List Char), foldCharsAppend cs tail = String.ofList cs ++ tail := by
    intro cs
    induction cs with
    | nil => simp [foldCharsAppend]
    | cons c rest ih =>
      simp only [foldCharsAppend, List.foldr_cons]
      change String.singleton c ++ foldCharsAppend rest tail = _
      rw [ih, ← String.append_assoc]
      have h1 : String.singleton c ++ String.ofList rest = String.ofList (c :: rest) := by
        apply String.toList_inj.mp
        simp [String.toList_append]
      rw [h1]
  rw [haux, String.ofList_toList]

theorem foldCharsOpt_some (cs : List Char) (tail : String) :
    foldCharsOpt cs (some tail) = some (foldCharsAppend cs tail) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [foldCharsOpt, foldCharsAppend, List.foldr_cons]
    change (match foldCharsOpt rest (some tail) with
      | some s => some (String.singleton c ++ s)
      | none => none) = _
    rw [ih]; rfl

theorem step_getfield_exact {hooks : Jvm.JvmHooks PsExt PsHeap}
    {pc addr : Nat} {cls field desc : String} {v : PsVal} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance cls fields))
    (hfind : (fields.find? (fun (f, _) => f == field)).map Prod.snd = some v) :
    Jvm.stepInstr hooks (.getfield cls field desc)
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  simp [hget, hfind]

theorem step_checkcast_instance {hooks : Jvm.JvmHooks PsExt PsHeap}
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance objCls fields))
    (hsub : (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) = true) :
    Jvm.stepInstr hooks (.checkcast cls)
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, .heapRef addr :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalCheckCast Jvm.JvmHeap.checkCast Jvm.JvmHeap.checkInstanceOf
  simp [hget, Jvm.HeapObj.matchesType, hsub]

theorem step_instanceof_instance {hooks : Jvm.JvmHooks PsExt PsHeap}
    {pc addr : Nat} {objCls cls : String} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance objCls fields)) :
    Jvm.stepInstr hooks (.instanceof cls)
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1,
        .i32 (if (cls == objCls || cls == "java/lang/Object" || hooks.isSubtypeOf objCls cls) then 1 else 0) :: rest,
        locs, jh, hp⟩) := by
  unfold Jvm.stepInstr Jvm.evalInstanceOf?
  simp [hget, Jvm.HeapObj.matchesType]

theorem step_getstatic_some {hooks : Jvm.JvmHooks PsExt PsHeap}
    {pc : Nat} {cls field desc : String} {v : PsVal}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hstat : jh.getStatic? cls field = some v) :
    Jvm.stepInstr hooks (.getstatic cls field desc) ⟨pc, rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  simp [hstat]

theorem step_getstatic_resolve {hooks : Jvm.JvmHooks PsExt PsHeap}
    {pc : Nat} {cls field desc : String} {v : PsVal}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hnone : jh.getStatic? cls field = none)
    (hres : hooks.resolveStatic ⟨pc, rest, locs, jh, hp⟩ cls field desc = some v) :
    Jvm.stepInstr hooks (.getstatic cls field desc) ⟨pc, rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, v :: rest, locs, jh, hp⟩) := by
  unfold Jvm.stepInstr
  simp [hnone, hres]

theorem step_object_init {pc addr : Nat} {objCls : String} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hget : jh.get? addr = some (.instance objCls fields)) :
    Jvm.stepInstr psBaseHooks (.invokespecial "java/lang/Object" "<init>" "()V")
        ⟨pc, .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  change (match jh.get? addr with
    | some (.instance _ _) => Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : PsState))
    | _ => Sum.inr none) = _
  rw [hget]

theorem step_companion_init {pc addr : Nat} {cls : String} {fields : List (String × PsVal)}
    {rest : List PsVal} {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    (hcomp : (cls == clsBasicStringCompanion || cls == clsParamStrArgCompanion ||
      cls == clsStringArgCompanion || cls == clsIntArgCompanion ||
      cls == clsFloatArgCompanion || cls == clsDoubleArgCompanion ||
      cls == clsCharArgCompanion) = true)
    (hget : jh.get? addr = some (.instance cls fields)) :
    Jvm.stepInstr psBaseHooks (.invokespecial cls "<init>" "(Lkotlin/jvm/internal/DefaultConstructorMarker;)V")
        ⟨pc, .null :: .heapRef addr :: rest, locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, rest, locs, jh, hp⟩) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hcomp
  rcases hcomp with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    (change (match jh.get? addr with
      | some (.instance objCls _) =>
        if objCls == _ || psIsSubtypeOf objCls _ then
          Sum.inl (some (⟨pc + 1, rest, locs, jh, hp⟩ : PsState))
        else Sum.inr none
      | _ => Sum.inr none) = _
     rw [hget]; rfl)

theorem step_psCopyHooks_copy2
    {pc recvAddr : Nat} {arg1 arg2 retVal : PsVal} {desc : String}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    {fields : List (String × PsVal)} {prog : List JvmInstr} {endSt : PsState}
    (hget : jh.get? recvAddr = some (.instance clsBasicString fields))
    (hres : resolvePsProg (clsBasicString ++ "." ++ "copy" ++ ":" ++ desc) = some prog)
    (hrun : Jvm.runJvmRes psBaseHooks 30 prog
      (initPsJvmState [(0, .heapRef recvAddr), (1, arg1), (2, arg2)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr psCopyHooks (.invokevirtual clsBasicString "copy" desc)
        ⟨pc, [arg2, arg1, .heapRef recvAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [retVal], locs, endSt.jvmHeap, endSt.heap⟩) := by
  change (match jh.get? recvAddr, resolvePsProg (clsBasicString ++ "." ++ "copy" ++ ":" ++ desc) with
    | some (.instance objCls _), some prog =>
      if objCls == clsBasicString then
        match Jvm.runJvmRes psBaseHooks 30 prog
            (initPsJvmState [(0, .heapRef recvAddr), (1, arg1), (2, arg2)] hp jh) with
        | some (retVal, endSt) =>
          Sum.inl (some (⟨pc + 1, [retVal], locs, endSt.jvmHeap, endSt.heap⟩ : PsState))
        | none => Sum.inr none
      else Sum.inr none
    | _, _ => Sum.inr none) = _
  rw [hget, hres]
  simp only [beq_self_eq_true, ↓reduceIte, hrun]

theorem step_psCopyHooks_copy1
    {pc recvAddr : Nat} {arg1 retVal : PsVal} {cls desc : String}
    {locs : Nat → PsVal} {jh : Jvm.JvmHeap PsExt} {hp : PsHeap}
    {fields : List (String × PsVal)} {prog : List JvmInstr} {endSt : PsState}
    (hcls : (cls == clsParamStrArg || cls == clsStringArg || cls == clsIntArg ||
      cls == clsFloatArg || cls == clsDoubleArg || cls == clsCharArg) = true)
    (hget : jh.get? recvAddr = some (.instance cls fields))
    (hres : resolvePsProg (cls ++ "." ++ "copy" ++ ":" ++ desc) = some prog)
    (hrun : Jvm.runJvmRes psBaseHooks 30 prog
      (initPsJvmState [(0, .heapRef recvAddr), (1, arg1)] hp jh) = some (retVal, endSt)) :
    Jvm.stepInstr psCopyHooks (.invokevirtual cls "copy" desc)
        ⟨pc, [arg1, .heapRef recvAddr], locs, jh, hp⟩ =
      .inl (some ⟨pc + 1, [retVal], locs, endSt.jvmHeap, endSt.heap⟩) := by
  simp only [Bool.or_eq_true, beq_iff_eq] at hcls
  rcases hcls with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;>
    (change (match jh.get? recvAddr, resolvePsProg (_ ++ "." ++ "copy" ++ ":" ++ desc) with
      | some (.instance objCls _), some prog =>
        if objCls == _ then
          match Jvm.runJvmRes psBaseHooks 30 prog
              (initPsJvmState [(0, .heapRef recvAddr), (1, arg1)] hp jh) with
          | some (retVal, endSt) =>
            Sum.inl (some (⟨pc + 1, [retVal], locs, endSt.jvmHeap, endSt.heap⟩ : PsState))
          | none => Sum.inr none
        else Sum.inr none
      | _, _ => Sum.inr none) = _
     rw [hget, hres]
     simp only [beq_self_eq_true, ↓reduceIte, hrun])

end ParameterizedString.KotlinJvmVerification
